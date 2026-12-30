import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Level
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

open Module Matrix

namespace ArtinSoluble.Selmer

variable {p : ℕ} {K : LimitField p} {S Z : Set (Place p)} {σ σ' : Type} {v : σ → Place p} {v' : σ' → Place p}

theorem reps_sum {K : Subgroup (𝔾 p)} (hZ : IsStable K Z) (hZS : Z ⊆ S) (hv : IsReps K Z v) (hv' : IsReps K (S \ Z) v') :
    IsReps K S (Sum.elim v v') := by
  refine ⟨Sum.rec (fun i => hZS (hv.mem i)) fun i => (hv'.mem i).1, fun w hw => Sum.exists.2 ?_, ?_⟩
  · exact (em (w ∈ Z)).imp (hv.surj w) fun h => hv'.surj w ⟨hw, h⟩
  rintro (i | i) (j | j) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · rw [hv.inj i j g hg e]
  · exact ((hv'.mem j).2 (e ▸ hZ g hg _ (hv.mem i))).elim
  · exact ((hv'.mem i).2 ((hZ.smul_mem_iff hg).1 (e ▸ hv.mem j))).elim
  · rw [hv'.inj i j g hg e]

theorem reps_subset {K : Subgroup (𝔾 p)} (hZ : IsStable K Z) (hZS : Z ⊆ S) (hv : IsReps K S v) :
    IsReps K Z fun i : {i // v i ∈ Z} => v i :=
  ⟨fun i => i.2, fun w hw => let ⟨i, g, hg, e⟩ := hv.surj w (hZS hw); ⟨⟨i, (hZ.smul_mem_iff hg).1 (e ▸ hw)⟩, g, hg, e⟩,
    fun i j g hg e => Subtype.ext (hv.inj i j g hg e)⟩

theorem reps_primesOf {K : Subgroup (𝔾 p)} (hv : IsReps K S v) : IsReps K (primesOf K (Set.range v)) v :=
  ⟨fun i => ⟨_, ⟨i, rfl⟩, 1, one_mem _, one_smul _ _⟩, fun _ ⟨_, ⟨i, e⟩, h⟩ => ⟨i, e ▸ h⟩, hv.inj⟩

theorem subset_primesOf {K : Subgroup (𝔾 p)} (hv : IsReps K S v) : S ⊆ primesOf K (Set.range v) :=
  fun w hw => let ⟨i, h⟩ := hv.surj w hw; ⟨_, ⟨i, rfl⟩, h⟩

theorem two_dvd_index (hK : TotallyComplex K.toSubgroup) : 2 ∣ K.toSubgroup.index := by
  classical
  have := Fintype.ofFinite (𝔾 p ⧸ K.toSubgroup)
  by_contra h
  rw [Subgroup.index, Nat.card_eq_fintype_card] at h
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h
    (σ := MulAction.toPermHom (𝔾 p) (𝔾 p ⧸ K.toSubgroup) (complexConjugation p)) (by rw [pow_one, sq, ← map_mul, complexConjugation_sq₂, map_one])
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact hK g⁻¹ (by simpa [mul_assoc] using QuotientGroup.eq.1 ha.symm)

variable [Fact p.Prime] [Fintype σ] [Fintype σ']

theorem pPlaces_nonempty : (pPlaces p).Nonempty := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AlgebraicIntegers₃) (Ideal.span {(p : ℤ)})
  have hp : (p : AlgebraicIntegers₃) ∈ Q := by simpa using h.over.le (Ideal.mem_span_singleton_self _)
  have e : QPlace.char ⟨Q, hQ⟩ = p := CharP.ringChar_of_prime_eq_zero Fact.out (Ideal.Quotient.eq_zero_iff_mem.2 hp)
  exact ⟨Place.ofSeq p fun _ => ⟨Q, hQ⟩, (Place.char_ofSeq _).trans (congrArg Filter.Germ.const e)⟩

open Classical in
omit [Fact p.Prime] in
theorem sum_pDeg_eq (h : ∀ i, v i ∈ pPlaces p ↔ v i ∈ Z) :
    ∑ i, Dual.pDeg K (v i) = ∑ i : {i // v i ∈ Z}, (v i).locDeg K := by
  simp only [Dual.pDeg]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simpa using h) _

theorem sum_pDeg_level (hS : IsLevel K S) (hv : IsReps K S v) : ∑ i, Dual.pDeg K (v i) = K.toSubgroup.index := by
  classical
  obtain ⟨w, hw⟩ : (pPlaces p).Nonempty := pPlaces_nonempty
  have e : w.prime ⊤ = pPlaces p := Set.ext fun x => ⟨fun ⟨g, _, e⟩ => by simpa [← e] using hw,
    fun hx => (Place.char_eq_iff.1 (hw.trans hx.symm)).imp fun _ h => ⟨trivial, h⟩⟩
  rw [sum_pDeg_eq (Z := w.prime ⊤) (by simp [e]), ← Subgroup.relIndex_top_right]
  simpa only [inf_top_eq, Place.locDeg] using
    (reps_subset (Z := w.prime ⊤) (e ▸ (isLevel_pPlaces _).stable) (e ▸ hS.pPlaces_subset) hv).sum_relIndex le_top

omit [Fact p.Prime] in
theorem sum_pDeg_balanced {E : ImagQuad p} (hZ : IsBalanced E K S Z) (hv : IsReps K Z v) :
    ∑ i, Dual.pDeg K (v i) = K.toSubgroup.index / 2 := by
  classical
  rw [sum_pDeg_eq (Z := E.star.P) fun i => by rw [E.star_P]; exact (and_iff_left (hZ.upper (hv.mem i)).2).symm,
    E.star.sum_locDeg hZ.le (reps_subset (E.star.isPrimeSet_P hZ.le).stable (by simpa using hZ.lower) hv),
    ← Subgroup.relIndex_mul_index (H := K.toSubgroup) (K := E.E) hZ.le, E.index_eq]
  simp

variable {A κ ι : Type} [CommRing A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι κ}

omit [Fintype ι] [DecidableEq ι] in
theorem finrank_of_presents {I : Type} {m n : ℕ} {F : Families A κ I ι} {D : Matrix (Fin m) (Fin n) κ} {u}
    (P : Presents F D u) : D.rank + finrank κ (F κ) = n := by
  rw [← (P.equiv κ).finrank_eq]
  exact D.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)

theorem finrank_classes {G X : Type} [Group G] [AddCommGroup X] [Module κ X] [FiniteDimensional κ X]
    (π : Representation κ G X) {C : Submodule κ (G → X)} [FiniteDimensional κ C] (h : LinearMap.range (cobd π) ≤ C) :
    finrank κ (classes π C) + finrank κ X = finrank κ C + finrank κ π.invariants := by
  have h1 := ((LinearMap.range (cobd π)).mkQ ∘ₗ C.subtype).finrank_range_add_finrank_ker
  have h2 := (cobd π).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, C.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1
  rw [show LinearMap.ker (cobd π) = π.invariants by ext; simp [funext_iff, sub_eq_zero]] at h2
  rw [classes]; omega

omit [Fact p.Prime] in
theorem finrank_H1 (hZ : IsStable K Z) (hne : Z.Nonempty) (hρ : ρ.IsRep A S) (hv : IsReps K Z v)
    (hf : FiniteDimensional κ (ρ.H1 A S Z κ)) :
    finrank κ (ρ.selmerCocyclesTrivialOn A S Z) + ∑ i, finrank κ (localInv ρ.lin (v i)) = Fintype.card ι + finrank κ (ρ.H1 A S Z κ) := by
  obtain ⟨o, -⟩ := hv.surj _ hne.some_mem
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  have ho := hv.mem o
  generalize hH : ρ.H1 A S Z κ = H at *
  have sy : ∀ b : H, IsSymbol A ρ.lin (inertiaOff K S) Z b.1 := fun b => hH.ge b.2
  let f : (ι → κ) × H →ₗ[κ] K.toSubgroup → ι → κ :=
    (cobd ρ.lin).coprod (LinearMap.funLeft κ _ (fun g : K.toSubgroup => (v o, g • v o)) ∘ₗ H.subtype)
  let a : σ → (ι → κ) × H →ₗ[κ] ι → κ := fun i => LinearMap.id.coprod (LinearMap.proj (v i, v o) ∘ₗ H.subtype)
  have f_ap : ∀ y g, f y g = ρ.lin g y.1 - y.1 + y.2.1 (v o, g • v o) := fun _ _ => rfl
  have a_ap : ∀ y i, a i y = y.1 + y.2.1 (v i, v o) := fun _ _ => rfl
  have sur : ∀ h ∈ ρ.cocycles A S, ∀ x : σ → ι → κ, (∀ i (g : K.toSubgroup), g • v i = v i → h g = ρ.lin g (x i) - x i) →
      ∃ y, f y = h ∧ ∀ i, a i y = x i := fun h hh x hx => by
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hh hρ.cobd (mem_iff_of_reps hv hZ) (fun i j g => hv.inj i j g g.2) x hx
    refine ⟨(x o, ⟨b, hH.le hb⟩), funext fun g => by simp [f_ap, e], fun i => ?_⟩
    have := e i o 1
    rw [one_smul, IsContCocycle.one hh] at this
    simp [a_ap, this]
  have hr : LinearMap.range f = ρ.selmerCocyclesTrivialOn A S Z := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact (ρ.selmerCocyclesTrivialOn A S Z).add_mem (hρ.range_cobd_le Z ⟨y.1, rfl⟩) ⟨(sy y.2).cocycle sZ ho, (sy y.2).mem_trivialOn sZ ho⟩
    · intro h hh
      choose x hx using fun i => hh.2 _ (hv.mem i)
      exact (sur h hh.1 x hx).imp fun _ h => h.1
  let e : LinearMap.ker f →ₗ[κ] ∀ i, localInv ρ.lin (v i) := LinearMap.pi fun i => (a i).restrict fun y hy g hg => by
    have : f y g = 0 := congrFun hy g
    rw [f_ap, (sy y.2).cocycle_eq sZ ho (hv.mem i), hg] at this
    rw [a_ap, map_add]; linear_combination this
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨y, hy⟩ h => Subtype.ext ?_, fun x => ?_⟩
    · have h : ∀ i, a i y = 0 := fun i => congrArg (fun x => (x i).1) h
      have h1 : y.1 = 0 := by simpa [a_ap, (sy y.2).self] using h o
      refine Prod.ext h1 (Subtype.ext ((sy y.2).ext (sy 0) sZ ho (fun g => ?_) fun z hz => ?_))
      · simpa [f_ap, h1] using show f y g = 0 from congrFun hy g
      · obtain ⟨i, g, rfl⟩ := (mem_iff_of_reps hv hZ z).1 hz
        exact ⟨g⁻¹, by simpa [a_ap, h1] using h i⟩
    · obtain ⟨y, hy, h⟩ := sur 0 (zero_mem _) (fun i => x i) fun i g hg => (sub_eq_zero.2 ((x i).2 g hg)).symm
      exact ⟨⟨y, hy⟩, funext fun i => Subtype.ext (h i)⟩
  have := f.finrank_range_add_finrank_ker
  rwa [hr, (LinearEquiv.ofBijective e he).finrank_eq, finrank_pi_fintype, finrank_prod, finrank_fintype_fun_eq_card] at this

variable [CA.IsCNL A]

theorem finite_cocycles (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S) :
    FiniteDimensional κ (ρ.cocycles A S) := by
  obtain ⟨m, n, D, u, u', P, -⟩ := hρ.exists_presents_Z1 hK hS
  exact (P.equiv κ).finiteDimensional

theorem finrank_cocycles (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S) (hv : IsReps K S v) :
    finrank κ (ρ.cocycles A S) = finrank κ ((ρ.tate A).selmerCocyclesTrivialOn A S S) +
      ∑ i, finrank κ (localInv (ρ.tate A).lin (v i)) + K.toSubgroup.index / 2 * Fintype.card ι := by
  obtain ⟨m, n, D, u, u', P, P', e⟩ := hρ.exists_presents_Z1 hK hS
  have h1 : D.rank + finrank κ (ρ.cocycles A S) = n := finrank_of_presents P
  have h2 := finrank_of_presents P'
  rw [rank_transpose] at h2
  rw [finrank_H1 hS.stable (pPlaces_nonempty.mono hS.pPlaces_subset) (hρ.tate hS.pPlaces_subset) hv (P'.equiv κ).finiteDimensional]
  linarith

theorem finrank_selmerCocyclesTrivialOn (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hZ : IsStable K Z) (hZS : Z ⊆ S)
    (hρ : ρ.IsRep A S) (hv : IsReps K Z v) (hv' : IsReps K (S \ Z) v') :
    finrank κ (ρ.selmerCocyclesTrivialOn A S Z) + ∑ i, finrank κ (localInv ρ.lin (v i)) + (∑ i, Dual.pDeg K (v i)) * Fintype.card ι =
    finrank κ ((ρ.tate A).selmerCocyclesTrivialOn A S (S \ Z)) + ∑ i, finrank κ (localInv (ρ.tate A).lin (v' i)) +
      K.toSubgroup.index / 2 * Fintype.card ι := by
  have h0 : ∀ ρ : MatRep K.toSubgroup ι κ, ρ.selmerCocyclesTrivialOn A S ∅ = ρ.cocycles A S := fun ρ =>
    inf_eq_left.2 fun _ _ _ h => h.elim
  have hρ' := hρ.tate hS.pPlaces_subset
  rcases Z.eq_empty_or_nonempty with rfl | h1
  · have : IsEmpty σ := ⟨hv.mem⟩
    rw [Set.diff_empty] at hv' ⊢
    rw [h0, finrank_cocycles hK hS hρ hv']; simp
  rcases (S \ Z).eq_empty_or_nonempty with h2 | h2
  · obtain rfl := hZS.antisymm (Set.diff_eq_empty.1 h2)
    have : IsEmpty σ' := ⟨fun i => (hv'.mem i).2 (hv'.mem i).1⟩
    obtain ⟨d, hd⟩ := two_dvd_index hK
    rw [h2, h0, finrank_cocycles hK hS hρ' hv, MatRep.tate_tate, sum_pDeg_level hS hv, hd]
    simp; ring
  obtain ⟨m, n, D, u, u', P, P', e⟩ := hρ.exists_presents_dual hK hS hZ hZS h1 h2 hv
  rw [finrank_H1 hZ h1 hρ hv (P.equiv κ).finiteDimensional,
    finrank_H1 (stable_diff hS.stable hZ) h2 hρ' hv' (P'.equiv κ).finiteDimensional]
  have h1 := finrank_of_presents P
  have h2 := finrank_of_presents P'
  rw [rank_transpose] at h2
  omega

end ArtinSoluble.Selmer
