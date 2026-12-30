import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module

section Linear

variable {κ V Y : Type} [Field κ] [AddCommGroup V] [Module κ V] [AddCommGroup Y] [Module κ Y]

theorem rank_nullity (C : Submodule κ V) [FiniteDimensional κ C] (f : V →ₗ[κ] Y) :
    finrank κ (C.map f) + finrank κ ↥(C ⊓ LinearMap.ker f) = finrank κ C := by
  rw [← (f ∘ₗ C.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq C, LinearMap.ker_comp, Submodule.map_comap_subtype]

theorem exists_orthogonal (β : Y →ₗ[κ] V →ₗ[κ] κ) [FiniteDimensional κ V] (X : Submodule κ Y) [FiniteDimensional κ X]
    {V₁ V₀ : Submodule κ V} (h : V₁ ≤ V₀) (h1 : ∀ x ∈ X, ∀ v ∈ V₁, β x v = 0) :
    ∃ U ≤ X, (∀ x ∈ U, ∀ v ∈ V₀, β x v = 0) ∧ finrank κ X + finrank κ V₁ ≤ finrank κ U + finrank κ V₀ := by
  let f := V₀.dualRestrict ∘ₗ β
  refine ⟨X ⊓ LinearMap.ker f, inf_le_left, fun x hx v hv => LinearMap.congr_fun (LinearMap.mem_ker.1 hx.2) ⟨v, hv⟩, ?_⟩
  have a := rank_nullity X f
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (V₁.comap V₀.subtype)
  have c := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have d : X.map f ≤ (V₁.comap V₀.subtype).dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun v hv => h1 x hx v hv
  have := Submodule.finrank_mono d
  omega

theorem presents_equiv {A R I ν m n : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype n] {F : Families A R I ν}
    {D : Matrix m n R} {u} (P : Presents F D u) : Nonempty (LinearMap.ker D.mulVecLin ≃ₗ[R] F R) :=
  ⟨.ofBijective ((LinearMap.pi fun t => (u t).mulVecLin).restrict fun _ hx => (P R).mapsTo hx) (P R).bijective⟩

end Linear

variable {p : ℕ} [Fact p.Prime] {ι σ ν A κ : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype σ] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {E : ImagQuad p} {S T Z Z₁ Z₂ : Set (Place p)}
  {Q : ι → Marked p} {ℓ e : ι → ν → κ} {q : Marked p} {h h' : K.toSubgroup → ν → κ}

theorem finiteDim (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) {U} (hU : U ≤ ρ.cocycles A S) :
    FiniteDimensional κ U := by
  obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_Z1 (E.complex.mono hK) hS
  have : FiniteDimensional κ (ρ.cocycles A S) := (presents_equiv P).some.finiteDimensional
  exact Submodule.finiteDimensional_of_le hU

variable (κ) in
noncomputable def wt (ψ : ℤ_[p] →+* A) (q : Marked p) : κ := algebraMap A κ (ψ (Ring.inverse (q.w.tame q.τ)))

theorem isUnit_tame (hq : q.IsDeep K) (hu : q.w.I ≤ K) : IsUnit (q.w.tame q.τ) := by
  obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn hq.moving.not_mem_pPlaces 1
  exact isUnit_of_dvd_one (e ▸ hq.isTau.2 τ ⟨hτ, hu hτ⟩)

theorem wt_ne_zero (ψ : ℤ_[p] →+* A) (hq : q.IsDeep K) (hu : q.w.I ≤ K) : wt κ ψ q ≠ 0 :=
  (((isUnit_tame hq hu).ringInverse.map ψ).map (algebraMap A κ)).ne_zero

theorem recip (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) (hQ : IsNew K T Q)
    (hu : ∀ i, (Q i).w.I ≤ K) (hZ : S ⊆ Z₁ ∪ Z₂ ∪ primes K Q) (hh : h ∈ ρ.selmerCocyclesTrivialOn A S Z₁)
    (hh' : h' ∈ (ρ.tate A).selmerCocyclesTrivialOn A S Z₂) (ψ : ℤ_[p] →+* A) : ∑ i, wt κ ψ (Q i) * pair A ρ (Q i) h h' = 0 := by
  have : CA.IsCNL A := ⟨⟩
  have := Selmer.reciprocity hp (E.complex.mono hK) hS hρ hh.1 hh'.1 (isReps_iUnion hQ.inj)
    (τ := fun i => inK _ (Q i).τ) (φ := fun i => inK _ (Q i).φ)
    (fun i => by rw [coe_τ (hQ.deep i), coe_φ (hQ.deep i)]; exact hQ.deep i) hu
    (fun v hv => ((hZ hv.1).resolve_right hv.2).imp (by rintro a _ rfl; exact hh.2 _ a) (by rintro a _ rfl; exact hh'.2 _ a))
    ψ (fun i => Ring.inverse ((Q i).w.tame (Q i).τ)) 1 fun i => by
      rw [coe_τ (hQ.deep i)]; exact Ring.inverse_mul_cancel _ (isUnit_tame (hQ.deep i) (hu i))
  simpa only [Algebra.smul_def, wt, pair] using this

theorem finrank_localInv (hL : ρ.Lined A E S Z Q ℓ) (i : ι) : finrank κ (localInv ρ.lin (Q i).w) = 1 := by
  obtain ⟨e, he⟩ := (hL.line i).exists_fixed
  rw [localInv_line hL i he, finrank_span_singleton]
  rintro rfl; simp at he

theorem diff_eq (hL : ρ.Lined A E S Z Q ℓ) (h1 : Z₁ ⊆ S) : (S ∪ primes K Q) \ Z₁ = S \ Z₁ ∪ primes K Q := by
  rw [Set.union_diff_distrib]
  exact congrArg _ (sdiff_eq_left.2 (Set.disjoint_left.2 fun v a b => not_mem_of_primes hL.new hL.bal.level.stable a (h1 b)))

theorem finrank_relaxed (hL : ρ.Lined A E S Z Q ℓ) (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) : finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z) =
      finrank κ ((ρ.tate A).SelmerClasses A (S ∪ primes K Q) (S \ Z ∪ primes K Q)) + Fintype.card ι := by
  have : CA.IsCNL A := ⟨⟩
  choose e he using fun i => (hL.line i).exists_fixed
  have hd := diff_eq hL (hL.bal.upper.trans Set.diff_subset)
  have := Selmer.finrank_Sel_regular hL.odd (E := E) ⟨hL.bal.le, level hL.bal.level Q, hL.bal.stable, hL.bal.lower,
    hL.bal.upper.trans (Set.diff_subset_diff_left Set.subset_union_left)⟩ (hL.rep.mono Set.subset_union_left)
    (isReps_iUnion hL.new.inj) (fun v hv => ⟨hd.ge (.inr hv), fun a =>
      not_mem_of_primes hL.new hL.bal.level.stable hv (hL.bal.level.pPlaces_subset (E.P_subset a))⟩) reg
    fun v hv => reg' v ⟨hv.1.1.resolve_right hv.2, hv.1.2⟩
  rw [this, hd, Finset.sum_congr rfl fun i _ => finrank_localInv (lined_tate hL he) i]
  simp

theorem selmer_eq_bot_iff : ρ.SelmerClasses A S Z = ⊥ ↔ ρ.selmerCocyclesTrivialOn A S Z ≤ LinearMap.range (cobd ρ.lin) := by
  rw [SelmerClasses, classes, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]

theorem selmer_eq_bot_of_detects (hL : ρ.Lined A E S Z Q ℓ) (he : ∀ i, e i ᵥ* ρ (inK K (Q i).φ) = e i) (hD : ρ.Detects A S Q e) :
    ρ.SelmerClasses A (S ∪ primes K Q) (Z₁ ∪ primes K Q) = ⊥ := by
  refine selmer_eq_bot_iff.2 fun h hh => mem_range_iff.2 (hD h (mem_cocycles_of_s hL hh.1 fun i => ?_) fun i => ?_)
  · exact congrFun ((trivialOn_primes_iff hL hh.1).1 fun v hv => hh.2 v (.inr hv)) (.inl i)
  · obtain ⟨x, hx⟩ := hh.2 _ (.inr (mem_primes _ Q i))
    simp [hx _ (φ_smul (hL.new.deep i)), dotProduct_mulVec, he]

theorem dual_eq_bot (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.IsBundlePoint A S Q ℓ) :
    (ρ.tate A).SelmerClasses A (S ∪ primes K Q) (Z₁ ∪ primes K Q) = ⊥ := by
  choose e he using fun i => (hL.line i).exists_fixed
  obtain ⟨e', he', hD⟩ := hk.detects_tate
  exact selmer_eq_bot_of_detects (lined_tate hL he) (fun i => vecMul_tate (hL.new.deep i) (he' i)) hD

theorem finrank_L (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.IsBundlePoint A S Q ℓ) :
    finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z) = Fintype.card ι := by
  rw [finrank_relaxed hL (fun v hv => hk.reg v (hL.bal.upper hv).1) fun v hv => hk.reg_tate v hv.1, dual_eq_bot hL hk]
  simp

theorem finrank_strict (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.IsBundlePoint A S Q ℓ) (h1 : Z₁ ⊆ S) (hs : IsStable K Z₁)
    {v : σ → Place p} (hv : IsReps K Z₁ v) :
    finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z₁) + (∑ j, Dual.pDeg K (v j)) * Fintype.card ν =
      Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν := by
  have : CA.IsCNL A := ⟨⟩
  choose e he using fun i => (hL.line i).exists_fixed
  obtain ⟨n, w, hw⟩ := (hL.bal.level.toIsPrimeSet.diff hs).exists_reps
  have hw' : IsReps K.toSubgroup ((S ∪ primes K Q) \ Z₁) (Sum.elim w fun i => (Q i).w) := by
    rw [diff_eq hL h1]
    refine ⟨?_, ?_, inj_sum hL.new hL.bal.level.stable (fun j => (hw.mem j).1) hw.inj⟩
    · rintro (i | i); exacts [.inl (hw.mem i), .inr (mem_primes _ Q i)]
    · exact fun z hz => Sum.exists.2 (hz.imp (hw.surj z) Set.mem_iUnion.1)
  have h0 : ∀ r : MatRep K.toSubgroup ν κ, (∀ v ∈ S, localInv r.lin v = ⊥) → r.lin.invariants = ⊥ := fun r hr =>
    eq_bot_iff.2 fun x hx => (hr _ (hL.bal.level.pPlaces_subset E.v_mem)).le fun g _ => hx g
  have := Selmer.finrank_Sel hL.odd (E.complex.mono hL.bal.le) (level hL.bal.level Q) hs (h1.trans Set.subset_union_left)
    (hL.rep.mono Set.subset_union_left) hv hw'
  have a : ∑ i, finrank κ (localInv ρ.lin (v i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hk.reg _ (h1 (hv.mem i)), finrank_bot]
  have b : ∀ i, finrank κ (localInv (ρ.tate A).lin (Sum.elim w (fun i => (Q i).w) i)) = 
      Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1) i := by
    rintro (i | i)
    · exact Submodule.finrank_eq_zero.2 (hk.reg_tate _ (hw.mem i).1)
    · exact finrank_localInv (lined_tate hL he) i
  rw [diff_eq hL h1, dual_eq_bot hL hk, h0 _ hk.reg, h0 _ hk.reg_tate, a, Finset.sum_congr rfl fun i _ => b i,
    ← Subgroup.relIndex_mul_index (show K.toSubgroup ≤ E.E from hL.bal.le), E.index_eq] at this
  simpa using this

end ArtinSoluble.Bundle
