import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.DimensionCount
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.CommonBasis
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module Density Charts

variable {p : ℕ} [Fact p.Prime] {σ ν A κ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {E : ImagQuad p} {S T Z Z₁ Z₂ : Set (Place p)}
  {ℓ : ν → κ} {𝒞 : Set (Marked p)} {H : Subgroup K.toSubgroup} {g : K.toSubgroup}
  {U U' : Submodule κ (K.toSubgroup → ν → κ)}

noncomputable def fClass (ρ : MatRep K.toSubgroup ν κ) (ℓ : ν → κ) (φ : K.toSubgroup) (h : ℓ ᵥ* ρ φ = ℓ) :
    (K.toSubgroup → ν → κ) ⧸ LinearMap.range (cobd ρ.lin) →ₗ[κ] κ :=
  Submodule.liftQ _ (dotProductBilin κ κ ℓ ∘ₗ LinearMap.proj φ) (by rintro _ ⟨x, rfl⟩; simp [dotProduct_mulVec, h])

theorem exists_lines (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S)
    (hU : U ≤ ρ.cocycles A S) (hU' : U' ≤ (ρ.tate A).cocycles A S)
    (hd : finrank κ (classes ρ.lin U) ≤ finrank κ (classes (ρ.tate A).lin U')) :
    ∃ (n : ℕ) (Q : Fin n → Marked p) (e : Fin n → ν → κ), (∀ i, Q i ∈ 𝒞) ∧ (∀ i, (Q i).w.I ≤ K) ∧
      ρ.Lined A E S Z Q (fun _ => ℓ) ∧ (∀ i, ℓ ⬝ᵥ e i = 1 ∧ ρ (inK K (Q i).φ) *ᵥ e i = e i) ∧
      (∀ h ∈ U, (∀ i, ℓ ⬝ᵥ h (inK K (Q i).φ) = 0) → h ∈ LinearMap.range (cobd ρ.lin)) ∧
      ∀ c : Fin n → κ, ∃ h' ∈ U', ∀ i, e i ⬝ᵥ h' (inK K (Q i).φ) = c i := by
  have := finiteDim hZ.le hZ.level hρ hU
  have := finiteDim hZ.le hZ.level (hρ.tate hZ.level.pPlaces_subset) hU'
  have : FiniteDimensional κ (classes ρ.lin U) := Module.Finite.map _ _
  have : FiniteDimensional κ (classes (ρ.tate A).lin U') := Module.Finite.map _ _
  let Ω := {q : Marked p // IsLineMat 1 (ρ (inK K q.φ)) ℓ 0 0 ∧ q.IsDeep K ∧ q ∈ 𝒞 ∧ q.w ∉ S ∧ q.w.I ≤ K}
  choose e he using fun q : Ω => q.2.1.exists_fixed
  obtain ⟨X, hX, hI⟩ := K.exists_level
  obtain ⟨q, hq, h1, h2⟩ := CommonBasis.exists_bijective hd
    (fun q : Ω => fClass ρ ℓ (inK _ q.1.φ) (by simpa using q.2.1.vecMul_φ) ∘ₗ Submodule.subtype _)
    (fun q : Ω => fClass (ρ.tate A) (e q) _ (vecMul_tate q.2.2.1 (he q).2) ∘ₗ Submodule.subtype _)
    (fun w z => w.1.w ∉ z.1.w.prime K) (fun w z a b => a (by rw [Place.prime_eq_of_mem b]; exact Place.mem_prime_self _ _))
    (by
      rintro n q ⟨_, h, hh, rfl⟩ ⟨_, h', hh', rfl⟩ h0 h0'
      obtain ⟨z, hz, hd, hT, hl, hf, e', he', hf'⟩ := h𝒞 _
        (level (hZ.level.union (hX.mono le_top).toIsPrimeSet) fun i => (q i).1) (fun _ a => .inl (.inl a))
        h (hU hh) h' (hU' hh') (fun a => h0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (mem_range_iff.2 a))))
        (fun a => h0' (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (mem_range_iff.2 a))))
      let w : Ω := ⟨z, hl, hd, hz, fun a => hT (.inl (.inl a)), hI _ fun a => hT (.inl (.inr a))⟩
      refine ⟨w, fun i a => hT (.inr (Set.mem_iUnion.2 ⟨i, a⟩)), hf, fun a : e w ⬝ᵥ h' (inK _ z.φ) = 0 => hf' ?_⟩
      rw [eq_smul_of_fixed hl (he w) he', smul_dotProduct, a, smul_zero])
  refine ⟨_, fun i => (q i).1, fun i => e (q i), fun i => (q i).2.2.2.1, fun i => (q i).2.2.2.2.2,
    ⟨hp, hZ, hρ, ⟨fun i => (q i).2.2.1, fun i => (q i).2.2.2.2.1, fun i j g hg a =>
      by_contra fun b => hq (Ne.symm b) ⟨g, hg, a⟩⟩, fun i => (q i).2.1⟩, fun i => he _, fun h hh hf => ?_, fun c => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).1
      (congrArg Subtype.val ((injective_iff_map_eq_zero _).1 h1.1 ⟨_, h, hh, rfl⟩ (funext hf)))
  · obtain ⟨⟨_, h', hh', rfl⟩, a⟩ := h2 c
    exact ⟨h', hh', congrFun a⟩

theorem exists_kill (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S)
    {w : σ → Marked p} (hw : IsNew K ∅ w) (hwS : ∀ j, (w j).w ∈ S) (hwI : ∀ j, (w j).w.I ≤ K)
    (hS : S ⊆ Z₁ ∪ Z₂ ∪ primes K w) (hU' : U' ≤ (ρ.tate A).selmerCocyclesTrivialOn A S Z₂)
    (ho : ∀ j, ∀ h ∈ U, ∀ T, h ∈ ρ.cocycles A T → ∀ h' ∈ U', pair A ρ (w j) h h' = 0)
    (hd : finrank κ (classes ρ.lin (ρ.selmerCocyclesTrivialOn A S Z₁ ⊓ U)) ≤ finrank κ (classes (ρ.tate A).lin U')) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ (∀ i, (Q i).w.I ≤ K) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁, h ∈ U → (∀ i, ℓ ⬝ᵥ h (inK K (Q i).φ) = 0) →
        h ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨n, Q, e, hQ, hI, hL, he, h1, h2⟩ :=
    exists_lines h𝒞 hp hZ hρ (inf_le_left.trans inf_le_left) (hU'.trans inf_le_left) hd
  refine ⟨n, Q, hQ, hI, hL, fun h hh hU hf => h1 h ⟨⟨mem_cocycles_of_s hL hh.1 fun i => ?_, hh.2⟩, hU⟩ hf⟩
  obtain ⟨h', hh', hf'⟩ := h2 (Pi.single i 1)
  obtain ⟨ψ⟩ := padicHom_nonempty hρ.p_mem
  have hc : h' ∈ (ρ.tate A).cocycles A (S ∪ primes K Q) := cocycles_mono Set.subset_union_left (hU' hh').1
  have hN : IsNew K.toSubgroup ∅ (Sum.elim w Q) := ⟨Sum.forall.2 ⟨hw.deep, hL.new.deep⟩, fun _ => id, fun i j g hg a =>
    inj_sum hL.new hZ.level.stable hwS hw.inj i j g hg (by cases i <;> cases j <;> exact a)⟩
  have := recip hp hZ.le (level hZ.level Q) (hρ.mono Set.subset_union_left) hN (Sum.forall.2 ⟨hwI, hI⟩) (Z₂ := Z₂)
    (by simp only [primes, Set.iUnion_sum, ← Set.union_assoc]; exact Set.union_subset_union_left _ hS) hh ⟨hc, (hU' hh').2⟩ ψ
  simpa [fun j => ho j h hU _ hh.1 h' hh', pair_line hL he hh.1 hc, hf, hf', Pi.single_apply,
    wt_ne_zero ψ (hL.new.deep i) (hI i)] using this

theorem exists_galVec_ne_zero (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z)
    (hρ : ρ.IsRep A S) (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ρ.galVec A S Z Q (fun _ => ℓ) (sel Finset.univ) ≠ 0 := by
  have : CA.IsCNL A := ⟨⟩
  have hd := Selmer.finrank_Sel_regular hp hZ hρ (Q := ∅) (w := Empty.elim) ⟨nofun, nofun, nofun⟩ (by simp) reg
    fun v hv => reg' v hv.1
  obtain ⟨n, Q, hQ, -, hL, h⟩ := exists_kill h𝒞 hp hZ hρ (w := Empty.elim) ⟨nofun, nofun, nofun⟩ nofun nofun
    (Z₁ := Z) (Z₂ := S \ Z) (U := ⊤) (by simp) le_rfl nofun (by rw [inf_top_eq]; exact hd.le)
  exact ⟨n, Q, hQ, hL, (hL.galVec_ne_zero_iff reg _).2 fun k hk a => h k hk trivial (by simpa [sel] using a)⟩

theorem finrank_classes (ρ : MatRep K.toSubgroup ν κ) (U : Submodule κ (K.toSubgroup → ν → κ)) [FiniteDimensional κ U] :
    finrank κ (classes ρ.lin U) + finrank κ ↥(U ⊓ LinearMap.range (cobd ρ.lin)) = finrank κ U := by
  rw [← rank_nullity U (LinearMap.range (cobd ρ.lin)).mkQ, Submodule.ker_mkQ]; rfl

theorem exists_kill_unramified (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z)
    (hρ : ρ.IsRep A S) {w : Marked p} (hw : w.IsDeep K) (hwI : w.w.I ≤ K) (hwZ : w.w ∈ Z)
    (reg : ∀ v ∈ Z \ w.w.prime K, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), (∀ i, Q i ∈ 𝒞) ∧ ρ.Lined A E S Z Q (fun _ => ℓ) ∧
      ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) (Z \ w.w.prime K), (∃ x, h (inK K w.τ) = ρ (inK K w.τ) *ᵥ x - x) →
        (∀ i, ℓ ⬝ᵥ h (inK K (Q i).φ) = 0) → ∃ x, ∀ g, h g = ρ g *ᵥ x - x := by
  have : CA.IsCNL A := ⟨⟩
  have hZS : Z ⊆ S := hZ.upper.trans Set.diff_subset
  have hL0 := lined_tate (ℓ := Empty.elim) (e := Empty.elim) (Q := Empty.elim) ⟨hp, hZ, hρ, ⟨nofun, nofun, nofun⟩, nofun⟩ nofun
  have hN : IsNew K.toSubgroup ∅ fun _ : Unit => w := ⟨fun _ => hw, fun _ => id, fun _ _ _ _ _ => rfl⟩
  have hR : IsReps K.toSubgroup (w.w.prime K) fun _ : Unit => w.w :=
    ⟨fun _ => Place.mem_prime_self _ _, fun _ a => ⟨(), a⟩, hN.inj⟩
  have hwp : ∀ v ∈ w.w.prime K, v ∉ pPlaces p := by
    rintro _ ⟨g, -, rfl⟩; simpa using hw.moving.not_mem_pPlaces
  have hS : S ⊆ Z \ w.w.prime K ∪ S \ Z ∪ primes K fun _ : Unit => w := fun v hv => by simp; tauto
  have count := Selmer.finrank_Sel_regular hp hL0.bal hL0.rep hR
  rw [tate_tate, Set.diff_diff_cancel_left hZS, Fintype.sum_unique] at count
  specialize count (fun v hv => ⟨by obtain ⟨g, hg, rfl⟩ := hv; exact hZ.stable g hg _ hwZ,
    fun a => hwp v hv (E.star.P_subset a)⟩) reg' reg
  let τ := inK K.toSubgroup w.τ
  let φ := inK K.toSubgroup w.φ
  let ev (g : K.toSubgroup) : (K.toSubgroup → ν → κ) →ₗ[κ] ν → κ := LinearMap.proj g
  let U := ρ.selmerCocyclesTrivialOn A S (Z \ w.w.prime K) ⊓ LinearMap.ker (ev τ)
  let X := (ρ.tate A).selmerCocyclesTrivialOn A S (S \ Z)
  let V₀ := LinearMap.ker (ρ.lin τ - 1)
  let β := (dotProductBilin κ κ).flip ∘ₗ (ρ.tate A φ).mulVecLin ∘ₗ ev τ
  have hV : ∀ h T, h ∈ ρ.cocycles A T → h τ = 0 → h φ ∈ V₀ := fun h T hh a => by
    have := rel hw hh
    rw [show h (inK _ w.τ) = 0 from a, zero_add, mulVec_zero, add_zero] at this
    exact sub_eq_zero.2 this
  have hβ : ∀ h h', h τ = 0 → pair A ρ w h h' = -β h' (h φ) := fun h h' a => by
    rw [pair, show h (inK _ w.τ) = 0 from a, zero_dotProduct, zero_sub]; rfl
  have : FiniteDimensional κ U := finiteDim hZ.le hZ.level hρ (inf_le_left.trans inf_le_left)
  have : FiniteDimensional κ X := finiteDim hZ.le hZ.level hL0.rep inf_le_left
  have : FiniteDimensional κ (ρ.selmerCocyclesTrivialOn A S Z) := finiteDim hZ.le hZ.level hρ inf_le_left
  have : FiniteDimensional κ (ρ.SelmerClasses A S Z) := Module.Finite.map _ _
  obtain ⟨ψ⟩ := padicHom_nonempty hρ.p_mem
  obtain ⟨U', hU', ho, d1⟩ := exists_orthogonal β X (V₁ := U.map (ev φ)) (V₀ := V₀)
    (by rintro _ ⟨h, hh, rfl⟩; exact hV h S hh.1.1 hh.2) (by
      rintro h' hh' _ ⟨h, hh, rfl⟩
      have := recip hp hZ.le hZ.level hρ hN (fun _ => hwI) hS hh.1 hh' ψ
      rwa [Fintype.sum_unique, mul_eq_zero_iff_left (wt_ne_zero ψ hw hwI), hβ h h' hh.2, neg_eq_zero] at this)
  have := Submodule.finiteDimensional_of_le hU'
  have hd : finrank κ (classes ρ.lin U) ≤ finrank κ (classes (ρ.tate A).lin U') := by
    have d2 := rank_nullity U (ev φ)
    have d3 := finrank_classes ρ U
    have d4 := finrank_classes ρ (U ⊓ LinearMap.ker (ev φ))
    have d5 := finrank_classes (ρ.tate A) X
    have d6 := finrank_classes (ρ.tate A) U'
    have d7 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.range (cobd (ρ.tate A).lin)) hU')
    have d8 : finrank κ (classes ρ.lin (U ⊓ LinearMap.ker (ev φ))) ≤ finrank κ (ρ.SelmerClasses A S Z) := by
      refine Submodule.finrank_mono (Submodule.map_mono fun h hh => ⟨hh.1.1.1, fun z hz => ?_⟩)
      by_cases a : z ∈ w.w.prime K
      · refine trivialOn_of_reps hR hh.1.1.1 (fun _ => ⟨0, fun g hg => ?_⟩) z a
        simpa using eq_on_D (S := S) hw hh.1.1.1 (Submodule.zero_mem _) hh.1.2 hh.2 g hg
      · exact hh.1.1.2 z ⟨hz, a⟩
    have d9 : finrank κ ↥(U ⊓ LinearMap.ker (ev φ) ⊓ LinearMap.range (cobd ρ.lin)) ≤ finrank κ (localInv ρ.lin w.w) := by
      refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (cobd ρ.lin) _)
      rintro _ ⟨hh, x, rfl⟩
      exact ⟨x, mem_localInv_of hρ hw (sub_eq_zero.1 hh.1.2) (sub_eq_zero.1 hh.2), rfl⟩
    have hinj : Function.Injective (cobd ρ.lin) := (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨v, hv⟩ := E.nonempty_Pbar
      exact (reg v ⟨hZ.lower hv, fun a => hwp v a hv.1⟩).le fun g _ => sub_eq_zero.1 (congrFun hx g)
    have d10 : finrank κ V₀ ≤ finrank κ ↥(U ⊓ LinearMap.range (cobd ρ.lin)) := by
      refine (V₀.equivMapOfInjective _ hinj).finrank_eq.le.trans (Submodule.finrank_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨hρ.range_cobd_le _ ⟨x, rfl⟩, hx⟩, x, rfl⟩
    change finrank κ (classes (ρ.tate A).lin X) = _ at count
    omega
  obtain ⟨n, Q, hQ, -, hL, hk⟩ := exists_kill h𝒞 hp hZ hρ hN (fun _ => hZS hwZ) (fun _ => hwI) hS hU'
    (U := LinearMap.ker (ev τ)) (fun _ h a T hh h' hh' => by rw [hβ h h' a, ho h' hh' _ (hV h T hh a), neg_zero]) hd
  refine ⟨n, Q, hQ, hL, fun h hh ⟨x, hx⟩ hf => mem_range_iff.1 ?_⟩
  refine (Submodule.sub_mem_iff_left _ (LinearMap.mem_range_self _ x)).1 (hk _ (Submodule.sub_mem _ hh
    ((hρ.mono Set.subset_union_left).range_cobd_le _ ⟨x, rfl⟩)) (sub_eq_zero.2 hx) fun i => ?_)
  simp [hf, dotProduct_mulVec, ℓ_φ hL i]

theorem exists_prime (hH : IsDeepCoset S H g) (hT : IsLevel K T) (hST : S ⊆ T) {γ} (hγ : γ ∈ H) :
    ∃ q ∈ coset H g, q.IsDeep K ∧ q.w.I ≤ K ∧ q.w.tame q.τ = 1 ∧ (∀ x : 𝔾 p, x • q.w ∉ T) ∧
      ∀ (ρ : MatRep K.toSubgroup ν κ), ∀ h ∈ ρ.cocycles A T, h (inK K q.φ) = h (γ * g) := by
  obtain ⟨q, hq, hD, ht, hn, hr, he, -⟩ := chebotarev hT.toIsPrimeSet (γ * g).2 Set.countable_empty
  have hd : q.IsDeep K := ⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (by simp [he, hH.eps_H γ hγ, hH.eps_g])⟩
  refine ⟨q, ⟨inK _ q.φ * (γ * g)⁻¹ * γ, H.mul_mem (hH.ramKer_le _ (ramKer_mono le_rfl hST ?_)) hγ, ?_⟩, hd,
    q.w.I_le_D.trans hD, ht, hn, fun ρ h hh => ?_⟩
  · simpa [coe_φ hd, mul_assoc] using conj_mem_ramKer (γ * g).2 hr
  · simp [coe_φ hd, mul_assoc]
  · have := IsContCocycle.mul hh (γ * g) ((γ * g)⁻¹ * inK _ q.φ)
    rwa [mul_inv_cancel_left, IsContCocycle.ramKer hh hT.stable (g := (γ * g)⁻¹ * inK _ q.φ) (by simpa [coe_φ hd] using hr),
      map_zero, add_zero] at this

theorem apply_coset (h1 : SahLemmaHypotheses ρ.lin H) {q : Marked p} (hq : q ∈ coset H g) : ρ (inK K q.φ) = ρ g := by
  obtain ⟨γ, hγ, e⟩ := hq
  have : ρ γ = 1 := ext_iff_mulVec.2 fun v => (LinearMap.congr_fun (h1.trivial γ hγ) v).trans (one_mulVec v).symm
  rw [e, inK_coe, map_mul, this, one_mul]

theorem two_ne (hp : p ≠ 2) (hA : (p : A) ∈ nonunits A) : (2 : κ) ≠ 0 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have := ((IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hA).map (algebraMap A κ)).ne_zero
  rw [map_sub, map_natCast, hk] at this
  intro h; simp [h] at this

theorem seesPairs_coset (hp : p ≠ 2) (hρ : ρ.IsRep A S) (hH : IsDeepCoset S H g) (h1 : SahLemmaHypotheses ρ.lin H)
    (h2 : SahLemmaHypotheses (ρ.tate A).lin H) (hℓ : IsLineMat 1 (ρ g) ℓ 0 0) {X : Set (Place p)} (hX : (Place.char '' X).Finite)
    (h𝒞 : ∀ q ∈ coset H g, q.w.I ≤ K → q.w.tame q.τ = 1 → (∀ x : 𝔾 p, x • q.w ∉ X) → q ∈ 𝒞) :
    ρ.SeesPairs A S 𝒞 ℓ := by
  intro T hT hST h hh h' hh' h0 h0'
  obtain ⟨e, he, hf⟩ := hℓ.exists_fixed
  obtain ⟨γ, hγ, a, a'⟩ := h1.exists_two_ne_zero (two_ne hp hρ.p_mem) h2 (IsContCocycle.mul hh) (IsContCocycle.mul hh') h0 h0'
    (ℓ := dotProductBilin κ κ ℓ) (ℓ' := dotProductBilin κ κ e)
    (fun a => one_ne_zero (he.symm.trans (LinearMap.congr_fun a e)))
    (fun a => one_ne_zero ((he.symm.trans (dotProduct_comm _ _)).trans (LinearMap.congr_fun a ℓ))) g
  have hS : S ⊆ T ∪ primesOf K X := hST.trans Set.subset_union_left
  obtain ⟨q, hq, hd, hI, ht, hn, hv⟩ := exists_prime (A := A) (ν := ν) (κ := κ) hH (hT.union (isPrimeSet_primesOf _ hX)) hS hγ
  refine ⟨q, h𝒞 q hq hI ht fun x b => hn x (.inr ⟨_, b, 1, one_mem _, one_smul _ _⟩), hd,
    fun b => hn 1 (.inl (by simpa using b)), ?_⟩
  rw [apply_coset h1 hq, hv _ h (cocycles_mono hS hh), hv _ h' (cocycles_mono hS hh')]
  exact ⟨hℓ, a, e, hf, a'⟩

end ArtinSoluble.Bundle
