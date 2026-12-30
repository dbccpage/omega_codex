import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical Polynomial
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) {M : CoordinatisedFunctionField K} {c ρ : K}
include h

theorem exists_scaling_gaussReduction_ne_zero (c : K) (hρ : ρ ≠ 0) {ι : Type} (s : Finset ι) (u : ι → RatFunc K) (hu : ∃ i ∈ s, u i ≠ 0) :
    ∃ (a : K) (u' : ι → RatFunc k), (∀ i ∈ s, G0 O π c ρ (RatFunc.C a * u i) (u' i)) ∧ ∃ i ∈ s, u' i ≠ 0 := by
  have key : ∀ i, ∃ (b : K) (w : RatFunc K) (w' : RatFunc k), u i = RatFunc.C b * w ∧ G0 O π c ρ w w' ∧ w' ≠ 0 := fun i => by
    by_cases h0 : u i = 0
    · exact ⟨0, _, _, by simp [h0], h.g0_C O.one_mem, by simp [h.one]⟩
    · obtain ⟨a, ha, w', h1, h2⟩ := h.g0_scale c hρ h0
      exact ⟨a⁻¹, _, _, by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul], h2, h1⟩
  choose b w w' e hw h0 using key
  obtain ⟨i, hi, hb, hs⟩ := IsResidueMap₂.scale_fam O s b (hu.imp fun i hi => ⟨hi.1, fun e0 => hi.2 (by simp [e i, e0])⟩)
  refine ⟨(b i)⁻¹, fun j => RatFunc.C (π (b j / b i)) * w' j, fun j hj => ?_, i, hi, by simpa [div_self hb, h.one] using h0 i⟩
  rw [e j, ← mul_assoc, ← map_mul, inv_mul_eq_div]
  exact h.g0_mul (h.g0_C (hs j hj)) (hw j)

variable {R : ValuationSubring M.F} (hG : IsGaussValuation₂ O M c ρ R) {L : Type} [Field L] {r : M.F → L} (hr : IsResidueMap₂ R r)
include hG hr

theorem residue_aeval_scaledCoord (χ : k[X] →+* L) (h1 : ∀ a ∈ O, r (M.κ a) = χ (Polynomial.C (π a))) (h2 : r ((M.x - M.κ c) / M.κ ρ) = χ Polynomial.X) (A : O[X]) :
    Polynomial.aeval ((M.x - M.κ c) / M.κ ρ) (A.map (algebraMap O K)) ∈ R ∧
      r (Polynomial.aeval ((M.x - M.κ c) / M.κ ρ) (A.map (algebraMap O K))) = χ (A.map h.hom) := by
  have ht : (M.x - M.κ c) / M.κ ρ ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (hG.2 0 O.zero_mem).le)
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    simp only [Polynomial.map_add, map_add]
    exact ⟨add_mem hA.1 hB.1, by rw [hr.add _ hA.1 _ hB.1, hA.2, hB.2]⟩
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have ha : M.κ a ∈ R := (hG.1 a).2 a.2
    exact ⟨mul_mem ha (pow_mem ht n), (hr.mul _ ha _ (pow_mem ht n)).trans (by rw [hr.pow ht, h1 a a.2, h2]; rfl)⟩

variable (φ : RatFunc k →+* L) (h1 : ∀ a ∈ O, r (M.κ a) = φ (RatFunc.C (π a))) (h2 : r ((M.x - M.κ c) / M.κ ρ) = φ RatFunc.X)
include h1 h2

theorem residue_algebraMap_of_gaussReduction {u : RatFunc K} {u' : RatFunc k} (hu : G0 O π c ρ u u') :
    algebraMap (RatFunc K) M.F u ∈ R ∧ r (algebraMap (RatFunc K) M.F u) = φ u' := by
  obtain ⟨A, B, hB, e1, e2⟩ := (h.g0_iff _ _ _ _).1 hu
  have hp := residue_aeval_scaledCoord h hG hr (φ.comp (algebraMap k[X] (RatFunc k))) (by simpa using h1) (by simpa using h2)
  have hC : ∀ a, algebraMap (RatFunc K) M.F (RatFunc.C a) = M.κ a := fun a => (IsScalarTower.algebraMap_apply K (RatFunc K) M.F a).symm
  have e3 := congrArg (algebraMap (RatFunc K) M.F) e1
  rw [map_mul, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, map_div₀, map_sub, hC, hC, ← CoordinatisedFunctionField.x] at e3
  have h0 : φ (algebraMap k[X] (RatFunc k) (B.map h.hom)) ≠ 0 := (map_ne_zero φ).2 (RatFunc.algebraMap_ne_zero hB)
  have h3 := (hp B).2.trans_ne h0
  have h4 := hr.div (hp A).1 (hp B).1 h3
  have h5 : Polynomial.aeval ((M.x - M.κ c) / M.κ ρ) (B.map (algebraMap O K)) ≠ 0 := fun e => h3 (by rw [e, hr.zero])
  rw [(hp A).2, (hp B).2, ← (eq_div_iff h5).2 e3, RingHom.comp_apply, RingHom.comp_apply, ← e2, map_mul, mul_div_cancel_right₀ _ h0] at h4
  exact h4

theorem residue_linear_relation_of_gaussReduction {ι : Type} (s : Finset ι) (u : ι → RatFunc K) (u' : ι → RatFunc k) (a : RatFunc K) (f : ι → M.F) (hf : ∀ i, f i ∈ R)
    (hu : ∀ i ∈ s, G0 O π c ρ (a * u i) (u' i)) (e : ∑ i ∈ s, u i • f i = 0) : ∑ i ∈ s, φ (u' i) * r (f i) = 0 := by
  have e1 : ∑ i ∈ s, algebraMap (RatFunc K) M.F (a * u i) * f i = 0 := by
    simp only [← Algebra.smul_def, mul_smul, ← Finset.smul_sum, e, smul_zero]
  have hg := fun i hi => residue_algebraMap_of_gaussReduction h hG hr φ h1 h2 (hu i hi)
  rw [← hr.zero, ← e1, hr.sum _ _ fun i hi => mul_mem (hg i hi).1 (hf i)]
  exact Finset.sum_congr rfl fun i hi => by rw [hr.mul _ (hg i hi).1 _ (hf i), (hg i hi).2]
end

theorem isResidueMap_residue_valuationSubring {F : Type} [Field F] (R : ValuationSubring F) :
    IsResidueMap₂ R fun f => if hf : f ∈ R then IsLocalRing.residue R ⟨f, hf⟩ else 0 where
  add a ha b hb := by
    simp only [dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb), ← map_add]; rfl
  mul a ha b hb := by
    simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  ker a ha := by
    simp only [dif_pos ha, IsLocalRing.residue_eq_zero_iff]
    exact R.valuation_lt_one_iff ⟨a, ha⟩
  sur y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨a, a.2, by simp only [dif_pos a.2]⟩

section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) {M : CoordinatisedFunctionField K} {c ρ : K}
  {R : ValuationSubring M.F} (hG : IsGaussValuation₂ O M c ρ R)
  (hB : ∀ A : K[X], (∀ i, A.coeff i ∈ O) → (∃ i, O.valuation (A.coeff i) = 1) → R.valuation (Polynomial.aeval ((M.x - M.κ c) / M.κ ρ) A) = 1)
include h hG hB

theorem exists_ratFunc_hom_residueField {L : Type} [Field L] {r : M.F → L} (hr : IsResidueMap₂ R r) :
    ∃ φ : RatFunc k →+* L, (∀ a ∈ O, r (M.κ a) = φ (RatFunc.C (π a))) ∧ r ((M.x - M.κ c) / M.κ ρ) = φ RatFunc.X := by
  let g : O →+* L := hr.hom.comp ((M.κ.comp O.subtype).codRestrict R fun a => (hG.1 a).2 a.2)
  have hk : RingHom.ker h.hom ≤ RingHom.ker g := fun a ha => by
    by_contra h0
    have h1 : r (M.κ a) ≠ 0 := h0
    have h2 := (hr.inv ((hG.1 a).2 a.2) h1).1
    rw [← map_inv₀, hG.1] at h2
    have h3 : (a : K) ≠ 0 := fun e => h1 (by rw [e, map_zero, hr.zero])
    have h4 := h.mul _ a.2 _ h2
    have h5 : π a = 0 := ha
    rw [mul_inv_cancel₀ h3, h.one, h5, zero_mul] at h4
    exact one_ne_zero h4
  let ψ : k →+* L := h.hom.liftOfSurjective h.hom_surjective ⟨g, hk⟩
  have hψ : ∀ a : O, ψ (h.hom a) = g a := fun a => RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  let χ : k[X] →+* L := Polynomial.eval₂RingHom ψ (r ((M.x - M.κ c) / M.κ ρ))
  have h1 : ∀ a ∈ O, r (M.κ a) = χ (Polynomial.C (π a)) := fun a ha => by
    simp only [χ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (hψ ⟨a, ha⟩).symm
  have h2 : r ((M.x - M.κ c) / M.κ ρ) = χ Polynomial.X := by simp [χ]
  have hi : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨A, rfl⟩ := Polynomial.map_surjective _ h.hom_surjective p
    by_contra h0
    have hA := residue_aeval_scaledCoord h hG hr χ h1 h2 A
    refine (hr.ne_zero_iff hA.1).2 (hB _ (fun i => by rw [Polynomial.coeff_map]; exact (A.coeff i).2) ?_) (hA.2.trans hp)
    have h3 := Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, Polynomial.coeff_map] at h3
    exact ⟨_, by rw [Polynomial.coeff_map]; exact (h.ne_zero_iff (Subtype.prop _)).1 h3⟩
  refine ⟨IsFractionRing.lift hi, fun a ha => ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap, h1 a ha]
  · rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, h2]

theorem exists_residueFunctionField (hρ : ρ ≠ 0) : ∃ (F : CoordinatisedFunctionField k) (r : M.F → F.F), IsResidueMap₂ R r ∧ (∀ a ∈ O, r (M.κ a) = F.κ (π a)) ∧ r ((M.x - M.κ c) / M.κ ρ) = F.x := by
  obtain ⟨L, _, r, hr⟩ : ∃ (L : Type) (_ : Field L) (r : M.F → L), IsResidueMap₂ R r := ⟨_, _, _, isResidueMap_residue_valuationSubring R⟩
  obtain ⟨φ, h1, h2⟩ := exists_ratFunc_hom_residueField h hG hB hr
  let : Algebra (RatFunc k) L := φ.toAlgebra
  let : Algebra k L := (φ.comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) L := by
    let b := Module.Basis.ofVectorSpace (RatFunc k) L
    choose f hf e using fun i => hr.sur (b i)
    have hl : LinearIndependent (RatFunc K) f := by
      rw [linearIndependent_iff']
      intro s u hu i hi
      by_contra h0
      obtain ⟨a, u', h3, j, hj, h4⟩ := exists_scaling_gaussReduction_ne_zero h c hρ s u ⟨i, hi, h0⟩
      have h5 := residue_linear_relation_of_gaussReduction h hG hr φ h1 h2 s u u' _ f hf h3 hu
      simp only [e] at h5
      exact h4 (linearIndependent_iff'.1 b.linearIndependent s u' h5 j hj)
    have := hl.finite
    exact Module.Finite.of_basis b
  exact ⟨{ F := L }, r, hr, h1, h2⟩
end

theorem ga0_of_gb1_gb2 : GaussValueGroup → GaussValuationApproximation → GaussFamilyFirstStatement := by
  intro H1 H2 K _ _ _ k _ _ _ O π h M I _ c ρ hρ
  have hfin : ∀ j, {S | IsGaussValuation₂ O M (c j) (ρ j) S}.Finite := fun j => by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (M.deg + 1)
    have hG : ∀ v : t, IsGaussValuation₂ O M (c j) (ρ j) v.1 := fun v => ht v.2
    choose f hf using fun w : t => H2 K k O π h M t Subtype.val Subtype.val_injective
      (fun v => ⟨(hG v).1, (H1 K k O π h M _ _ _ (hG v)).2⟩) (fun v => if w = v then 1 else 0)
      (fun v => by split_ifs; exacts [one_mem _, zero_mem _])
    have hl : LinearIndependent (RatFunc K) f := by
      rw [linearIndependent_iff']
      intro s u hu i hi
      by_contra h0
      obtain ⟨a, u', h3, v, hv, h4⟩ := exists_scaling_gaussReduction_ne_zero h (c j) (hρ j) s u ⟨i, hi, h0⟩
      obtain ⟨L, _, r, hr⟩ : ∃ (L : Type) (_ : Field L) (r : M.F → L), IsResidueMap₂ v.1 r := ⟨_, _, _, isResidueMap_residue_valuationSubring _⟩
      obtain ⟨φ, h1, h2⟩ := exists_ratFunc_hom_residueField h (hG v) (H1 K k O π h M _ _ _ (hG v)).1 hr
      have h5 := residue_linear_relation_of_gaussReduction h (hG v) hr φ h1 h2 s u u' _ f (fun w => (hf w v).1) h3 hu
      have h6 : ∀ w, r (f w) = if w = v then 1 else 0 := fun w => by
        rw [(hr.eq_iff (hf w v).1 (by split_ifs; exacts [one_mem _, zero_mem _])).2 (hf w v).2]
        split_ifs
        exacts [hr.one, hr.zero]
      simp [h6, hv] at h5
      exact h4 h5
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_coe, hc, CoordinatisedFunctionField.deg] at this
    omega
  have : ∀ j, Finite {S | IsGaussValuation₂ O M (c j) (ρ j) S} := fun j => (hfin j).to_subtype
  choose F r hr h1 h2 using fun v : Σ j, {S | IsGaussValuation₂ O M (c j) (ρ j) S} =>
    exists_residueFunctionField h v.2.2 (H1 K k O π h M _ _ _ v.2.2).1 (hρ v.1)
  refine ⟨{ V := Σ j, {S | IsGaussValuation₂ O M (c j) (ρ j) S}, v := Fintype.ofFinite _, i := fun v => v.1, R := fun v => v.2.1, F := F, r := r,
            rs := hr, ga := fun v => v.2.2, cs := h1, tx := h2, all := fun j S hS => ⟨⟨j, S, hS⟩, ⟨rfl, rfl⟩, ?_⟩ }⟩
  rintro ⟨j', S', hS'⟩ ⟨rfl, rfl⟩
  rfl
end ProPGrothendieck.NodalCurveReduction
