import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ArtinHasse
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Approximation
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.RamifiedWittVectors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkTeichmullerTrace
open DworkRamifiedWittVectors
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_le_one_of_isIntegral₃ {x : PadicAlgCl p} (h : IsIntegral ℤ_[p] x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hP, h⟩ := h
  refine mem_valuationSubring_of_monic_root₅ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring _ (hP.map (algebraMap _ _)) (fun i => ?_) (by rwa [eval_map])
  show ‖_‖ ≤ 1
  rw [coeff_map, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap']
  exact PadicInt.norm_le_one _
theorem em0 (Q : Type) [Field Q] [Finite Q] [CharP Q p] : ∃ i : WittVector p Q →+* PadicAlgCl p, ∀ w, ‖i w‖ ≤ 1 := by
  let _ := (WittVectorStructureMap p Q).toAlgebra
  let _ : MulSemiringAction (Q ≃+* Q) (WittVector p Q) :=
    { smul g w := WittVector.map (g : Q →+* Q) w
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero g := map_zero (WittVector.map (g : Q →+* Q))
      smul_add g := map_add (WittVector.map (g : Q →+* Q))
      smul_one g := map_one (WittVector.map (g : Q →+* Q))
      smul_mul g := map_mul (WittVector.map (g : Q →+* Q)) }
  have : Algebra.IsInvariant ℤ_[p] (WittVector p Q) (Q ≃+* Q) := ⟨fun w h => exists_wittVectorStructureMap_eq_of_frobenius_fixed w (h (frobeniusEquiv Q p))⟩
  have : Finite (Q ≃+* Q) := DFunLike.finite _
  have := Algebra.IsInvariant.isIntegral ℤ_[p] (WittVector p Q) (Q ≃+* Q)
  have : FaithfulSMul ℤ_[p] (WittVector p Q) := (faithfulSMul_iff_algebraMap_injective ..).2
    ((WittVector.map_injective _ (ZMod.castHom dvd_rfl Q).injective).comp (WittVector.equiv p).symm.injective)
  have : FaithfulSMul ℤ_[p] (PadicAlgCl p) := (faithfulSMul_iff_algebraMap_injective ..).2
    ((algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective)
  let i : WittVector p Q →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨i, fun w => norm_le_one_of_isIntegral₃ ((Algebra.IsIntegral.isIntegral w).map i)⟩
theorem em1 (Q : Type) [CommRing Q] [IsDomain Q] [Finite Q] [CharP Q p] {E : ℤ[X]} (hE : E.Monic) {μ : PadicAlgCl p} (h0 : aeval μ E = 0) :
    ∃ em : RamifiedWittVector₂ p E Q →+* PadicAlgCl p, (∀ x, ‖em x‖ ≤ 1) ∧ em (la p E Q) = μ := by
  obtain ⟨i, h⟩ : ∃ i : WittVector p Q →+* PadicAlgCl p, ∀ w, ‖i w‖ ≤ 1 := @em0 p _ Q (Finite.isField_of_domain Q).toField _ ‹_›
  have h1 := norm_le_one_of_isIntegral₃ (IsIntegral.tower_top (R := ℤ) ⟨E, hE, h0⟩)
  refine ⟨lf _ i μ h0, fun x => ?_, ramifiedWittLift_root ..⟩
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    refine (congrArg norm (AdjoinRoot.lift_mk _ g)).trans_le ?_
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    | monomial n a =>
      rw [eval₂_monomial, norm_mul, norm_pow]
      exact mul_le_one₀ (h _) (by positivity) (pow_le_one₀ (norm_nonneg _) h1)
theorem cyc (Q : Type) [CommRing Q] [IsDomain Q] [Finite Q] [CharP Q p] (J : ℕ) {N : ℕ} (hN : 1 ≤ N) {ζ : PadicAlgCl p} (h : IsPrimitiveRoot ζ (p ^ (J + 1))) :
    ∃ (E : ℤ[X]) (em : RamifiedWittVector₂ p E Q →+* PadicAlgCl p), Eis p E ∧ (∀ x, ‖em x‖ ≤ 1) ∧ em (la p E Q) ^ N + 1 = ζ ∧ (la p E (ZMod p) ^ N + 1) ^ p ^ (J + 1) = 1 := by
  have p0 := pow_pos hp.out.pos (J + 1)
  have hE : Eis p (expand ℤ N ((cyclotomic (p ^ (J + 1)) ℤ).comp (X + 1))) := eis_expand _ ⟨(cyclotomic.monic _ _).comp_X_add_C 1, by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic]; exact Nat.totient_pos.2 p0, cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p J⟩ hN
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - 1) hN
  obtain ⟨em, a, b⟩ := em1 Q hE.1 (μ := μ) (by
    rw [expand_aeval, aeval_comp, hμ, map_add, aeval_X, map_one, sub_add_cancel, aeval_def, ← eval_map, map_cyclotomic]
    exact h.isRoot_cyclotomic p0)
  refine ⟨_, em, hE, a, by rw [b, hμ, sub_add_cancel], ?_⟩
  have := aeval_ramifiedRoot_eq_zero (p := p) (R := ZMod p) (expand ℤ N ((cyclotomic (p ^ (J + 1)) ℤ).comp (X + 1)))
  generalize la p _ (ZMod p) = l at this ⊢
  rw [expand_aeval, aeval_comp, map_add, aeval_X, map_one] at this
  simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero (cyclotomic.dvd_X_pow_sub_one _ ℤ) this
theorem exists_nat_teichmuller_trace_congr (Ω : Type) [Field Ω] [CharP Ω p] (r J : ℕ) : ∃ t : Ω → ℕ, ∀ x, x ^ p ^ r = x →
    (p : WittVector p Ω) ^ J ∣ ∑ i ∈ Finset.range r, WittVector.teichmuller p (x ^ p ^ i) - t x := by
  have : ∀ x : Ω, ∃ t : ℕ, x ^ p ^ r = x → (p : WittVector p Ω) ^ J ∣ ∑ i ∈ Finset.range r, WittVector.teichmuller p (x ^ p ^ i) - t := fun x => by
    by_cases h : x ^ p ^ r = x
    · obtain ⟨a, ha⟩ := exists_wittVectorStructureMap_eq_of_frobenius_fixed _ (map_frobenius_sum_teichmuller_orbit h)
      exact ⟨_, fun _ => ha ▸ pow_dvd_map_sub_padicInt_appr _ a J⟩
    · simp [h]
  choose t ht using this
  exact ⟨t, ht⟩
end PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkTeichmullerTrace
