import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.CellFunctionUniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.CharacterMean
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_iff uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one uni_conj invTranspose_invTranspose₉)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS mem_congruenceSubgroup_iff₂)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (kl_of)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem congruenceFactorization_aux (Bs : AdeleComponentProperties k) {t₁ : v.adicCompletion k} (h1 : ‖t₁‖ < 1) {U : Subgroup (GL (Fin n) (v.adicCompletion k))} (hU : IsUnipotentCongruenceSubgroup v t₁ U)
    {y : GL (Fin n) (v.adicCompletion k)} (hy : y ∈ U) : y ∈ PrincipalCongruenceSubgroup₉ v n t₁ := by
  have key : ∀ z ∈ U, ∀ a b, ‖(z.val - 1) a b‖ ≤ ‖t₁‖ := by
    intro z hz a b
    obtain ⟨u, s⟩ := (hU z).1 hz
    by_cases e : a = b
    · subst e
      rw [Matrix.sub_apply, u a a le_rfl]; simp
    · rw [Matrix.sub_apply, Matrix.one_apply_ne e, sub_zero]; exact s a b e
  exact kl_of Bs t₁ y ‖t₁‖ h1.le le_rfl (key y hy) (key _ (U.inv_mem hy))

theorem low_val {l : GL (Fin n) (v.adicCompletion k)} (h : Uni (transposeInverse₃ l)) (a b : Fin n) (hab : a ≤ b) : l.val a b = if a = b then 1 else 0 := by
  have := uni_inv h b a hab
  rw [show (if a = b then (1 : v.adicCompletion k) else 0) = if b = a then 1 else 0 from by simp only [eq_comm]]
  exact this

theorem fact (g1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {t₁ : v.adicCompletion k} (h1 : ‖t₁‖ < 1)
    {U : Subgroup (GL (Fin n) (v.adicCompletion k))} (hU : IsUnipotentCongruenceSubgroup v t₁ U) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t₁) :
    ∃ (y : GL (Fin n) (v.adicCompletion k)) (τ : Fin n → (v.adicCompletion k)ˣ), ∃ y' ∈ U, Uni y ∧ (∀ i, ‖(τ i).val - 1‖ ≤ ‖t₁‖) ∧ (∀ i, ‖(τ i).val‖ = 1) ∧
      wl n * κ = y * dg τ * wl n * y' := by
  have hi : κ⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t₁ := (KlS Bs C v t₁).inv_mem hκ
  obtain ⟨y, d, l, -, hy, hd, hl, hlu, hls, e⟩ := g1 k v n t₁ κ⁻¹ h1 hi.1 fun a b hab => by
    have := hi.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this
  have hlk : l ∈ PrincipalCongruenceSubgroup₉ v n t₁ := by
    refine ⟨hl, fun a b => ?_⟩
    rcases le_or_gt a b with hab | hab
    · rw [Matrix.sub_apply, low_val hlu a b hab, Matrix.one_apply, sub_self, norm_zero]; exact norm_nonneg _
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero]; exact hls a b hab
  have hP : y * dg d ∈ PrincipalCongruenceSubgroup₉ v n t₁ := by
    have : y * dg d = κ⁻¹ * l⁻¹ := by rw [e]; group
    rw [this]
    exact (KlS Bs C v t₁).mul_mem hi ((KlS Bs C v t₁).inv_mem hlk)
  have hv : ∀ a b, (y * dg d).val a b = y.val a b * (d b).val := by
    intro a b
    show (y.val * diagonal _ : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b = _
    rw [mul_diagonal]
  have hd1 : ∀ i, ‖(d i).val - 1‖ ≤ ‖t₁‖ := by
    intro i
    have := hP.2 i i
    rwa [Matrix.sub_apply, hv, hy i i le_rfl, if_pos rfl, one_mul, Matrix.one_apply_eq] at this
  have hyU : y ∈ U := by
    refine (hU y).2 ⟨hy, fun a b hab => ?_⟩
    have := hP.2 a b
    rwa [Matrix.sub_apply, hv, Matrix.one_apply_ne hab, sub_zero, norm_mul, hd, mul_one] at this
  have hw : Uni (wl n * l * wl n) := by
    have := uni_conj hm _ hlu
    rwa [invTranspose_invTranspose₉] at this
  have hwi : (wl n * l * wl n)⁻¹ = wl n * l⁻¹ * wl n := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc wl n * l * wl n * (wl n * l⁻¹ * wl n) = wl n * l * (wl n * wl n) * l⁻¹ * wl n := by group
      _ = 1 := by rw [longWeylElement_mul_self]; simp [longWeylElement_mul_self]
  refine ⟨(wl n * l * wl n)⁻¹, fun i => (d (Fin.rev i))⁻¹, y⁻¹, U.inv_mem hyU, uni_inv hw, fun i => ?_, fun i => ?_, ?_⟩
  · have e2 : ((d (Fin.rev i))⁻¹).val - 1 = -(((d (Fin.rev i))⁻¹).val * ((d (Fin.rev i)).val - 1)) := by
      rw [mul_sub, Units.inv_mul]; ring
    rw [e2, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hd, inv_one, one_mul]
    exact hd1 _
  · rw [Units.val_inv_eq_inv_val, norm_inv, hd, inv_one]
  · have e3 : κ = l⁻¹ * (dg d)⁻¹ * y⁻¹ := by
      rw [← inv_inv κ, e]; group
    have e4 : (dg fun i => (d (Fin.rev i))⁻¹) = wl n * (dg d)⁻¹ * wl n := by rw [diagonal_inv_eq_longestWeyl, longestWeyl_mul_diagonal_mul_longestWeyl]; rfl
    rw [hwi, e4, e3]
    calc wl n * (l⁻¹ * (dg d)⁻¹ * y⁻¹) = wl n * l⁻¹ * 1 * (dg d)⁻¹ * 1 * y⁻¹ := by group
      _ = wl n * l⁻¹ * (wl n * wl n) * (dg d)⁻¹ * (wl n * wl n) * y⁻¹ := by rw [longWeylElement_mul_self]
      _ = _ := by group

end GeneralLinearForms.Proofs₂.BigCellVector
