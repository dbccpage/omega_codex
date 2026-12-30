import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.ContractingMultiplicativity
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.HermitianNorms
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics UnitaryBaseChange.LocalDoubleCosetMatching
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}
def μ0 (N : ℕ) : Fin N → ℤ := fun i => -(i : ℤ)
theorem μ0_inj : Function.Injective (μ0 N) := fun a b e => by simp only [μ0, neg_inj] at e; omega
variable (v) in
theorem iwahori_eq_standardIwahori : AutomorphicRepresentationsGL.Iw v N = OrderedIwahoriSubgroup v (fun i : Fin N => (i : ℤ)) := by
  ext g
  rw [SimpleTraceFormula.Iw.mem_I, mem_orderedIwahoriSubgroup_iff]
  unfold SimpleTraceFormula.Iw.IsIwahoriElement₂
  refine and_congr_right' (forall₂_congr fun a b => ?_)
  rw [SymplecticTransfer.norm_lt_one_iff]
  refine imp_congr_left ?_
  simp only [Nat.cast_lt, Fin.val_fin_lt]
theorem fac_Iw' : Fac (AutomorphicRepresentationsGL.Iw v N) (unipotentRadicalGL (μ0 N) (Fv F v)) (weightLeviGL v (μ0 N)) (unipotentRadicalGL (-μ0 N) (Fv F v)) := fun j hj => by
  rw [iwahori_eq_standardIwahori] at hj ⊢
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := orderedIwahoriSubgroup_factorisation v (μ := μ0 N) (fun a b h => by simp only [μ0]; omega) hj
  exact ⟨a, inf_comm (unipotentRadicalGL (μ0 N) (Fv F v)) _ ▸ ha, b, inf_comm (weightLeviGL v (μ0 N)) _ ▸ hb, c,
    inf_comm (unipotentRadicalGL (-μ0 N) (Fv F v)) _ ▸ hc, e⟩
theorem principalCongruenceSubgroup_iwahoriFactorisation {m : ℕ} (hm : 0 < m) :
    Fac (PrincipalCongruenceSubgroupGL v (Fin N) m) (unipotentRadicalGL (μ0 N) (Fv F v)) (weightLeviGL v (μ0 N)) (unipotentRadicalGL (-μ0 N) (Fv F v)) := fun j hj => by
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := fac_K hm (μ0 N) hj
  exact ⟨a, inf_comm (unipotentRadicalGL (μ0 N) (Fv F v)) _ ▸ ha, b, inf_comm (weightLeviGL v (μ0 N)) _ ▸ hb, c,
    inf_comm (unipotentRadicalGL (-μ0 N) (Fv F v)) _ ▸ hc, e⟩
theorem diagonalGL_inv₂ (τ : Fin N → (Fv F v)ˣ) : (dgI τ)⁻¹ = dgI τ⁻¹ := rfl
theorem norm_units_inv_local (x : (Fv F v)ˣ) : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by
  rw [Units.val_inv_eq_inv_val, norm_inv]
def CjP (J : Subgroup (GL (Fin N) (Fv F v))) : Prop := ∀ (ν : Fin N → ℤ) (τ : Fin N → (Fv F v)ˣ),
  (∀ a b, ν b < ν a → ‖(τ a).val‖ ≤ ‖(τ b).val‖) → ∀ x ∈ J ⊓ unipotentRadicalGL ν (Fv F v), dgI τ * x * (dgI τ)⁻¹ ∈ J ⊓ unipotentRadicalGL ν (Fv F v)
theorem diagonalConjStable_iwahori : CjP (AutomorphicRepresentationsGL.Iw v N) := fun _ τ hτ _ hx => by rw [iwahori_eq_standardIwahori] at hx ⊢; exact dgI_conj_mem_orderedIwahori_inf_radGL τ hτ hx
theorem diagonalConjStable_principalCongruence {m : ℕ} (hm : 0 < m) : CjP (PrincipalCongruenceSubgroupGL v (Fin N) m) := fun ν τ hτ x hx => conj_K hm τ hτ hx
theorem contracting_diagonalGL_of_norm_mono {J : Subgroup (GL (Fin N) (Fv F v))} (hJ : CjP J) {τ : Fin N → (Fv F v)ˣ}
    (hτ : ∀ a b, a ≤ b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) :
    Pos J (unipotentRadicalGL (μ0 N) (Fv F v)) (weightLeviGL v (μ0 N)) (unipotentRadicalGL (-μ0 N) (Fv F v)) (dgI τ) where
  n a ha := inf_comm J _ ▸ hJ (μ0 N) τ (fun a b h => hτ a b (by simp only [μ0] at h; omega)) a (inf_comm J _ ▸ ha)
  nf a ha := by
    rw [show (dgI τ)⁻¹ * a * dgI τ = dgI τ⁻¹ * a * (dgI τ⁻¹)⁻¹ by rw [diagonalGL_inv₂ τ, diagonalGL_inv₂ τ⁻¹, inv_inv]]
    exact conj_rad τ⁻¹ ha
  m1 b hb := by
    rw [dgI_comm_of_mem_levGL τ (fun a b e => by rw [μ0_inj e]) (Subgroup.mem_inf.1 hb).1]; simpa using hb
  m2 b hb := by
    rw [show (dgI τ)⁻¹ * b * dgI τ = dgI τ⁻¹ * b * (dgI τ⁻¹)⁻¹ by rw [diagonalGL_inv₂ τ, diagonalGL_inv₂ τ⁻¹, inv_inv],
      dgI_comm_of_mem_levGL τ⁻¹ (fun a b e => by rw [μ0_inj e]) (Subgroup.mem_inf.1 hb).1]; simpa using hb
  c x hx := by
    have := hJ (-μ0 N) τ⁻¹ (fun a b h => by
      simp only [Pi.inv_apply, norm_units_inv_local]
      have h' : b < a := by simp only [Pi.neg_apply, μ0, neg_neg] at h; omega
      have p : 0 < ‖(τ b).val‖ := norm_pos_iff.2 (τ b).ne_zero
      exact inv_anti₀ p (hτ b a h'.le)) x (inf_comm J _ ▸ hx)
    rw [show (dgI τ)⁻¹ * x * dgI τ = dgI τ⁻¹ * x * (dgI τ⁻¹)⁻¹ by rw [diagonalGL_inv₂ τ, diagonalGL_inv₂ τ⁻¹, inv_inv]]
    exact inf_comm J _ ▸ this
end UnitaryBaseChange.ContractingHeckeOperators
