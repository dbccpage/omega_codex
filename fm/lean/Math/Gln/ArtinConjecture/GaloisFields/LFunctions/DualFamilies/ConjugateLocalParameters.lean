import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.DualConductor
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.dualConj
open SymmetricPowerDeduction.Loc

def Sym {l : SymmetricPowerDeduction.Loc} (φ : l.Par) : Prop := φ.map (fun a => (a.1, -a.2)) = φ

def DualFactorConjugate (l : SymmetricPowerDeduction.Loc) : Prop := ∀ a z, l.Linv (l.dual a) (starRingEnd ℂ z) = starRingEnd ℂ (l.Linv a z)

theorem sym_dual {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (h : Sym φ) : Sym (dualP φ) := by
  unfold Sym dualP at *
  conv_rhs => rw [← h]
  simp only [Multiset.map_map, Function.comp_def]

theorem sym_tenP {l : SymmetricPowerDeduction.Loc} {φ ψ : l.Par} (hφ : Sym φ) (hψ : Sym ψ) : Sym (tenP φ ψ) := by
  have e : ∀ χ θ : l.Par, (tenP χ θ).map (fun a => (a.1, -a.2)) =
      tenP (χ.map (fun a => (a.1, -a.2))) (θ.map (fun a => (a.1, -a.2))) := by
    intro χ θ
    simp only [tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, neg_add]
  unfold Sym at *
  rw [e, hφ, hψ]

theorem parameterLFactorInv_dual₄ {l : SymmetricPowerDeduction.Loc} (hl : DualFactorConjugate l) {φ : l.Par} (h : Sym φ) (s : ℂ) :
    ParameterLFactorInv (dualP φ) (starRingEnd ℂ s) = starRingEnd ℂ (ParameterLFactorInv φ s) := by
  conv_lhs => rw [← h]
  simp only [ParameterLFactorInv, dualP, Multiset.map_map, Function.comp_def, map_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [neg_neg, ← hl a.1 (s + (a.2 : ℂ)), map_add, Complex.conj_ofReal]

theorem conj_cpow_real (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    starRingEnd ℂ ((r : ℂ) ^ z) = (r : ℂ) ^ (starRingEnd ℂ z) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

theorem conj_cpow_nat (q : ℕ) (z : ℂ) : starRingEnd ℂ ((q : ℂ) ^ z) = (q : ℂ) ^ (starRingEnd ℂ z) := by
  have := conj_cpow_real (q : ℝ) (Nat.cast_nonneg q) z
  simpa using this

theorem gammaR_conj (s : ℂ) : Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj, map_div₀, map_ofNat,
    conj_cpow_real _ Real.pi_pos.le, map_div₀, map_neg, map_ofNat]

theorem gammaC_conj (s : ℂ) : Complex.Gammaℂ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℂ s) := by
  have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, map_mul, map_mul, ← Complex.Gamma_conj, map_ofNat, e,
    conj_cpow_real _ (by positivity), map_neg]

theorem dualFactorConjugate_locR : DualFactorConjugate WeilDeligneTheory.locR := by
  intro a z
  rcases a with ⟨e, t⟩ | ⟨k, t⟩
  · show (Complex.Gammaℝ (starRingEnd ℂ z + ((-t : ℝ) : ℂ) * Complex.I + (e.toNat : ℂ)))⁻¹ =
      starRingEnd ℂ (Complex.Gammaℝ (z + (t : ℂ) * Complex.I + (e.toNat : ℂ)))⁻¹
    rw [map_inv₀, ← gammaR_conj]
    congr 2
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · show (Complex.Gammaℂ (starRingEnd ℂ z + ((-t : ℝ) : ℂ) * Complex.I + ((k : ℕ) : ℂ) / 2))⁻¹ =
      starRingEnd ℂ (Complex.Gammaℂ (z + (t : ℂ) * Complex.I + ((k : ℕ) : ℂ) / 2))⁻¹
    rw [map_inv₀, ← gammaC_conj]
    congr 2
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]

end ArtinGaloisProofs.dualConj
