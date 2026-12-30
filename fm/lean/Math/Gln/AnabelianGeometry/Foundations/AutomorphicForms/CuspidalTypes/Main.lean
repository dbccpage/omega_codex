import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem cuspidalTypes_of_premises : ShiftedKernelIntegralCoefficient → MultiplicityOneAndUniqueness → SelfTwistCoprimeDegree → EigenformTypeRealization → SatakeTypeRealization := by
  intro sa sb sd se ka K Om _ _ _ _ gen K0 om ψ k fr pi T hπ hK sq A hsq hS
  obtain ⟨M, m₀, v, hM, hv, h2, hc, H⟩ := se ka K Om gen K0 om ψ k fr pi T hπ hK sq A hsq hS
  have hka := fr.1
  have := fr.2.2.1
  have := fr.2.2.2.1
  have hq := ((FunctionFieldLFunctionRoots.base_holds ka K fr.2.1).2.2.2.2.2.2.1 v).2
  have h4 : 2 ^ 2 ≤ Nat.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) := by
    rw [hq]
    exact (Nat.pow_le_pow_left Finite.one_lt_card 2).trans (Nat.pow_le_pow_right Nat.card_pos h2)
  have : Finite (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)
  rw [Nat.card_eq_fintype_card] at h4
  have : NeZero (Fintype.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om (Fintype.card (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) - 1)
  obtain ⟨ω, hω⟩ := MulChar.exists_mulChar_orderOf (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) dvd_rfl hζ
  refine ⟨M, m₀, v, ω, hM, hv, fun e => by rw [e, orderOf_one] at hω; omega, fun m hm D Φ₀ ok hT hMM ty bw => ?_⟩
  obtain ⟨c, c0, ci, hc'⟩ := sa ka K Om gen K0 om ψ k fr pi T hπ hK sq m D v ω hsq ok hT ty Φ₀ bw
  have b := sb ka K Om gen K0 om ψ k fr pi T hπ hK sq m D v ω hsq ok hT ty
  have d := sd ka K Om gen K0 om ψ k fr pi T hπ hK sq m D v ω hsq ok hT ty
  obtain ⟨a, ha⟩ := H m hm D ω ok hT hMM ty
  beta_reduce at hc'
  simp only [hc']
  refine ⟨mul_ne_zero c0 ?_, fun A' => ⟨ci.mul ?_, fun h0 e he => ?_⟩⟩
  · rw [finsum_eq_single _ a fun a' h' => ?_, (b A a ha).1, Nat.cast_one, mul_one]
    · exact (a.isUnit.map ω⁻¹).ne_zero
    · have : Ys om ψ pi m D sq A v a' = ⊥ := by_contra fun h => h' ((b A a ha).2 a' h)
      exact mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (by rw [this]; exact finrank_bot _ _ : Module.finrank Om (Ys om ψ pi m D sq _ v a') = 0))
  · rw [finsum_eq_sum_of_fintype]
    refine IsIntegral.sum _ fun a _ => IsIntegral.mul ?_ (isIntegral_natCast _)
    obtain ⟨n, hn, e⟩ := ((ω⁻¹.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (isOfFinOrder_of_finite a)).exists_pow_eq_one
    exact IsIntegral.of_pow hn ((show ω⁻¹ a.1 ^ n = 1 from e) ▸ isIntegral_one)
  · by_contra h1
    refine right_ne_zero_of_mul h0 (finsum_eq_zero_of_forall_eq_zero fun a' => ?_)
    have : Ys om ψ pi m D sq A' v a' = ⊥ := by_contra fun h => h1 (d A' a' e hc h (hT ▸ he))
    exact mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (by rw [this]; exact finrank_bot _ _ : Module.finrank Om (Ys om ψ pi m D sq _ v a') = 0))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
