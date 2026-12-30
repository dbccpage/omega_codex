import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.SatakeCardinality
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

theorem exists_isRankinSelbergRootsPoles_of_rank_ne (eu : EulerProductLogDerivative₂) (pl : DoubleCosetMass.EventuallyPeriodicSeriesProperty) (r0 : R0) (r2 : R2) {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka}
    {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {k k' : ℕ} (hkk : k ≠ k') {sq : Om} {S : Finset (P ka K)} {A A' : Sat ka K Om}
    (hsq : sq ^ 2 = Nat.card ka) (hS : S.Nonempty) (hA : Cusp k sq (sS S) A) (hA' : Cusp k' sq (sS S) A') :
    ∃ B B', IsRankinSelbergRootsPoles sq (sS S) A A' B B' := by
  have := fr.1
  have := fr.2.2.1
  have := fr.2.2.2.1
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hA'i : Cusp k' sq (sS S) A'.inv := (r0 ka K Om gen K0 om ψ k' fr sq S A' hsq hS hA').1
  obtain ⟨d₀, hd⟩ : ∃ d₀, ∀ d, d₀ ≤ d → PartialLSeriesCoeff S (A.mul A'.inv) d = 0 := by
    rcases lt_or_gt_of_ne hkk with h | h
    · obtain ⟨d₀, e⟩ := r2 ka K Om gen K0 om ψ k' fr sq S k A'.inv A hsq h hA'i hA
      exact ⟨d₀, fun d hd => by rw [sat_mul_comm]; exact e d hd⟩
    · exact r2 ka K Om gen K0 om ψ k fr sq S k' A A'.inv hsq h hA hA'i
  obtain ⟨L0, eL⟩ := eu ka K Om gen K0 om ψ k fr S (A.mul A'.inv)
  have cL : PowerSeries.constantCoeff (PowerSeries.mk (PartialLSeriesCoeff S (A.mul A'.inv))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, L0]
  obtain ⟨B, B', h0, hnd, hdis, hc, hX⟩ := pl Om (PowerSeries.mk (PartialLSeriesCoeff S (A.mul A'.inv))) (fun _ => 0) (Nat.card ka) 1 d₀ q0 le_rfl cL
    (fun _ => rfl) (fun d hd' => by rw [PowerSeries.coeff_mk, hd d hd', mul_zero])
  refine ⟨B, B', isRankinSelbergRootsPoles_of_logDerivative h0 _ cL eL hX, hnd, hdis, fun c => ?_⟩
  rw [hsq, hc c]
  constructor
  · rintro ⟨-, h⟩
    simp at h
  · intro h
    obtain ⟨V, hV⟩ := exists_place_not_mem fr.1 fr.2.1 S
    have := congrArg Multiset.card (h V (val_mem_sS_iff_mem.not.2 hV))
    rw [card_satake_of_cuspidal hA hV] at this
    simp only [Sat.tw, Multiset.card_map, card_satake_of_cuspidal hA' hV] at this
    exact absurd this hkk
end PadicSections.G.FunctionFieldLanglands.B2
