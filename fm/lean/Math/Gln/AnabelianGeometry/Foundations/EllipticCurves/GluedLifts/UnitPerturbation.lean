import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.SeriesGluing
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.UnitLift
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.ComparisonLevel
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
namespace EvaluationPerturbation
section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r}

theorem exists_disc_point_of_place_over (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)) (Pl : HPlace Ω F) (hOv : M.PlaceReducesTo₂ Pl (X.w j)) :
    ∃ z : Ω, ‖b.j z‖ < 1 ∧ Pl = X.Q j z := by
  have hnt : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 _).2 ⟨j, rfl⟩
  have hch : M.ch (X.w j) = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hnt]
  obtain ⟨-, hta, hU, -⟩ := X.pl.2.2.2.2 j
  obtain ⟨c, hcP, hcw⟩ := hOv (X.ta j) (by rw [hch]; exact hta)
  have h0 : Val (X.w j).2 (M.red _ (X.ta j)) 0 := by
    show (X.w j).2.1.valuation (M.red _ (X.ta j) - algebraMap κ _ 0) < 1
    simpa using hU.1
  have hr : b.r c = 0 := APEv.val_unique hcw h0
  have hz := norm_lt_one_of_residue_eq_zero₂ c hr
  exact ⟨c, hz, ((X.pt j c hz).1 Pl).2 ⟨hOv, hcP⟩⟩

theorem ev_ne_zero_of_norm_const_coeff_eq_one (x : S.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (h1 : ∀ n, ‖S.C.co x j n‖ ≤ 1)
    (h0 : ‖S.C.co x j 0‖ = 1) : S.C.ev x j z ≠ 0 := by
  have hU : IsUltrametricDist ℂ_[l] := inferInstance
  set s := S.C.co x j 0 with hs
  have hH := hasSum_co_mul_pow_ev S.C.toLr x j hz
  have hH2 : HasSum (fun n : ℕ => S.C.co x j n * z ^ n - if n = 0 then s else 0) (S.C.ev x j z - s) :=
    hH.sub (hasSum_ite_eq 0 s)
  have hb : ‖S.C.ev x j z - s‖ ≤ ‖z‖ := by
    rw [← hH2.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hs]
    · rw [if_neg hn.ne', sub_zero, norm_mul, norm_pow]
      calc ‖S.C.co x j n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ 1 :=
            mul_le_mul (h1 n) (pow_le_pow_of_le_one (norm_nonneg z) hz.le hn) (pow_nonneg (norm_nonneg z) n) zero_le_one
        _ = ‖z‖ := by ring
  intro he
  rw [he, zero_sub, norm_neg, h0] at hb
  linarith

theorem inv_mem_places_over_disc (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)) {a : F} (haV : a ∈ M.V (X.w j).1)
    (haP : ∀ Pl, M.PlaceReducesTo₂ Pl (X.w j) → a ∈ Pl.1) (hr : ¬ Val (X.w j).2 (M.red _ a) 0) :
    a ≠ 0 ∧ a⁻¹ ∈ M.V (X.w j).1 ∧ ∀ Pl, M.PlaceReducesTo₂ Pl (X.w j) → a⁻¹ ∈ Pl.1 := by
  have hxa := ((X.xp.2.2 a).2.2.2 j)
  have polarization_condition : ∀ n < (0 : ℤ), S.C.co (X.ex a) j n = 0 := hxa.2.1.1 haP
  have hco1 : ∀ n, ‖S.C.co (X.ex a) j n‖ ≤ 1 := hxa.1.1 haV
  have hs : ‖S.C.co (X.ex a) j 0‖ = 1 := by
    refine le_antisymm (hco1 0) (not_lt.1 fun hlt => hr ?_)
    have h := (hxa.2.2 haV 0).2 ⟨by simpa using hlt, fun n hn => by rw [polarization_condition n hn, norm_zero]; exact zero_lt_one⟩
    simpa using h
  have hr0 : M.red (X.w j).1 a ≠ 0 := fun h => hr (by
    show (X.w j).2.1.valuation (M.red _ a - algebraMap κ _ 0) < 1
    rw [h]; simp)
  obtain ⟨ha0, hinv⟩ := UnitPerturbationResidue.inv_V M _ haV hr0
  refine ⟨ha0, hinv, fun Pl hOv => ?_⟩
  obtain ⟨z, hz, rfl⟩ := exists_disc_point_of_place_over X j Pl hOv
  have haQ := haP _ hOv
  have hv1 : (X.Q j z).1.valuation a = 1 := by
    refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 haQ) (not_lt.1 fun hlt => ?_)
    have hV0 : Val (X.Q j z) a 0 := by
      show (X.Q j z).1.valuation (a - algebraMap Ω F 0) < 1
      simpa using hlt
    have he := ((X.pt j z hz).2.2.1 a 0 polarization_condition hV0)
    rw [map_zero] at he
    exact ev_ne_zero_of_norm_const_coeff_eq_one (X.ex a) j hz hco1 hs he.symm
  exact (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hv1, inv_one])

theorem norm_coeff_le_of_red_eq_zero (hAx : AxLemma₄) (X : ModelInDiscsAtInfinity M τ S.C) (i₀ : Fin M.n) {g : F} (hgV : g ∈ M.V i₀) (hred : M.red i₀ g = 0)
    (hσ : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ g = g) : ∀ j, (X.w j).1 = i₀ → ∀ n, ‖S.C.co (X.ex g) j n‖ ≤ ρ := by
  obtain ⟨γ, -, hγ1, hγ⟩ := exists_uniform_coeff_bound_lt_one X i₀ g hgV hred
  intro j hj n
  refine norm_le_rho_of_norm_lt_one P _ (mem_field_of_galois_fixed hAx k _ fun σ hσk => ?_) (lt_of_le_of_lt (hγ j hj n) hγ1)
  have h1 := (X.xp.2.2 g).2.2.1 σ hσk j n
  rw [hσ σ hσk] at h1
  exact h1.symm

theorem unit_add_of_norm_lt_one (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {u w d : K} {ρ' : ℝ} (hρ : ρ' < 1) (hw : w ∈ C.B)
    (huw : u * w = 1) (hnw : ‖w‖ ≤ 1) (hd : d ∈ C.B) (hnd : ‖d‖ ≤ ρ') : Un C.B (u + d) := by
  have h1 := C.um.2.2.1
  haveI hU : IsUltrametricDist K := C.um.1
  have hq : (u + d) * w = 1 + d * w := by rw [add_mul, huw]
  have hqd : ‖(1 + d * w) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    calc ‖d * w‖ ≤ ‖d‖ * ‖w‖ := norm_mul_le _ _
      _ ≤ ρ' * 1 := mul_le_mul hnd hnw (norm_nonneg _) (le_trans (norm_nonneg _) hnd)
      _ < 1 := by linarith
  obtain ⟨v, hv1, hqv, -, hvB⟩ := (hN1 K C).1 (1 + d * w) hqd
  have hnv : ‖v‖ ≤ 1 := by
    have e : v = 1 + (v - 1) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hv1.trans hqd.le))
  refine ⟨w * v, mul_mem hw (hvB (add_mem (one_mem _) (mul_mem hd hw))), ?_, ?_⟩
  · rw [← mul_assoc, hq, hqv]
  · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg w, norm_nonneg v])
end S
end EvaluationPerturbation
end PadicSections.G.LocalCurveModels
