import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.Summability
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_disc_series_map_of (hK : ResidueSeriesEmbedding) (hBc : SeriesMapBaseChange) : ExistsDiscSeriesMap := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q hv j
  obtain ⟨O, σ, hO, hinj, hser⟩ := hK l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j
  have hXt := hX (X.w j).1
  obtain ⟨s, s1, s2, s3, s4⟩ := hBc κ (M.Fb (X.w j).1) B (L (X.w j).1) hXt.2.2.2.2.2.2.2.2 hXt.2.2.2.2.2.2.2.1.2 O σ hinj
  have hOw : DiscRegularSpan X B L j = Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))) := by
    rw [hO, Set.image_image]; rfl
  have hmemO : ∀ x ∈ DiscRegularFunctions X j, M.red (X.w j).1 x ∈ O := fun x hx => by
    rw [← SetLike.mem_coe, hO]; exact ⟨x, hx, rfl⟩
  have hs0 : s 0 = 0 := by
    have h := (s2 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)).1
    rw [add_zero] at h
    exact (left_eq_add.1 h)
  have hk1 : ∀ c : κ, ‖algebraMap κ B c‖ ≤ 1 := by
    intro c
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have e1 := (Y.tt.1.iv.1 (algebraMap κ B (b.r c'))).1
    have e2 := (Y.tt.1.ul.2.2.2.2 c').1
    have e3 : ‖b.j c'‖ ≤ 1 := (b.ok.2.2.1 c').1 c'.2
    rw [← e1]
    calc ‖Y.sh (algebraMap κ B (b.r c'))‖ = ‖(Y.sh (algebraMap κ B (b.r c')) - b.j c') + b.j c'‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Y.sh (algebraMap κ B (b.r c')) - b.j c'‖ ‖b.j c'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le e2.le e3
  have hcB : CompleteSpace B := Y.tt.1.ul.1.2.1
  have hbd' : ∀ h ∈ Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))),
      ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨1, fun n => ?_⟩
      rw [show y = ((⟨y, hy⟩ : O) : M.Fb (X.w j).1) from rfl, s1, PowerSeries.coeff_map]
      exact hk1 _
    | zero => exact ⟨0, fun n => by simp [hs0]⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨C1, hC1⟩ := ihx; obtain ⟨C2, hC2⟩ := ihy
      refine ⟨C1 + C2, fun n => ?_⟩
      rw [(s2 x hx y hy).1, map_add]
      exact norm_add_le_of_le (hC1 n) (hC2 n)
    | smul c x hx ihx =>
      obtain ⟨C1, hC1⟩ := ihx
      refine ⟨‖c‖ * C1, fun n => ?_⟩
      rw [s3 c x hx, PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC1 n) (norm_nonneg _)
  have hbd : ∀ h ∈ DiscRegularSpan X B L j, ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C := fun h hh => hbd' h (hOw ▸ hh)
  have hval : ∀ h ∈ Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))),
      ∀ z : B, ‖z‖ < 1 → Val (Q j z) h (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n) := by
    intro h hh z hz
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' : y ∈ M.red (X.w j).1 '' DiscRegularFunctions X j := by rw [← hO]; exact hy
      obtain ⟨x, hx, rfl⟩ := hy'
      rw [show M.red (X.w j).1 x = ((⟨M.red (X.w j).1 x, hy⟩ : O) : M.Fb (X.w j).1) from rfl, s1, hser x hx _ rfl]
      simp only [DiscPowerSeries, PowerSeries.coeff_mk]
      exact hv j z hz x hx.1 hx.2
    | zero => simpa [hs0] using placeVal_zero (Q j z)
    | add x y hx hy ihx ihy =>
      obtain ⟨C1, hC1⟩ := hbd' x hx; obtain ⟨C2, hC2⟩ := hbd' y hy
      rw [(s2 x hx y hy).1]
      simp only [map_add, add_mul]
      rw [(summable_mul_pow_of_bounded hC1 hz).tsum_add (summable_mul_pow_of_bounded hC2 hz)]
      exact placeVal_add ihx ihy
    | smul c x hx ihx =>
      rw [s3 c x hx]
      simp only [PowerSeries.coeff_smul, smul_eq_mul, mul_assoc]
      rw [tsum_mul_left]
      exact placeVal_smul c ihx
  refine ⟨s, fun x hx => (s1 ⟨_, hmemO x hx⟩).trans (hser x hx _ rfl), ?_, ?_, fun c h hh => s3 c h (hOw ▸ hh), ?_, hbd,
    fun h hh => hval h (hOw ▸ hh), fun h hh => s4 h (hOw ▸ hh)⟩
  · rw [hOw]; exact Submodule.subset_span ⟨1, O.one_mem, map_one _⟩
  · intro h hh h' hh'
    rw [hOw] at hh hh' ⊢
    refine ⟨?_, s2 h hh h' hh'⟩
    have hle : Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))) *
        Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))) ≤
        Submodule.span B (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) '' (O : Set (M.Fb (X.w j).1))) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
      exact ⟨y * y', O.mul_mem hy hy', map_mul _ _ _⟩
    exact hle (Submodule.mul_mem_mul hh hh')
  · simpa using s1 1
end PadicSections.G.LocalCurveModels
