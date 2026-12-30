import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Part03
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.OneDisc
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.FractionsOfSpan
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Main02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem uniformiserOrder_disc {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)
    {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [Algebra κ B]
    (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (rd : ℂ_[l] → B) (h1 : ∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) (Q : ∀ j, B → HPlace B (L (X.w j).1)) (j : Fin (r + 1))
    (s : L (X.w j).1 → PowerSeries B) (hA : IsDiscSeriesMap X B L rd Q j s) {z : B} (hz : ‖z‖ < 1)
    (hcl : ∀ h ∈ DiscRegularSpan X B L j, ∃ S' ∈ DiscRegularSpan X B L j, ∃ a' ∈ DiscRegularSpan X B L j,
      (∑' n : ℕ, PowerSeries.coeff n (s S') * z ^ n) ≠ 0 ∧
      S' * (h - algebraMap B (L (X.w j).1) (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n)) =
        (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) * a') :
    (Q j z).1.valuation (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) < 1 ∧
    (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) ≠ 0 ∧
    ∀ h ∈ DiscRegularSpan X B L j, h ≠ 0 → ∃ k : ℕ, (Q j z).1.valuation h =
      (Q j z).1.valuation (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) ^ k ∧
      ∀ m, BoundedSeriesCancellation.DivisibleByLinearPower z m (s h) → m ≤ k := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA
  set π := algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z with hπdef
  have hVi : ∀ y, (∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1) → y ∈ M.V (X.w j).1 := fun y hy => ((X.xp.2.2 y).2.2.2 j).1.2 hy
  have hta : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have htaS : X.ta j ∈ DiscRegularFunctions X j := by
    refine ⟨hVi _ fun m => by rw [hta, Pi.single_apply]; split_ifs <;> simp, fun n hn => ?_⟩
    rw [hta, Pi.single_apply, if_neg (by omega)]; simp
  have hs0 : s 0 = 0 := by
    have h := (a3 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)).2.1
    rw [add_zero] at h
    exact left_eq_add.1 h
  have hsta : s (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) = PowerSeries.X := by
    rw [a1 _ htaS]
    ext n
    simp only [DiscPowerSeries, PowerSeries.coeff_mk, hta, PowerSeries.coeff_X, Pi.single_apply]
    by_cases hn : n = 1
    · subst hn; simp [UnitCoefficientShift.reduction_one₅ b h1]
    · rw [if_neg (by exact_mod_cast hn), if_neg hn, UnitCoefficientShift.reduction_zero₆ b h1]
  have hgen : algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ∈ DiscRegularSpan X B L j :=
    Submodule.subset_span ⟨_, htaS, rfl⟩
  have hzmem : ((-z) • (1 : L (X.w j).1)) ∈ DiscRegularSpan X B L j := Submodule.smul_mem _ _ a2
  have hπe : π = algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) + (-z) • (1 : L (X.w j).1) := by
    rw [hπdef, neg_smul, Algebra.smul_def, mul_one, sub_eq_add_neg]
  have hπ : π ∈ DiscRegularSpan X B L j := by rw [hπe]; exact Submodule.add_mem _ hgen hzmem
  have hsπ : s π = BoundedSeriesCancellation.lin z := by
    rw [hπe, (a3 _ hgen _ hzmem).2.1, hsta, a4 _ _ a2, a5, BoundedSeriesCancellation.lin, sub_eq_add_neg, neg_smul, Algebra.algebraMap_eq_smul_one]
  have hπne : π ≠ 0 := by
    intro h0; have := hsπ; rw [h0, hs0] at this; exact BoundedSeriesCancellation.lin_ne_zero z this.symm
  have hvπ : (Q j z).1.valuation π < 1 := by
    have hv := a7 _ hgen z hz
    rw [hsta] at hv
    have e : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries B) * z ^ n) = z := by
      rw [tsum_eq_single 1 (fun n hn => by simp [PowerSeries.coeff_X, hn])]
      simp
    rw [e] at hv
    exact hv
  refine ⟨hvπ, hπne, valuation_eq_pow_of_vanishing_order (DiscRegularSpan X B L j) s (Q j z) π hz (fun h hh h' hh' => ⟨(a3 h hh h' hh').1, (a3 h hh h' hh').2.2⟩)
    hs0 a6 (fun h hh => a7 h hh z hz) a8 hπ hsπ (fun h hh he => ?_)⟩
  obtain ⟨S', hS', a', ha', hne, hrel⟩ := hcl h hh
  refine ⟨S', hS', a', ha', hne, ?_⟩
  have he' : (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n) = 0 := he
  rw [he', map_zero, sub_zero] at hrel
  exact hrel

theorem disc_uniformiser_of (hC : DiscParameterDivision) : DiscUniformiser := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q hv j z hz
  haveI : CompleteSpace B := Y.tt.1.ul.1.2.1
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  obtain ⟨s, hA⟩ := exists_disc_series_map_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hv j
  have hcl := hC l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q j s hA z hz
  obtain ⟨hvπ, hπne, hcore⟩ := uniformiserOrder_disc X L rd h1 Q j s hA hz hcl
  refine ⟨hvπ, fun x hx => ?_⟩
  set π := algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z
  set v := (Q j z).1.valuation
  obtain ⟨h, hh, h', hh', hne', rfl⟩ := exists_eq_div_mem_regular_span X j B L (hX (X.w j).1) hA.2.1 (fun h hh h' hh' => (hA.2.2.1 h hh h' hh').1) x
  by_cases h0 : h = 0
  · rw [h0, zero_div, map_zero]; exact zero_le
  obtain ⟨k1, hk1, -⟩ := hcore h hh h0
  obtain ⟨k2, hk2, -⟩ := hcore h' hh' hne'
  have hx0 : v π ≠ 0 := (Valuation.ne_zero_iff _).2 hπne
  have hle1 : v π ≤ 1 := hvπ.le
  have hmul : v (h / h') * v π ^ k2 = v π ^ k1 := by rw [← hk2, ← map_mul, div_mul_cancel₀ _ hne', hk1]
  have hk : k2 < k1 := by
    by_contra hk
    have h2 : v π ^ k2 ≤ v π ^ k1 := pow_le_pow_right_of_le_one' hle1 (by omega)
    have h3 : v π ^ k2 ≤ v (h / h') * v π ^ k2 := by rw [hmul]; exact h2
    have h4 : (1 : _) ≤ v (h / h') := by
      have hp : 0 < v π ^ k2 := zero_lt_iff.2 (pow_ne_zero _ hx0)
      exact le_of_mul_le_mul_right (by rwa [one_mul]) hp
    exact absurd hx (not_lt.2 h4)
  have e : v (h / h') = v π ^ (k1 - k2) := by
    have hp : v π ^ k2 ≠ 0 := pow_ne_zero _ hx0
    apply mul_right_cancel₀ hp
    rw [hmul, ← pow_add, Nat.sub_add_cancel hk.le]
  rw [e]
  calc v π ^ (k1 - k2) ≤ v π ^ 1 := pow_le_pow_right_of_le_one' hle1 (by omega)
    _ = v π := pow_one _

theorem order_of_series_dvd_of (hC : DiscParameterDivision) : OrderOfSeriesDvd := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q j s hA hU h hh z hz n g hg hsh
  haveI : CompleteSpace B := Y.tt.1.ul.1.2.1
  haveI : IsUltrametricDist B := Y.tt.1.ul.1.1
  by_cases h0 : h = 0
  · rw [h0, map_zero]; exact zero_le
  obtain ⟨hvπ, -, hcore⟩ := uniformiserOrder_disc X L rd h1 Q j s hA hz (hC l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q j s hA z hz)
  obtain ⟨k0, hk0, hord⟩ := hcore h hh h0
  obtain ⟨C, hCg⟩ := hg
  have hn : n ≤ k0 := hord n ⟨PowerSeries.mk g, ⟨C, fun m => by rw [PowerSeries.coeff_mk]; exact hCg m⟩, hsh⟩
  rw [hk0]
  exact pow_le_pow_right_of_le_one' hvπ.le hn
end PadicSections.G.LocalCurveModels
