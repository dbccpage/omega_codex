import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.CoefficientShift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem reduction_eq_iff_series_eq_holds : ReductionEqIffSeriesEq := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X rd h1 j x hx x' hx'
  set i := (X.w j).1 with hi
  have hVb : ∀ y ∈ M.V i, ∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1 := fun y hy n => ((X.xp.2.2 y).2.2.2 j).1.1 hy n
  have hVi : ∀ y, (∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1) → y ∈ M.V i := fun y hy => ((X.xp.2.2 y).2.2.2 j).1.2 hy
  have hint : ∀ y ∈ M.V i, ∀ n, ∃ c : b.O, b.j c = S.C.co (X.ex y) j n := fun y hy n => by
    obtain ⟨k', hk'⟩ := (X.xp.2.2 y).2.1
    exact residueSeriesEmbedding_int b k' (hk' j n) (hVb y hy n)
  have hval : ∀ y ∈ M.V i, ∀ c : b.O, Val (X.w j).2 (M.red i y) (b.r c) →
      ‖S.C.co (X.ex y) j 0 - b.j c‖ < 1 := fun y hy c hv => ((((X.xp.2.2 y).2.2.2 j).2.2 hy c).1 hv).1
  have reduction_mul₂ : ∀ y ∈ M.V i, ∀ y' ∈ M.V i, M.red i (y * y') = M.red i y * M.red i y' := fun y hy y' hy' => by
    unfold GaussModel.red; rw [dif_pos hy, dif_pos hy', dif_pos ((M.V i).mul_mem _ _ hy hy'), ← map_mul]; rfl
  have cosub : ∀ n, S.C.co (X.ex (x - x')) j n = S.C.co (X.ex x) j n - S.C.co (X.ex x') j n := by
    intro n; rw [map_sub, map_sub]; rfl
  have hd : x - x' ∈ M.V i := (M.V i).sub_mem hx.1 hx'.1
  have hred : M.red i (x - x') = M.red i x - M.red i x' := LtL_D1_PtA.red_sub hx.1 hx'.1
  have hsubm : ∀ a c : ℂ_[l], ‖a - c‖ ≤ max ‖a‖ ‖c‖ := fun a c => by
    simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-c)
  have hval0 : ∀ {K' L' : Type} [Field K'] [Field L'] [Algebra K' L'] (V : HPlace K' L'), Val V 0 0 := fun V => by
    show V.1.valuation _ < 1; simp
  have hclose : ∀ n : ℕ, rd (S.C.co (X.ex x) j n) = rd (S.C.co (X.ex x') j n) → ‖S.C.co (X.ex (x - x')) j n‖ < 1 := by
    intro n h
    obtain ⟨c, hc⟩ := hint x hx.1 n
    obtain ⟨c', hc'⟩ := hint x' hx'.1 n
    rw [← hc, ← hc', h1, h1] at h
    have h2 : b.r (c - c') = 0 := by rw [map_sub, (algebraMap κ B).injective h, sub_self]
    have h3 := (UnitCoefficientShift.r_eq_zero_iff b _).1 h2
    rw [cosub, ← hc, ← hc']
    simpa [map_sub] using h3
  constructor
  · intro hxx
    set ta := X.ta j
    have hta : S.C.co (X.ex ta) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
    have hta0 : ta ≠ 0 := by
      intro h0
      have := congrFun hta 1
      rw [h0, map_zero, map_zero] at this
      simp at this
    have hti : ∀ m, S.C.co (X.ex ta⁻¹) j m = if m = -1 then 1 else 0 := by
      have h1' : X.ex ta * X.ex ta⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hta0, map_one]
      exact UnitCoefficientShift.co_inv S.C.toLr j hta h1'
    have htiV : ta⁻¹ ∈ M.V i := hVi _ fun m => by rw [hti]; split_ifs <;> simp
    ext n
    simp only [DiscPowerSeries, PowerSeries.coeff_mk]
    obtain ⟨c, hc⟩ := hint x hx.1 n
    obtain ⟨c', hc'⟩ := hint x' hx'.1 n
    rw [← hc, ← hc']
    apply UnitCoefficientShift.reduction_eq_of_norm_sub_lt_one b h1
    rw [hc, hc', ← cosub]
    have hsh : ∀ m, S.C.co (X.ex ((x - x') * ta⁻¹ ^ n)) j m = S.C.co (X.ex (x - x')) j (m + n) := by
      intro m
      rw [map_mul, map_pow]
      exact UnitCoefficientShift.co_shift_pow S.C.toLr j hti _ n m
    have hyV : (x - x') * ta⁻¹ ^ n ∈ M.V i := hVi _ fun m => by rw [hsh]; exact hVb _ hd _
    have hr0 : M.red i ((x - x') * ta⁻¹ ^ n) = 0 := by
      rw [reduction_mul₂ _ hd _ ((M.V i).pow_mem htiV n), hred, hxx, sub_self, zero_mul]
    have hv := hval _ hyV 0 (by rw [hr0, map_zero]; exact hval0 _)
    rw [hsh, zero_add] at hv
    simpa using hv
  · intro hS
    have hall : ∀ n : ℤ, ‖S.C.co (X.ex (x - x')) j n‖ < 1 := by
      intro n
      rcases lt_or_ge n 0 with hn | hn
      · rw [cosub]
        exact lt_of_le_of_lt (hsubm _ _) (max_lt (hx.2 n hn) (hx'.2 n hn))
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
        apply hclose m
        have := congrArg (PowerSeries.coeff m) hS
        simpa [DiscPowerSeries] using this
    rw [← sub_eq_zero, ← hred]
    by_contra hne
    obtain ⟨⟨e, he⟩, hre⟩ := (M.rd i).2.2.1 (M.red i (x - x'))⁻¹
    have hre' : M.red i e = (M.red i (x - x'))⁻¹ := by unfold GaussModel.red; rw [dif_pos he]; exact hre
    have hde : x - x' ∈ M.V i ∧ (x - x') * e ∈ M.V i := ⟨hd, (M.V i).mul_mem _ _ hd he⟩
    have hr1 : M.red i ((x - x') * e) = 1 := by rw [reduction_mul₂ _ hd _ he, hre', mul_inv_cancel₀ hne]
    have hv := hval _ hde.2 1 (by rw [hr1, map_one]; show (X.w j).2.1.valuation (1 - algebraMap κ _ 1) < 1; simp)
    have hsmall : ‖S.C.co (X.ex ((x - x') * e)) j 0‖ < 1 := by
      have hs : HasSum (fun i' => S.C.co (X.ex (x - x')) j i' * S.C.co (X.ex e) j (0 - i')) (S.C.co (X.ex ((x - x') * e)) j 0) := by
        rw [map_mul]; exact S.C.mu _ _ j 0
      exact UnitCoefficientShift.sum_lt hs fun i' => by
        rw [norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hall i') (hVb e he _)
    have hb1 : b.j ((1 : b.O) : Ω) = 1 := by simp
    rw [hb1] at hv
    have : ‖(1 : ℂ_[l])‖ < 1 := by
      have e1 : (1 : ℂ_[l]) = S.C.co (X.ex ((x - x') * e)) j 0 - (S.C.co (X.ex ((x - x') * e)) j 0 - 1) := by ring
      rw [e1]
      exact lt_of_le_of_lt (hsubm _ _) (max_lt hsmall hv)
    simp at this
end PadicSections.G.LocalCurveModels
