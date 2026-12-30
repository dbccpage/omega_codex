import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem existsIntegralPoleParameter_holds (h3 : M3) : ExistsIntegralPoleParameter := by
  intro l _ Ω κ F _ _ _ _ b M hG w hw
  obtain ⟨i, P⟩ := w
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hfun : IsFunField κ (M.Fb i) := (M.rd i).1
  obtain ⟨⟨g, hg⟩, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hfun
  have hGs : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hv1 : (M.V i).valuation M.t = 1 := by simpa using hGs.2 0 b.O.zero_mem
  have ht : M.t ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 hv1.le
  have ht0 : M.t ≠ 0 := fun h => by simp [h] at hv1
  have hti : M.t⁻¹ ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hv1, inv_one])
  have hru : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simp only [GaussModel.red, dif_pos ht, dif_pos hti]
    rw [← map_mul]
    have h1 : (⟨M.t, ht⟩ * ⟨M.t⁻¹, hti⟩ : M.V i) = 1 := Subtype.ext (mul_inv_cancel₀ ht0)
    rw [h1, map_one]
  obtain ⟨Z, hZ⟩ : ∃ Z : HPlace κ (M.Fb i), M.red i M.t⁻¹ ∉ Z.1 := by
    by_contra hno
    simp only [not_exists, not_not] at hno
    obtain ⟨c, hc⟩ := PadicSections.G.RegularFunctionConstant.const_of_reg hL0 _ hno
    apply SpecialFibrePolesFinite.red_ne M i c⁻¹
    rw [map_inv₀, hc, hru, inv_inv]
  have hP : M.red i M.t⁻¹ ∈ P.1 := by
    rw [hru]
    exact (P.1.mem_or_inv_mem _).resolve_left hw
  have hPZ : P ≠ Z := fun h => hZ (h ▸ hP)
  obtain ⟨hbad, m, hM3⟩ := h3 l Ω κ F b M
  have hBfin : {V : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, V⟩ ∧ M.red i M.t⁻¹ ∈ V.1}.Finite :=
    (hbad.preimage sigma_mk_injective.injOn).subset (fun V hV => hV.1)
  set Bf := hBfin.toFinset with hBf
  have hmemB : ∀ V, V ∈ Bf ↔ ¬ M.Gd ⟨i, V⟩ ∧ M.red i M.t⁻¹ ∈ V.1 := fun V => Set.Finite.mem_toFinset _
  have hPB : P ∉ Bf := fun h => ((hmemB P).1 h).1 (hG ⟨i, P⟩ hw)
  have hZB : Z ∉ Bf := fun h => hZ ((hmemB Z).1 h).2
  let N : ℕ := 2 * g + 2 + m * Bf.card
  let D1 : HDiv κ (M.Fb i) := (N : ℤ) • Finsupp.single Z 1 - Finsupp.single P 1 - ∑ V ∈ Bf, Finsupp.single V (m : ℤ)
  let D2 : HDiv κ (M.Fb i) := D1 - Finsupp.single P 1
  have hD1 : ∀ V : HPlace κ (M.Fb i), D1 V = (N : ℤ) * (if Z = V then 1 else 0) - (if P = V then 1 else 0) - (if V ∈ Bf then (m : ℤ) else 0) := by
    intro V
    simp only [D1, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_ite_eq' Bf V (fun _ => (m : ℤ)) |>.trans (by simp)
  have hdS : ∀ (V : HPlace κ (M.Fb i)) (c : ℤ), HDiv.deg (Finsupp.single V c : HDiv κ (M.Fb i)) = c := by
    intro V c
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg, Nat.cast_one, mul_one]
  have hdeg1 : HDiv.deg D1 = (N : ℤ) - 1 - m * Bf.card := by
    have e1 : HDiv.deg D1 = degHom κ (M.Fb i) D1 := rfl
    rw [e1]
    simp only [D1, map_sub, map_zsmul, map_sum]
    have e2 : ∀ (V : HPlace κ (M.Fb i)) (c : ℤ), degHom κ (M.Fb i) (Finsupp.single V c) = c := hdS
    simp only [e2, Finset.sum_const, smul_eq_mul, mul_one, nsmul_eq_mul]
    ring
  have hdeg2 : HDiv.deg D2 = HDiv.deg D1 - 1 := by
    have e1 : HDiv.deg D2 = degHom κ (M.Fb i) D2 := rfl
    rw [e1]
    simp only [D2, map_sub]
    rw [show degHom κ (M.Fb i) (Finsupp.single P 1) = 1 from hdS P 1]
    rfl
  have hRR := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) hfun g hg
  have hr1 := hRR D1 (by rw [hdeg1]; push_cast [N]; nlinarith)
  have hr2 := hRR D2 (by rw [hdeg2, hdeg1]; push_cast [N]; nlinarith)
  have hnle : ¬ LSp D1 ≤ LSp D2 := by
    intro hle
    haveI := (hg.1 D2).1
    have h1 := Submodule.finrank_mono hle
    have h2 : (Module.finrank κ (LSp D1) : ℤ) ≤ Module.finrank κ (LSp D2) := by exact_mod_cast h1
    rw [hr1, hr2, hdeg2] at h2
    linarith
  obtain ⟨h, hh1, hh2⟩ := SetLike.not_le_iff_exists.1 hnle
  have hI1 : InL D1 h := PadicSections.V.inL_of_mem_LSp₂ hh1
  have hI2 : ¬ InL D2 h := fun hI => hh2 (Submodule.subset_span hI)
  have hD1P : D1 P = -1 := by rw [hD1]; simp [Ne.symm hPZ, hPB]
  have hD1B : ∀ V : HPlace κ (M.Fb i), V ∈ Bf → D1 V = -(m : ℤ) := by
    intro V hV
    have h1 : Z ≠ V := fun h => hZB (h ▸ hV)
    have h2 : P ≠ V := fun h => hPB (h ▸ hV)
    rw [hD1]; simp [h1, h2, hV]
  have hD1o : ∀ V : HPlace κ (M.Fb i), V ≠ Z → D1 V ≤ 0 := by
    intro V hV
    rw [hD1]
    have h1 : Z ≠ V := fun h => hV h.symm
    simp only [h1, if_false, mul_zero, zero_sub]
    split_ifs <;> simp
  have hle1 : ∀ (V : HPlace κ (M.Fb i)) (s : M.Fb i), IsUnif V s → ∀ n : ℕ, V.1.valuation s ^ (n : ℤ) ≤ 1 := by
    intro V s hs n
    rw [zpow_natCast]
    exact pow_le_one₀ zero_le hs.1.le
  have hreg : ∀ V : HPlace κ (M.Fb i), V ≠ Z → h ∈ V.1 := by
    intro V hV
    obtain ⟨s, hs⟩ := hunif V
    have h1 := hI1 V s hs
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -(D1 V) = n := ⟨(-(D1 V)).toNat, by have := hD1o V hV; omega⟩
    rw [hn] at h1
    exact (ValuationSubring.valuation_le_one_iff _ _).1 (h1.trans (hle1 V s hs n))
  let G : ∀ j, M.Fb j := Pi.single i h
  have hcond : ∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t⁻¹ ∈ w'.2.1 → G w'.1 ∈ w'.2.1 ∧
      (¬ M.Gd w' → ∀ s, IsUnif w'.2 s → w'.2.1.valuation (G w'.1) ≤ w'.2.1.valuation s ^ m) := by
    rintro ⟨i', V⟩ hV
    by_cases hi : i' = i
    · subst hi
      dsimp only at hV ⊢
      simp only [G, Pi.single_eq_same]
      have hVZ : V ≠ Z := fun h' => hZ (h' ▸ hV)
      refine ⟨hreg V hVZ, fun hbV s hs => ?_⟩
      have hVB : V ∈ Bf := (hmemB V).2 ⟨hbV, hV⟩
      have h1 := hI1 V s hs
      rw [hD1B V hVB, neg_neg, zpow_natCast] at h1
      exact h1
    · dsimp only
      simp only [G, Pi.single_eq_of_ne hi]
      exact ⟨V.1.zero_mem, fun _ s _ => by rw [map_zero]; exact zero_le⟩
  obtain ⟨a, haI, hared⟩ := hM3 M.t⁻¹ (Or.inr rfl) G hcond
  refine ⟨a, haI, ?_⟩
  show IsUnif P (M.red i a)
  rw [hared i]
  simp only [G, Pi.single_eq_same]
  have hh0 : h ≠ 0 := fun h0 => hI2 (by rw [h0]; intro V t _; rw [map_zero]; exact zero_le)
  obtain ⟨E, hE⟩ := hdiv h hh0
  obtain ⟨s, hs⟩ := hunif P
  have hvh := hE P s hs
  have hup : 1 ≤ E P := by
    have h1 := hI1 P s hs
    rw [hD1P, neg_neg, hvh] at h1
    exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hs _ _).1 h1
  have hlo : E P < 2 := by
    by_contra hc
    apply hI2
    intro V t ht
    by_cases hVP : V = P
    · rw [hVP] at ht ⊢
      have hts : P.1.valuation t = P.1.valuation s := le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)
      have hD2 : D2 P = -2 := by
        simp only [D2, Finsupp.sub_apply, Finsupp.single_eq_same, hD1P]
        norm_num
      rw [hD2, hts, hvh]
      exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hs _ _).2 (by omega)
    · have hD2 : D2 V = D1 V := by simp [D2, Finsupp.single_apply, Ne.symm hVP]
      rw [hD2]
      exact hI1 V t ht
  have hEP : E P = 1 := by omega
  rw [hEP, zpow_one] at hvh
  exact ⟨by rw [hvh]; exact hs.1, fun x hx => by rw [hvh]; exact hs.2 x hx⟩
end PadicSections.G.LocalCurveModels
