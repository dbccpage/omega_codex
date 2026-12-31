import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.ValuesOfQuotients
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section B
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem valuation_red_le_at_good_place (hM2 : M2) (hCn : ModelConstantsStatement) (D : HDiv Ω F) {a : F} (ha : a ∈ LSp D) (ha0 : a ≠ 0)
    {i : Fin M.n} {W : HPlace κ (M.Fb i)} (hg : M.Gd ⟨i, W⟩) {e : Ω}
    (he : M.red i (algebraMap Ω F e * a) ≠ 0) {π : M.Fb i} (hπ : IsUnif W π) :
    W.1.valuation (M.red i (algebraMap Ω F e * a)) ≤
      W.1.valuation π ^ (-(D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)) := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, huF, hdivF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hbF : ∀ i, _ := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hM := hM2 l Ω κ F b M
  have haL := mem_riemannRochSpace_iff_inL₃.1 ha
  have hc : ∀ j, ∃ c : Ω, M.red j (algebraMap Ω F c * a) ≠ 0 ∧ (j = i → c = e) := by
    intro j
    by_cases hj : j = i
    · subst hj; exact ⟨e, he, fun _ => rfl⟩
    · obtain ⟨c, hcv⟩ := LtL_holds M j a ha0
      refine ⟨c, ?_, fun h => absurd h hj⟩
      have hm : algebraMap Ω F c * a ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 hcv.le
      rw [reduction_eq_residueMap M j hm]; exact (residueMap_ne_zero_iff₂ M j _).2 hcv
  choose c hcne hc1 using hc
  obtain ⟨E, hE⟩ := hdivF a ha0
  have hE' : ∀ j, ∃ E', IsDivOf κ (M.Fb j) (M.red j (algebraMap Ω F (c j) * a)) E' :=
    fun j => (hbF j).2.2.1 _ (hcne j)
  choose E' hE' using hE'
  have hcn := hCn l Ω κ F b M a E c E' ⟨i, W⟩ ⟨ha0, hE⟩ (fun j => ⟨hcne j, hE' j⟩)
  have hR : (∑ j, (E' j).sum fun W' m => if M.SameChartValues ⟨i, W⟩ ⟨j, W'⟩ then m else 0) = E' i W := by
    rw [Finset.sum_eq_single i]
    · have e1 : ((E' i).sum fun W' m => if M.SameChartValues ⟨i, W⟩ ⟨i, W'⟩ then m else 0) =
          (E' i).sum fun W' m => if W = W' then m else 0 := by
        refine Finsupp.sum_congr (fun W' _ => ?_)
        by_cases hW : W = W'
        · subst hW; rw [if_pos (hM.1.refl _), if_pos rfl]
        · rw [if_neg hW, if_neg]
          intro hs
          apply hW
          have := hg.1 _ hs
          exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
      rw [e1, Finsupp.sum_ite_self_eq]
    · intro j _ hj
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero (fun W' _ => ?_)
      rw [if_neg]
      intro hs
      exact hj (congrArg Sigma.fst (hg.1 _ hs))
    · simp
  have h0D : 0 ≤ E + D := (mem_riemannRochSpace_iff_nonneg huF hE).1 haL
  have hsplit : ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) =
      (E.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) +
        (D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) :=
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)
  have hnn : 0 ≤ ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) := by
    rw [Finsupp.sum]
    refine Finset.sum_nonneg (fun Q _ => ?_)
    split_ifs
    · simpa using Finsupp.le_def.1 h0D Q
    · exact le_rfl
  have hge : -(D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) ≤ E' i W := by
    rw [← hR, ← hcn]; linarith
  rw [← hc1 i rfl, hE' i W π hπ]
  exact (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).2 hge

theorem valuation_red_le_at_bad_place (hM2 : M2) {D E : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) (hEon : M.IsSupportedOverGoodPoints E) {h : F}
    (hh : IsPrincipalDivisorOf h E) (huF : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) (N : ℕ) (hN : 0 < N) (c : Fin M.n → Ω)
    (hc : ∀ i, (M.V i).valuation (algebraMap Ω F (c i ^ N) * h) = 1) {a : F} (ha : a ∈ LSp D)
    (hA : ∀ i, algebraMap Ω F (c i) * a ∈ M.V i) {i : Fin M.n} {W : HPlace κ (M.Fb i)}
    (hw : ¬ M.Gd ⟨i, W⟩) (Es : HDiv κ (M.Fb i))
    (hEs : IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F (c i ^ N) * h)) Es) (σ : ℤ)
    (hσ : Es W = N * σ) {π : M.Fb i} (hπ : IsUnif W π) :
    W.1.valuation (M.red i (algebraMap Ω F (c i) * a)) ≤ W.1.valuation π ^ σ := by
  have hM := hM2 l Ω κ F b M
  obtain ⟨c0, hc0⟩ := val_red_mul_pow_mul_inv M hM2 hDon hEon hh huF N hN c hc ha ha hA hA hw
  have hv := valuation_le_one_of_val₂ (hc0 ⟨i, W⟩ (hM.1.refl _))
  simp only at hv
  set f := M.red i (algebraMap Ω F (c i) * a) with hf
  set H := M.red i (algebraMap Ω F (c i ^ N) * h) with hHd
  have hH : W.1.valuation H = W.1.valuation π ^ ((N : ℤ) * σ) := by rw [hEs W π hπ, hσ]
  have hH0 : W.1.valuation H ≠ 0 := by rw [hH]; exact zpow_ne_zero _ (valuation_ne_zero_of_isUnif₄ hπ)
  have e1 : f * f ^ (N - 1) = f ^ N := by
    rw [← pow_succ']; congr 1; omega
  rw [e1, map_mul, map_inv₀, map_pow] at hv
  have h2 : W.1.valuation f ^ N ≤ W.1.valuation H := by
    calc W.1.valuation f ^ N = W.1.valuation f ^ N * (W.1.valuation H)⁻¹ * W.1.valuation H := by
          rw [mul_assoc, inv_mul_cancel₀ hH0, mul_one]
      _ ≤ 1 * W.1.valuation H := by gcongr
      _ = W.1.valuation H := one_mul _
  have h3 : W.1.valuation H = (W.1.valuation π ^ σ) ^ N := by
    rw [hH, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [h3] at h2
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' hN.ne').1 h2

theorem red_smul_mem_riemannRoch (hM2 : M2) (hCn : ModelConstantsStatement) {D E : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) (hEon : M.IsSupportedOverGoodPoints E)
    {h : F} (hh : IsPrincipalDivisorOf h E) (N : ℕ) (hN : 0 < N) (c : Fin M.n → Ω)
    (hc : ∀ i, (M.V i).valuation (algebraMap Ω F (c i ^ N) * h) = 1) (σ : M.SpecialFibrePlace → ℤ)
    (Es : ∀ i, HDiv κ (M.Fb i)) (hEs : ∀ i, IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F (c i ^ N) * h)) (Es i))
    (hσ : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → Es w.1 w.2 = N * σ w) (Db : ∀ i, HDiv κ (M.Fb i))
    (hDb : ∀ i W, Db i W = (D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) -
      if M.Gd ⟨i, W⟩ then 0 else σ ⟨i, W⟩)
    {a : F} (ha : a ∈ LSp D) (hA : ∀ i, algebraMap Ω F (c i) * a ∈ M.V i) (i : Fin M.n) :
    M.red i (algebraMap Ω F (c i) * a) ∈ LSp (Db i) := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨-, huF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  rw [mem_riemannRochSpace_iff_inL₃]
  intro W π hπ
  by_cases h0 : M.red i (algebraMap Ω F (c i) * a) = 0
  · rw [h0, map_zero]; exact zero_le'
  have ha0 : a ≠ 0 := by rintro rfl; rw [mul_zero] at h0; exact h0 (red_zero_eq_zero₃ M i)
  by_cases hg : M.Gd ⟨i, W⟩
  · rw [hDb, if_pos hg, sub_zero]
    exact valuation_red_le_at_good_place M hM2 hCn D ha ha0 hg h0 hπ
  · rw [hDb, if_neg hg, sum_over_bad_place_eq_zero₂ M hM2 hDon hg, zero_sub, neg_neg]
    exact valuation_red_le_at_bad_place M hM2 hDon hEon hh huF N hN c hc ha hA hg (Es i) (hEs i) (σ ⟨i, W⟩)
      (hσ ⟨i, W⟩ hg) hπ
end B
end PadicSections.G.LocalCurveModels
