import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionTranslation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ChangeOfLevel

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PBAtEveryPrime p h) {n : ℕ} {ψ : AddChar (Fin h → ℤ_[p]) D.K}

theorem sum_br_mul_character_eq_zero_atEveryPrime (hψ : ∀ a, D.InLevelSublattice n a → ψ a = 1) {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (hu : ∀ i ∈ I, D.lpP n ⊤ (u i)) (h0 : ∑ i ∈ I, D.br (e i) * u i = 0) :
    ∑ i ∈ I, D.br (e i) * (kC (ψ (e i)) * u i) = 0 := by
  classical
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  choose π hπ using fun a => (hΞ.2 a).exists
  have h1 := D.rep_zero (D.Xi_sep hΞ) (g := fun c => ∑ i ∈ I.filter (fun i => π (e i) = c), D.br (e i - c) * u i)
    ⟨h0 ▸ D.lp_regroup I e u Ξ (fun i => π (e i)) fun i _ => (hπ _).1, fun c _ => D.lp_P_sum _ _ fun i hi => by
      obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
      exact D.lp_P_mul (D.levelComponent_bracket le_top (hπ _).2) (hu i hi')⟩
  rw [D.lp_regroup I e _ Ξ (fun i => π (e i)) fun i _ => (hπ _).1]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [← mul_zero (D.br c), ← mul_zero (kC (ψ c)), ← h1 c hc, Finset.mul_sum (a := kC (ψ c))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hi
  have h2 : ψ (e i) = ψ (π (e i)) := by
    rw [← mul_one (ψ (π _)), ← hψ _ (hπ (e i)).2, ← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [h2]
  ring

open Classical in
def torsionTranslateAtEveryPrime (n : ℕ) (ψ : AddChar (Fin h → ℤ_[p]) D.K) (f : IteratedPowerSeries D.K) : IteratedPowerSeries D.K :=
  if hf : ∃ T g, D.IsLevelDecomposition₂ n ⊤ f T g then ∑ a ∈ hf.choose, D.br a * (kC (ψ a) * hf.choose_spec.choose a) else 0
variable (hψ : ∀ a, D.InLevelSublattice n a → ψ a = 1)
include hψ

theorem torsionTranslation_eq_sum_atEveryPrime {ι : Type} (I : Finset ι) (e : ι → Fin h → ℤ_[p]) (u : ι → IteratedPowerSeries D.K)
    (hu : ∀ i ∈ I, D.lpP n ⊤ (u i)) {f : IteratedPowerSeries D.K} (h0 : f = ∑ i ∈ I, D.br (e i) * u i) :
    torsionTranslateAtEveryPrime D n ψ f = ∑ i ∈ I, D.br (e i) * (kC (ψ (e i)) * u i) := by
  have hf : ∃ T g, D.IsLevelDecomposition₂ n ⊤ f T g := h0 ▸ D.lp_A_of le_top I e u hu
  rw [torsionTranslateAtEveryPrime, dif_pos hf]
  have h1 := D.lp_rn_iff.1 hf.choose_spec.choose_spec
  have h2 := sum_br_mul_character_eq_zero_atEveryPrime D hψ (I.disjSum hf.choose) (Sum.elim e id) (Sum.elim u fun a => -hf.choose_spec.choose a)
    (by
      rintro (i | i) hi
      · exact hu i (by simpa using hi)
      · exact D.lp_P_neg (h1.2 i (by simpa using hi)))
    (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, id, mul_neg, Finset.sum_neg_distrib]
      rw [← h0, ← h1.1, add_neg_cancel])
  rw [Finset.sum_disjSum] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, id, mul_neg, Finset.sum_neg_distrib] at h2
  exact (add_neg_eq_zero.1 h2).symm

theorem torsionTranslation_eq_self_of_lpP_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.lpP n ⊤ f) : torsionTranslateAtEveryPrime D n ψ f = f := by
  rw [torsionTranslation_eq_sum_atEveryPrime D hψ {()} (fun _ => 0) (fun _ => f) (fun _ _ => hf) (by simp [D.bracket_zero₂])]
  simp [D.bracket_zero₂]

theorem torsionTranslation_add_atEveryPrime {f f' : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hf' : D.A n ⊤ f') :
    torsionTranslateAtEveryPrime D n ψ (f + f') = torsionTranslateAtEveryPrime D n ψ f + torsionTranslateAtEveryPrime D n ψ f' := by
  obtain ⟨T, g, hg⟩ := hf
  obtain ⟨T', g', hg'⟩ := hf'
  rw [torsionTranslation_eq_sum_atEveryPrime D hψ T id g hg.2 hg.1, torsionTranslation_eq_sum_atEveryPrime D hψ T' id g' hg'.2 hg'.1,
    torsionTranslation_eq_sum_atEveryPrime D hψ _ _ _ (by
      rintro (i | i) hi
      · exact hg.2 i (by simpa using hi)
      · exact hg'.2 i (by simpa using hi)) (D.lp_add_expand hg.1 hg'.1), Finset.sum_disjSum]
  rfl

theorem torsionTranslation_mul_atEveryPrime {f f' : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hf' : D.A n ⊤ f') :
    torsionTranslateAtEveryPrime D n ψ (f * f') = torsionTranslateAtEveryPrime D n ψ f * torsionTranslateAtEveryPrime D n ψ f' := by
  obtain ⟨T, g, hg⟩ := hf
  obtain ⟨T', g', hg'⟩ := hf'
  rw [torsionTranslation_eq_sum_atEveryPrime D hψ T id g hg.2 hg.1, torsionTranslation_eq_sum_atEveryPrime D hψ T' id g' hg'.2 hg'.1,
    torsionTranslation_eq_sum_atEveryPrime D hψ _ _ _ (fun q hq => D.lp_P_mul (hg.2 _ (Finset.mem_product.1 hq).1)
      (hg'.2 _ (Finset.mem_product.1 hq).2)) (D.lp_mul_expand hg.1 hg'.1), Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [id, D.bracket_add₃, AddChar.map_add_eq_mul, map_mul]
  ring

theorem torsionTranslation_sub_atEveryPrime {f f' : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hf' : D.A n ⊤ f') :
    torsionTranslateAtEveryPrime D n ψ (f - f') = torsionTranslateAtEveryPrime D n ψ f - torsionTranslateAtEveryPrime D n ψ f' := by
  have h1 := torsionTranslation_add_atEveryPrime D hψ (D.lp_A_add le_top hf (D.lp_A_neg hf')) hf'
  rw [neg_add_cancel_right, ← sub_eq_add_neg] at h1
  rw [h1, add_sub_cancel_right]

theorem torsionTranslation_sum_atEveryPrime {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries D.K} (hf : ∀ i, D.A n ⊤ (f i)) :
    torsionTranslateAtEveryPrime D n ψ (∑ i ∈ s, f i) = ∑ i ∈ s, torsionTranslateAtEveryPrime D n ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using torsionTranslation_eq_self_of_lpP_atEveryPrime D hψ D.lp_P_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, torsionTranslation_add_atEveryPrime D hψ (hf a)
      ((fr_mem_atEveryPrime D n _).1 (sum_mem fun i _ => (fr_mem_atEveryPrime D n _).2 (hf i))), ih]

theorem torsionTranslation_Ep_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : torsionTranslateAtEveryPrime D n ψ (PlaneEulerOperator f) = PlaneEulerOperator (torsionTranslateAtEveryPrime D n ψ f) := by
  obtain ⟨T, g, hg⟩ := hf
  have h1 : D.IsLevelDecomposition₂ n ⊤ (torsionTranslateAtEveryPrime D n ψ f) T fun a => kC (ψ a) * g a :=
    ⟨torsionTranslation_eq_sum_atEveryPrime D hψ T id g hg.2 hg.1, fun a ha => D.lp_P_mul (D.levelComponent_planeConst (Subfield.mem_top _)) (hg.2 a ha)⟩
  rw [D.planeEulerOperator_eq_sum_of_decomposition h1, torsionTranslation_eq_sum_atEveryPrime D hψ T id _ (fun a ha => D.lp_P_add
    (D.lp_P_mul (D.lp_P_mul (D.levelComponent_planeConst (Subfield.mem_top _)) D.lp_P_X) (hg.2 a ha)) (D.levelComponent_planeEulerOperator (hg.2 a ha)))
    (D.planeEulerOperator_eq_sum_of_decomposition hg)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : PlaneEulerOperator (kC (ψ a) : IteratedPowerSeries D.K) = 0 := by simp [PlaneEulerOperator, kC]
  rw [planeEulerOperator_mul, h2, id]
  ring

theorem eigP_torsionTranslation_atEveryPrime {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)} {x : D.K} {w : Fin R → IteratedPowerSeries D.K}
    (hT : ∀ i j, D.A n ⊤ (T i j)) (hw : ∀ i, D.A n ⊤ (w i)) (he : IsThetaEigenvector T x w) :
    IsThetaEigenvector (T.map (torsionTranslateAtEveryPrime D n ψ)) x fun i => torsionTranslateAtEveryPrime D n ψ (w i) := fun i => by
  have h1 : PlaneEulerOperator (w i) + ∑ j, T i j * w j = (1 + kC x * PowerSeries.X) * w i := he i
  have h2 : D.lpP n ⊤ (1 + kC x * PowerSeries.X) :=
    D.lp_P_add D.lp_P_one (D.lp_P_mul (D.levelComponent_planeConst (Subfield.mem_top _)) D.lp_P_X)
  have h3 := fun j => D.lp_A_mul le_top (hT i j) (hw j)
  have h4 := congrArg (torsionTranslateAtEveryPrime D n ψ) h1
  rw [torsionTranslation_add_atEveryPrime D hψ (D.levelRing_planeEulerOperator le_top (hw i)) ((fr_mem_atEveryPrime D n _).1 (sum_mem fun j _ => (fr_mem_atEveryPrime D n _).2 (h3 j))),
    torsionTranslation_sum_atEveryPrime D hψ _ h3, torsionTranslation_Ep_atEveryPrime D hψ (hw i), torsionTranslation_mul_atEveryPrime D hψ (D.A_T2 n h2.1 h2.2) (hw i), torsionTranslation_eq_self_of_lpP_atEveryPrime D hψ h2] at h4
  simp only [torsionTranslation_mul_atEveryPrime D hψ (hT i _) (hw _)] at h4
  exact h4

theorem co_torsionTranslation_eq_sum_atEveryPrime {Ξ : Finset (Fin h → ℤ_[p])} {w : IteratedPowerSeries D.K} {f : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hf : D.IsLevelDecomposition₂ n ⊤ w Ξ f) : co (torsionTranslateAtEveryPrime D n ψ w) 0 0 = ∑ ξ ∈ Ξ, ψ ξ * co (f ξ) 0 0 ∧
      co (torsionTranslateAtEveryPrime D n ψ w) 1 0 = ∑ ξ ∈ Ξ, ψ ξ * (co (f ξ) 1 0 + D.β ξ * co (f ξ) 0 0) ∧
      co (torsionTranslateAtEveryPrime D n ψ w) 0 1 = ∑ ξ ∈ Ξ, ψ ξ * (co (f ξ) 0 1 + D.γ ξ * co (f ξ) 0 0) := by
  rw [torsionTranslation_eq_sum_atEveryPrime D hψ Ξ id f hf.2 hf.1]
  simp only [planeCoeff_finset_sum, coeff_mul_zero_zero, coeff_mul_one_zero, coeff_mul_zero_one, PBAtEveryPrime.br, co_ex, D.planeCoeff_planeConst, id]
  refine ⟨Finset.sum_congr rfl fun _ _ => ?_, Finset.sum_congr rfl fun _ _ => ?_, Finset.sum_congr rfl fun _ _ => ?_⟩
  · simp
  · simp; ring
  · simp; ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
