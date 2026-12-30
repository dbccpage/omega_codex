import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.GaugeExistence
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

def seriesMatrixToLin (Θ : W0 R 3 → W0 R 3 → ℂ_[p]) : (W0 R 3 → ℂ_[p]) →ₗ[ℂ_[p]] (W0 R 3 → ℂ_[p]) where
  toFun := infiniteMatrixMulVec p Θ
  map_add' := app_add p Θ
  map_smul' := app_smul p Θ

theorem seriesMatrixToLin_apply (Θ : W0 R 3 → W0 R 3 → ℂ_[p]) (x : W0 R 3 → ℂ_[p]) :
    seriesMatrixToLin p Θ x = infiniteMatrixMulVec p Θ x := rfl

theorem seriesMatrixToLin_d1 (Θ : W0 R 3 → W0 R 3 → ℂ_[p]) (a : Fin R) (w : W0 R 3) :
    seriesMatrixToLin p Θ (letterSeries a) w = Θ w (wordOneLetter a) := by
  rw [seriesMatrixToLin_apply, app_eq, Finset.sum_eq_single (wordOneLetter a)]
  · simp [letterSeries]
  · intro b _ hb
    have : b.1 ≠ [a] := fun h => hb (Subtype.ext h)
    simp [letterSeries, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_self_eq_of_isDiagonalisableZeroOne {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (hD : isDiagonalisableZeroOne p P) : P * P = P := by
  obtain ⟨m, e, k, hk, he, hsp⟩ := hD
  have h1 : ∀ v, P.mulVec (P.mulVec v) = P.mulVec v := by
    intro v
    obtain ⟨t, rfl⟩ := hsp v
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, he]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hk l with h0 | h0 <;> simp [h0]
  ext i j
  have := congrFun (h1 (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at this
  simpa using this

def wordsTwoEmbedThree : W0 R 2 ↪ W0 R 3 :=
  ⟨fun w => ⟨w.1, w.2.trans (by norm_num)⟩, fun a b h => Subtype.ext (congrArg (fun z : W0 R 3 => z.1) h)⟩

def extendSeriesByZero (e : W0 R 2 → ℂ_[p]) : W0 R 3 → ℂ_[p] := fun w =>
  if h : w.1.length ≤ 2 then e ⟨w.1, h⟩ else 0

theorem extendSeriesByZero_up (e : W0 R 2 → ℂ_[p]) (w : W0 R 2) : extendSeriesByZero p e (wordsTwoEmbedThree w) = e w := by
  exact dif_pos (c := (wordsTwoEmbedThree w).1.length ≤ 2) w.2

theorem extendSeriesByZero_of (e : W0 R 2 → ℂ_[p]) (w : W0 R 3) (h : w.1.length ≤ 2) :
    extendSeriesByZero p e w = e ⟨w.1, h⟩ := dif_pos h

theorem app_ex (Θ : W0 R 3 → W0 R 3 → ℂ_[p]) (e : W0 R 2 → ℂ_[p]) (w : W0 R 2) :
    infiniteMatrixMulVec p Θ (extendSeriesByZero p e) (wordsTwoEmbedThree w) =
      infiniteMatrixMulVec p (fun w w' : W0 R 2 => Θ ⟨w.1, w.2.trans (by norm_num)⟩
        ⟨w'.1, w'.2.trans (by norm_num)⟩) e w := by
  rw [app_eq, app_eq]
  have e1 : ∑ j : W0 R 2, Θ ⟨w.1, w.2.trans (by norm_num)⟩ ⟨j.1, j.2.trans (by norm_num)⟩ * e j =
      ∑ j ∈ Finset.univ.map wordsTwoEmbedThree, Θ (wordsTwoEmbedThree w) j * extendSeriesByZero p e j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by rw [extendSeriesByZero_up]; rfl
  rw [e1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have : ¬ j.1.length ≤ 2 := by
    intro h
    apply hj
    rw [Finset.mem_map]
    exact ⟨⟨j.1, h⟩, Finset.mem_univ _, rfl⟩
  simp [extendSeriesByZero, this]

theorem isDiagonalisableModLengthThree_of (Θ : W0 R 3 → W0 R 3 → ℂ_[p])
    (h : isDiagonalisableIntEigen p (fun w w' : W0 R 2 => Θ ⟨w.1, w.2.trans (by norm_num)⟩
      ⟨w'.1, w'.2.trans (by norm_num)⟩)) : IsDiagonalisableModLengthThree (seriesMatrixToLin p Θ) := by
  obtain ⟨m, e, k, he, hsp⟩ := h
  refine ⟨m, fun l => extendSeriesByZero p (e l), fun l => (k l : ℂ_[p]), fun l w hw => ?_, fun v => ?_⟩
  · have hw2 : w.1.length ≤ 2 := by omega
    have e1 := app_ex p Θ (e l) ⟨w.1, hw2⟩
    rw [he l] at e1
    have e2 : infiniteMatrixMulVec p Θ (extendSeriesByZero p (e l)) w = (k l : ℂ_[p]) * e l ⟨w.1, hw2⟩ := e1
    change seriesMatrixToLin p Θ (extendSeriesByZero p (e l)) w - (k l : ℂ_[p]) * extendSeriesByZero p (e l) w = 0
    rw [extendSeriesByZero_of p _ w hw2, seriesMatrixToLin_apply, e2, sub_self]
  · obtain ⟨t, ht⟩ := hsp (truncateLengthTwo v)
    refine ⟨t, fun w hw => ?_⟩
    have hw2 : w.1.length ≤ 2 := by omega
    have e3 := congrFun ht ⟨w.1, hw2⟩
    rw [Finset.sum_apply] at e3
    rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
    change v w = _ at e3
    rw [e3]
    refine Finset.sum_congr rfl fun l _ => ?_
    change t l * e l ⟨w.1, hw2⟩ = t l * extendSeriesByZero p (e l) w
    rw [extendSeriesByZero_of p _ w hw2]

theorem truncated_derivation_weight_one : TruncatedDerivationWeightOne p := by
  intro R m Θ ξ l hder haug hD hS hx hlast hind hsum c
  have hT : IsAugmentedDerivation (seriesMatrixToLin p Θ) := ⟨hder, fun i => by rw [seriesMatrixToLin_d1]; exact haug i⟩
  have hP : derivationLinearPart (seriesMatrixToLin p Θ) = Matrix.of fun i j => Θ ⟨[i], by simp⟩ ⟨[j], by simp⟩ := by
    ext i j; simp only [derivationLinearPart, Matrix.of_apply, seriesMatrixToLin_d1]
  have hPP : derivationLinearPart (seriesMatrixToLin p Θ) * derivationLinearPart (seriesMatrixToLin p Θ) = derivationLinearPart (seriesMatrixToLin p Θ) := by
    rw [hP]; exact mul_self_eq_of_isDiagonalisableZeroOne p _ hD
  obtain ⟨u, hu, h3⟩ := exists_gauge_mem_lengthFiltration_three hT hPP (isDiagonalisableModLengthThree_of p Θ hS) (fun c => mem_J1.2 (hx c).2.1)
    (fun c => mem_J1.2 (hx c).1) (fun c => (hx c).2.2) hlast hind hsum c
  exact ⟨u, hu, fun w hw => h3 w (by omega)⟩

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
