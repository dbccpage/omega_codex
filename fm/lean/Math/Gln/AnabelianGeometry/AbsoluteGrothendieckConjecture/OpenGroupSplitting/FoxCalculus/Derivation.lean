import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]}

open Classical in
def paddedFoxDerivation (hb : IsFreeProPBasis p V R b) (ab : F → Fin h → ℤ_[p]) (m : ℕ) (y : F) :
    Fin (R + m) → padicIntMvPowerSeries p h :=
  if hy : y ∈ V then Fin.append (pushedUniversalDerivation hb ab ⟨y, hy⟩) 0 else 0

open Classical in
def foxDerivation (hb : IsFreeProPBasis p V R b) (ab : F → Fin h → ℤ_[p]) (W : Subgroup F) (q : Fin m → F)
    (y : F) : Fin (R + m) → padicIntMvPowerSeries p h :=
  if y ∈ V then paddedFoxDerivation hb ab m y else
    if hw : ∃ k, y ∈ W ∧ y * (q k)⁻¹ ∈ V then
      paddedFoxDerivation hb ab m (y * (q hw.choose)⁻¹) +
        th p (ab (y * (q hw.choose)⁻¹)) • Pi.single (Fin.natAdd R hw.choose) 1
    else 0

theorem paddedFoxDerivation_of_mem (hb : IsFreeProPBasis p V R b) {v : F} (hv : v ∈ V) :
    paddedFoxDerivation hb ab m v = Fin.append (pushedUniversalDerivation hb ab ⟨v, hv⟩) 0 := by
  rw [paddedFoxDerivation, dif_pos hv]

theorem E_crossed (hb : IsFreeProPBasis p V R b) (hab : ∀ i, IsHom p V fun y => ab y i) {v w : F}
    (hv : v ∈ V) (hw : w ∈ V) :
    paddedFoxDerivation hb ab m (v * w) = paddedFoxDerivation hb ab m v + th p (ab v) • paddedFoxDerivation hb ab m w := by
  rw [paddedFoxDerivation_of_mem hb (V.mul_mem hv hw), paddedFoxDerivation_of_mem hb hv, paddedFoxDerivation_of_mem hb hw,
    show (⟨v * w, V.mul_mem hv hw⟩ : V) = ⟨v, hv⟩ * ⟨w, hw⟩ from rfl, foxDerivativeVector_mul hb hab]
  funext i
  refine Fin.addCases (fun r => ?_) (fun k => ?_) i
  · simp only [Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      add_zero]

theorem paddedFoxDerivation_one (hb : IsFreeProPBasis p V R b) : paddedFoxDerivation hb ab m 1 = 0 := by
  rw [paddedFoxDerivation_of_mem hb V.one_mem, show (⟨1, V.one_mem⟩ : V) = 1 from rfl, foxDerivativeVector_one]
  funext i
  refine Fin.addCases (fun r => ?_) (fun k => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]
  · simp only [Fin.append_right, Pi.zero_apply]

theorem D_V (hb : IsFreeProPBasis p V R b) {v : F} (hv : v ∈ V) :
    foxDerivation hb ab W q v = paddedFoxDerivation hb ab m v := by
  rw [foxDerivation, if_pos hv]

theorem foxDerivation_mul_coset_rep (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q) {u : F} (hu : u ∈ V) (k : Fin m) :
    foxDerivation hb ab W q (u * q k) =
      paddedFoxDerivation hb ab m u + th p (ab u) • Pi.single (Fin.natAdd R k) 1 := by
  have hn : u * q k ∉ V := fun h' => (hB.2.2.1 k).2 (by
    have := V.mul_mem (V.inv_mem hu) h'
    rwa [inv_mul_cancel_left] at this)
  have hW : u * q k ∈ W := W.mul_mem (hB.1 hu) (hB.2.2.1 k).1
  have hk : u * q k * (q k)⁻¹ ∈ V := by rwa [mul_inv_cancel_right]
  have hex : ∃ j, u * q k ∈ W ∧ u * q k * (q j)⁻¹ ∈ V := ⟨k, hW, hk⟩
  have hch : hex.choose = k := (hB.2.2.2 _ hW hn).unique hex.choose_spec.2 hk
  rw [foxDerivation, if_neg hn, dif_pos hex, hch, mul_inv_cancel_right]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
