import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.LocalRing

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}

namespace faceSeriesIsometricEmbedding
variable {E : Type} [NormedField E] [NormedAlgebra CC E] (J : faceSeriesIsometricEmbedding CC S ρ E)

theorem ev_add_of_Loc (hpos : ∀ i, 0 < ρ i) {y z : LeafSeriesFractionField m CC} (hy : Loc S ρ y) (hz : Loc S ρ z) :
    J.faceQuotientEval (y + z) = J.faceQuotientEval y + J.faceQuotientEval z := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := hy
  obtain ⟨f', g', hf', hg', hg0', h'⟩ := hz
  have hs : (y + z) * ik (g * g') = ik (f * g' + f' * g) := by
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  rw [J.ev_eq_j_kill_div hpos (Cv_add₂ (Cv_mul₂ hf hg') (Cv_mul₂ hf' hg)) (Cv_mul₂ hg hg')
    (by rw [map_mul]; exact mul_ne_zero hg0 hg0') hs,
    J.ev_eq_j_kill_div hpos hf hg hg0 h, J.ev_eq_j_kill_div hpos hf' hg' hg0' h']
  have n1 := J.faceEmbedding_ne_zero hpos (Fc_kill hg) hg0
  have n2 := J.faceEmbedding_ne_zero hpos (Fc_kill hg') hg0'
  have F1 := Fc_kill hf
  have F2 := Fc_kill hf'
  have G1 := Fc_kill hg
  have G2 := Fc_kill hg'
  rw [map_add, map_mul (kill S) f g', map_mul (kill S) f' g, map_mul (kill S) g g',
    J.add _ _ (Fc_mul₂ F1 G2) (Fc_mul₂ F2 G1), J.mul _ _ F1 G2, J.mul _ _ F2 G1, J.mul _ _ G1 G2,
    div_add_div _ _ n1 n2]
  ring

theorem ev_mul_of_Loc (hpos : ∀ i, 0 < ρ i) {y z : LeafSeriesFractionField m CC} (hy : Loc S ρ y) (hz : Loc S ρ z) :
    J.faceQuotientEval (y * z) = J.faceQuotientEval y * J.faceQuotientEval z := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := hy
  obtain ⟨f', g', hf', hg', hg0', h'⟩ := hz
  have hs : (y * z) * ik (g * g') = ik (f * f') := by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  rw [J.ev_eq_j_kill_div hpos (Cv_mul₂ hf hf') (Cv_mul₂ hg hg')
    (by rw [map_mul]; exact mul_ne_zero hg0 hg0') hs,
    J.ev_eq_j_kill_div hpos hf hg hg0 h, J.ev_eq_j_kill_div hpos hf' hg' hg0' h']
  rw [map_mul (kill S) f f', map_mul (kill S) g g', J.mul _ _ (Fc_kill hf) (Fc_kill hf'),
    J.mul _ _ (Fc_kill hg) (Fc_kill hg'), div_mul_div_comm]

theorem ev_ik_C_eq_algebraMap (hpos : ∀ i, 0 < ρ i) (c : CC) : J.faceQuotientEval (ik (MvPowerSeries.C c)) = algebraMap CC E c := by
  have hs : ik (MvPowerSeries.C c : PS m CC) * ik 1 = ik (MvPowerSeries.C c) := by rw [map_one, mul_one]
  rw [J.ev_eq_j_kill_div hpos (Cv_of_Fc (Fc_C c)) (Cv_of_Fc (Fc_one₂ (CC := CC) (m := m)))
    (by rw [map_one]; exact one_ne_zero) hs, kill_C₂, map_one, J.faceEmbedding_one, div_one, J.C]

theorem norm_ev_ik_eq_gaussNorm (hpos : ∀ i, 0 < ρ i) (f : PS m CC) (hf : Cv S ρ f) :
    ‖J.faceQuotientEval (ik f)‖ = polyradiusGaussNorm ρ (kill S f) := by
  have hs : ik f * ik (1 : PS m CC) = ik f := by rw [map_one, mul_one]
  rw [J.ev_eq_j_kill_div hpos hf (Cv_of_Fc (Fc_one₂ (CC := CC) (m := m))) (by rw [map_one]; exact one_ne_zero) hs,
    map_one, J.faceEmbedding_one, div_one, J.norm _ (Fc_kill hf)]

def gaussPointOfDenseQuotients (hpos : ∀ i, 0 < ρ i)
    (hd : ∀ (z : E) (ε : ℝ), 0 < ε → ∃ a b, isRestrictedFaceSeries S ρ a ∧ isRestrictedFaceSeries S ρ b ∧ b ≠ 0 ∧ ‖z - J.j a / J.j b‖ < ε) :
    FaceGaussPointField (CC := CC) E S ρ where
  pos := hpos
  L := faceLocalSubring S ρ
  mem _ := Iff.rfl
  ev := J.faceQuotientEval
  ev_add _ hx _ hy := J.ev_add_of_Loc hpos hx hy
  ev_mul _ hx _ hy := J.ev_mul_of_Loc hpos hx hy
  ev_C := J.ev_ik_C_eq_algebraMap hpos
  ev_norm := J.norm_ev_ik_eq_gaussNorm hpos
  dense z ε hε := by
    obtain ⟨a, b, ha, hb, hb0, h⟩ := hd z ε hε
    have hik : ik b ≠ 0 := fun e => hb0 (IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC) (e.trans (map_zero _).symm))
    have hq : ik a / ik b * ik b = ik a := div_mul_cancel₀ _ hik
    have hb1 : kill S b ≠ 0 := by rw [hb.2]; exact hb0
    refine ⟨ik a / ik b, ⟨a, b, Cv_of_Fc ha, Cv_of_Fc hb, hb1, hq⟩, ?_⟩
    rw [J.ev_eq_j_kill_div hpos (Cv_of_Fc ha) (Cv_of_Fc hb) hb1 hq, ha.2, hb.2]
    exact h

end faceSeriesIsometricEmbedding
end
end AbsoluteGrothendieck.DifferentialModuleFamily
