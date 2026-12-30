import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
variable (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ)

def isRestrictedFaceSeries (a : PS m CC) : Prop := MvPowerSeries.IsRestricted ρ a ∧ kill S a = a

variable {S ρ}

theorem Fc_kill {f : PS m CC} (hf : Cv S ρ f) : isRestrictedFaceSeries S ρ (kill S f) := ⟨hf, kill_kill S f⟩

theorem Cv_of_Fc {a : PS m CC} (ha : isRestrictedFaceSeries S ρ a) : Cv S ρ a := by
  unfold Cv
  rw [ha.2]
  exact ha.1

theorem Fc_add₂ {a b : PS m CC} (ha : isRestrictedFaceSeries S ρ a) (hb : isRestrictedFaceSeries S ρ b) : isRestrictedFaceSeries S ρ (a + b) :=
  ⟨MvPowerSeries.isRestricted.add ρ ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩

theorem Fc_mul₂ {a b : PS m CC} (ha : isRestrictedFaceSeries S ρ a) (hb : isRestrictedFaceSeries S ρ b) : isRestrictedFaceSeries S ρ (a * b) :=
  ⟨MvPowerSeries.isRestricted.mul ρ ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩

theorem Fc_C (c : CC) : isRestrictedFaceSeries S ρ (MvPowerSeries.C c : PS m CC) :=
  ⟨MvPowerSeries.isRestricted_C ρ c, kill_C₂ S c⟩

theorem Fc_one₂ : isRestrictedFaceSeries S ρ (1 : PS m CC) := by
  have h := Fc_C (m := m) (S := S) (ρ := ρ) (1 : CC)
  rwa [map_one] at h

theorem Loc_add₂ {y z : LeafSeriesFractionField m CC} (hy : Loc S ρ y) (hz : Loc S ρ z) : Loc S ρ (y + z) := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := hy
  obtain ⟨f', g', hf', hg', hg0', h'⟩ := hz
  refine ⟨f * g' + f' * g, g * g', Cv_add₂ (Cv_mul₂ hf hg') (Cv_mul₂ hf' hg), Cv_mul₂ hg hg', ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hg0 hg0'
  · rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring

theorem Loc_mul₂ {y z : LeafSeriesFractionField m CC} (hy : Loc S ρ y) (hz : Loc S ρ z) : Loc S ρ (y * z) := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := hy
  obtain ⟨f', g', hf', hg', hg0', h'⟩ := hz
  refine ⟨f * f', g * g', Cv_mul₂ hf hf', Cv_mul₂ hg hg', ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hg0 hg0'
  · rw [map_mul, map_mul, ← h, ← h']
    ring

theorem Loc_neg {y : LeafSeriesFractionField m CC} (hy : Loc S ρ y) : Loc S ρ (-y) := by
  obtain ⟨f, g, hf, hg, hg0, h⟩ := hy
  refine ⟨-f, g, Cv_neg₂ hf, hg, hg0, ?_⟩
  rw [map_neg, ← h]
  ring

theorem Loc_ik {f : PS m CC} (hf : Cv S ρ f) : Loc S ρ (ik f) :=
  ⟨f, 1, hf, Cv_of_Fc (Fc_one₂ (CC := CC) (m := m)), by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩

variable (S ρ) in
def faceLocalSubring : Subring (LeafSeriesFractionField m CC) where
  carrier := {y | Loc S ρ y}
  mul_mem' := Loc_mul₂
  one_mem' := by
    have h := Loc_ik (S := S) (ρ := ρ) (Cv_of_Fc (Fc_one₂ (CC := CC) (m := m)))
    rwa [map_one] at h
  add_mem' := Loc_add₂
  zero_mem' := by
    have h := Loc_ik (S := S) (ρ := ρ) (Cv_of_Fc (Fc_C (m := m) (0 : CC)))
    rwa [map_zero, map_zero] at h
  neg_mem' := Loc_neg

theorem kill_mul_kill_cross_eq {y : LeafSeriesFractionField m CC} {f g f' g' : PS m CC} (h : y * ik g = ik f) (h' : y * ik g' = ik f') :
    kill S f * kill S g' = kill S f' * kill S g := by
  have e : f * g' = f' * g := by
    apply IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  rw [← map_mul, ← map_mul, e]

variable (CC S ρ) in
structure faceSeriesIsometricEmbedding (E : Type) [NormedField E] [NormedAlgebra CC E] where
  j : PS m CC → E
  add : ∀ a b, isRestrictedFaceSeries S ρ a → isRestrictedFaceSeries S ρ b → j (a + b) = j a + j b
  mul : ∀ a b, isRestrictedFaceSeries S ρ a → isRestrictedFaceSeries S ρ b → j (a * b) = j a * j b
  C : ∀ c, j (MvPowerSeries.C c) = algebraMap CC E c
  norm : ∀ a, isRestrictedFaceSeries S ρ a → ‖j a‖ = polyradiusGaussNorm ρ a

namespace faceSeriesIsometricEmbedding
variable {E : Type} [NormedField E] [NormedAlgebra CC E] (J : faceSeriesIsometricEmbedding CC S ρ E)

theorem faceEmbedding_one : J.j 1 = 1 := by
  have h := J.C 1
  rwa [map_one, map_one] at h

theorem faceEmbedding_ne_zero (hpos : ∀ i, 0 < ρ i) {a : PS m CC} (ha : isRestrictedFaceSeries S ρ a) (h0 : a ≠ 0) : J.j a ≠ 0 := by
  rw [← norm_ne_zero_iff, J.norm a ha]
  exact fun h => h0 ((polyradiusGaussNorm_eq_zero_iff hpos ha.1).1 h)

open Classical in
def faceQuotientEval (y : LeafSeriesFractionField m CC) : E :=
  if h : Loc S ρ y then J.j (kill S h.choose) / J.j (kill S h.choose_spec.choose) else 0

theorem ev_eq_j_kill_div (hpos : ∀ i, 0 < ρ i) {y : LeafSeriesFractionField m CC} {f g : PS m CC} (hf : Cv S ρ f) (hg : Cv S ρ g)
    (hg0 : kill S g ≠ 0) (h : y * ik g = ik f) : J.faceQuotientEval y = J.j (kill S f) / J.j (kill S g) := by
  have hl : Loc S ρ y := ⟨f, g, hf, hg, hg0, h⟩
  unfold faceQuotientEval
  rw [dif_pos hl]
  obtain ⟨hf1, hg1, hg10, h1⟩ := hl.choose_spec.choose_spec
  have hn := J.faceEmbedding_ne_zero hpos (Fc_kill hg) hg0
  have hn1 := J.faceEmbedding_ne_zero hpos (Fc_kill hg1) hg10
  rw [div_eq_div_iff hn1 hn, ← J.mul _ _ (Fc_kill hf1) (Fc_kill hg),
    ← J.mul _ _ (Fc_kill hf) (Fc_kill hg1), kill_mul_kill_cross_eq h1 h]

end faceSeriesIsometricEmbedding
end
end AbsoluteGrothendieck.DifferentialModuleFamily
