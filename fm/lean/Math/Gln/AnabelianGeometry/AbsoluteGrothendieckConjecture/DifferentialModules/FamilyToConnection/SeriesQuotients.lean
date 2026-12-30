import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.FaceSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

def restrictedSeriesFreeOf (T : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) : Subring (PS m CC) :=
  MvPowerSeries.IsRestricted.subring ρ ⊓ RingHom.eqLocus (kill T) (RingHom.id _)

variable {T : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}

theorem mem_R_iff_isRestricted_and_kill_eq {f : PS m CC} : f ∈ restrictedSeriesFreeOf T ρ ↔ MvPowerSeries.IsRestricted ρ f ∧ kill T f = f := Iff.rfl

theorem Cv_of_mem_R {f : PS m CC} (hf : f ∈ restrictedSeriesFreeOf T ρ) : Cv T ρ f := Cv_of_isRestricted T (mem_R_iff_isRestricted_and_kill_eq.1 hf).1

theorem kill_mem_R {f : PS m CC} (hf : MvPowerSeries.IsRestricted ρ f) : kill T f ∈ restrictedSeriesFreeOf T ρ :=
  mem_R_iff_isRestricted_and_kill_eq.2 ⟨Cv_of_isRestricted T hf, kill_kill T f⟩

def restrictedQuotientsFreeOf (T : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) : Subring (LeafSeriesFractionField m CC) where
  carrier := {x | ∃ f ∈ restrictedSeriesFreeOf T ρ, ∃ g ∈ restrictedSeriesFreeOf T ρ, g ≠ 0 ∧ x * ik g = ik f}
  mul_mem' := by
    rintro x y ⟨f, hf, g, hg, g0, hx⟩ ⟨f', hf', g', hg', g0', hy⟩
    refine ⟨f * f', mul_mem hf hf', g * g', mul_mem hg hg', mul_ne_zero g0 g0', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, one_mul _⟩
  add_mem' := by
    rintro x y ⟨f, hf, g, hg, g0, hx⟩ ⟨f', hf', g', hg', g0', hy⟩
    refine ⟨f * g' + f' * g, add_mem (mul_mem hf hg') (mul_mem hf' hg), g * g', mul_mem hg hg',
      mul_ne_zero g0 g0', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [map_zero, zero_mul]⟩
  neg_mem' := by
    rintro x ⟨f, hf, g, hg, g0, hx⟩
    exact ⟨-f, neg_mem hf, g, hg, g0, by rw [map_neg, ← hx]; ring⟩

theorem mem_Q_iff_exists_quotient {x : LeafSeriesFractionField m CC} :
    x ∈ restrictedQuotientsFreeOf T ρ ↔ ∃ f ∈ restrictedSeriesFreeOf T ρ, ∃ g ∈ restrictedSeriesFreeOf T ρ, g ≠ 0 ∧ x * ik g = ik f := Iff.rfl

theorem ik_C_mem_Q (c : CC) : (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) ∈ restrictedQuotientsFreeOf T ρ :=
  mem_Q_iff_exists_quotient.2 ⟨_, mem_R_iff_isRestricted_and_kill_eq.2 ⟨MvPowerSeries.isRestricted_C ρ c, kill_C₂ T c⟩, 1, one_mem _, one_ne_zero,
    by rw [map_one, mul_one]⟩

section
variable {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ]

theorem Q_L_at_gaussPoint (x : FaceGaussPointField (CC := CC) Ψ T ρ) {y : LeafSeriesFractionField m CC} (hy : y ∈ restrictedQuotientsFreeOf T ρ) : y ∈ x.L := by
  obtain ⟨f, hf, g, hg, g0, h⟩ := mem_Q_iff_exists_quotient.1 hy
  exact x.mem_L_of_mul_ik_eq (Cv_of_mem_R hf) (Cv_of_mem_R hg) (by rw [(mem_R_iff_isRestricted_and_kill_eq.1 hg).2]; exact g0) h

theorem seriesQuotients_nm_at_gaussPoint (x : FaceGaussPointField (CC := CC) Ψ T ρ) {y : LeafSeriesFractionField m CC} {f g : PS m CC} (hf : f ∈ restrictedSeriesFreeOf T ρ) (hg : g ∈ restrictedSeriesFreeOf T ρ)
    (g0 : g ≠ 0) (h : y * ik g = ik f) :
    0 < polyradiusGaussNorm ρ g ∧ polyradiusGaussNorm ρ f = ‖x.ev y‖ * polyradiusGaussNorm ρ g := by
  have hy := Q_L_at_gaussPoint x (mem_Q_iff_exists_quotient.2 ⟨f, hf, g, hg, g0, h⟩)
  refine ⟨lt_of_le_of_ne (polyradiusGaussNorm_nonneg _ _) fun e =>
    g0 ((polyradiusGaussNorm_eq_zero_iff x.pos (mem_R_iff_isRestricted_and_kill_eq.1 hg).1).1 e.symm), ?_⟩
  have h1 := x.ev_norm f (Cv_of_mem_R hf)
  have h2 := x.ev_norm g (Cv_of_mem_R hg)
  rw [(mem_R_iff_isRestricted_and_kill_eq.1 hf).2] at h1
  rw [(mem_R_iff_isRestricted_and_kill_eq.1 hg).2] at h2
  rw [← h1, ← h2, ← norm_mul, ← x.ev_mul _ hy _ (x.ik_mem_L_of_Cv (Cv_of_mem_R hg)), h]

theorem seriesQuotients_ab_at_gaussPoint {a : Fin m → ℕ∞} (x : FaceGaussPointField (CC := CC) Ψ (dead a) ρ) (y : LeafSeriesFractionField m CC) (K : ℝ) :
    IsBoundedFraction₂ a ρ y K ↔ y ∈ restrictedQuotientsFreeOf (dead a) ρ ∧ ‖x.ev y‖ ≤ K := by
  constructor
  · rintro ⟨f, g, rf, rg, kf, kg, g0, h, hK⟩
    rw [sp_eq_kill_dead_face] at kf kg
    have hf : f ∈ restrictedSeriesFreeOf (dead a) ρ := mem_R_iff_isRestricted_and_kill_eq.2 ⟨rf, kf⟩
    have hg : g ∈ restrictedSeriesFreeOf (dead a) ρ := mem_R_iff_isRestricted_and_kill_eq.2 ⟨rg, kg⟩
    obtain ⟨h1, h2⟩ := seriesQuotients_nm_at_gaussPoint x hf hg g0 h
    rw [h2] at hK
    exact ⟨mem_Q_iff_exists_quotient.2 ⟨f, hf, g, hg, g0, h⟩, le_of_mul_le_mul_right hK h1⟩
  · rintro ⟨hy, hK⟩
    obtain ⟨f, hf, g, hg, g0, h⟩ := mem_Q_iff_exists_quotient.1 hy
    obtain ⟨h1, h2⟩ := seriesQuotients_nm_at_gaussPoint x hf hg g0 h
    refine ⟨f, g, (mem_R_iff_isRestricted_and_kill_eq.1 hf).1, (mem_R_iff_isRestricted_and_kill_eq.1 hg).1, ?_, ?_, g0, h, ?_⟩
    · rw [sp_eq_kill_dead_face]; exact (mem_R_iff_isRestricted_and_kill_eq.1 hf).2
    · rw [sp_eq_kill_dead_face]; exact (mem_R_iff_isRestricted_and_kill_eq.1 hg).2
    · rw [h2]; exact mul_le_mul_of_nonneg_right hK h1.le
end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
