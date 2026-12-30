import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.Chart

namespace FormsAsCovers.Graph.Covered
open Grand Grand.Limit NumberField IsDedekindDomain Tube Filter Topology Real
variable {n : ℕ} [HasField n] (v : HeightOneSpectrum (𝓞 (Fld n))) {c : Chain n}

variable [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [CoverPlaces n P] {p : P} {h : linearGL n} {D : P → ℝ} {C : ℝ}

theorem isFinite_of_stays (s : Stays (seen p h)) : IsFinite (pair p).chain := s.sharp_view

noncomputable abbrev leg (p : P) : ℝ := (pair p).chain.zFin v * step v

noncomputable abbrev leg' (p : P) : ℝ := (pair p).chain.fieldMirror.zFin v * step v

theorem periods (s : Stays (seen p h)) :
    (min (leg v p) (exp (-position h.1) * leg' v p) < duration (seen p h) → exp (-position h.1) * leg' v p = leg v p) ∧ ∀ i,
    (∀ j ≠ i, 0 < left (seen p h) j) → (∀ j ≠ i, 0 < right (seen p h) j) → min (leg v p) (exp (-position h.1) * leg' v p) ≤ duration (seen p h) := by
  obtain ⟨a, b, e, prime, k⟩ := exists_uniformiser v
  rw [position, neg_neg, exp_log (𝔸.absDet_pos _), leg, leg', ← fieldAnomaly_uniformiser k (pair p).fixed (isFinite_of_stays s).1,
    ← fieldAnomaly_uniformiser k (pair p).fixed.isFixed_fieldMirror (by simpa using (isFinite_of_stays s).2)]
  exact ⟨s.fieldAnomaly_mirror (pair p).fixed h.2 e, fun _ => s.corner (pair p).fixed h.2 e prime⟩

theorem progression_of_stays [IsGauss (Fld n)] (s : Stays (seen p h)) (z : 0 < leg v p) : IsProgression (graph (pair p).det) (step v) (leg v p) (leg' v p) := by
  have z' : 0 < (pair p).chain.fieldMirror.zFin v := (Chain.zFin_nonneg _ v).lt_of_ne' fun e =>
    z.ne (by simpa only [leg', e, zero_mul, mul_zero, min_lt_iff, s.duration_pos, or_true, forall_const] using (periods v s).1)
  have := isProgression (pair p).det_fixed (v := v) (((pair p).zFin_det v).symm ▸ pos_of_mul_pos_left z (step_pos' v).le) (((pair p).zFin_det' v).symm ▸ z')
  rwa [(pair p).zFin_det v, (pair p).zFin_det' v] at this

omit [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem leg_nonneg (p : P) : 0 ≤ leg v p := mul_nonneg (Chain.zFin_nonneg ..) (step_pos' v).le

theorem convex_pole : IsConvex (pole : P → ℝ) :=
  ((IsConvex.of_unit (neg_mem ((CoverPlaces.chains P).unit _))).max .zero).div_const (log_nonneg one_le_two)

theorem unit_legs (s : Finset (HeightOneSpectrum (𝓞 (Fld n)))) : (fun p : P => ∑ v ∈ s, leg v p - (∑ v ∈ s, step v) / fdeg n * pole p) ∈ units P := by
  obtain ⟨φ, e⟩ := Export.exists_fibre s fun v _ => (step_pos' v).le
  convert (CoverPlaces.chains P).unit φ.val using 2 with p
  exact .trans (by simp only [leg, mul_comm (step _)]; ring) (e _ (pair p).fixed).1

theorem unit_leg : (fun p : P => leg v p - step v / fdeg n * pole p) ∈ units P := by simpa using unit_legs {v}

theorem isVertical_of_leg (div : IsDivisor D) (pos : 0 ≤ D) (le : ∀ᶠ p in almost P, pole p = 0 → 0 < leg v p → D p ≤ C * leg v p) : IsVertical pole D :=
  have z (p : P) (l : 0 < leg v p) : pole p = 0 := sharp_of_zFin (pos_of_mul_pos_left l (step_pos' v).le)
  isVertical_of_le convex_pole (fun _ => Chain.z_nonneg _) (leg_nonneg v) (div_pos (step_pos' v) (mod_cast fieldDegree_pos n)) (unit_leg v)
    (fun p => (leg_nonneg v p).eq_or_lt'.imp_right (z p)) div pos (le.mono fun p k l => k (z p l) l)

theorem isVertical_of_two (div : IsDivisor D) (pos : 0 ≤ D)
    (le : ∀ᶠ p in almost P, pole p = 0 → 0 < (pair p).chain.zp 2 → D p ≤ C * (pair p).chain.zp 2) : IsVertical pole D :=
  have z (p : P) := mul_eq_zero.1 ((pair p).chain.z_mul_fibreWeight 2)
  isVertical_of_le convex_pole (fun _ => Chain.z_nonneg _) (fun p => (pair p).chain.fibreWeight_nonneg 2) (log_pos one_lt_two)
    (by convert (CoverPlaces.chains P).unit (Chain.shrink (2 : ℕ) (Chain.origin n)) using 2 with p
        exact .trans (by simp [mul_comm]) ((pair p).chain.anomaly_nat two_ne_zero).symm)
    (fun p => (z p).symm) div pos (le.mono fun p k l => k ((z p).resolve_right l.ne') l)

end FormsAsCovers.Graph.Covered
