import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ}
  {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F}

theorem s1_core (C : dsC v D L y) (nv : NormalizedValueCondition p w) (wy : w y ≤ 1) : (∀ a ∈ L, w a = v a) ∨
    ∃ W, IsSpecialFibrePoint₂ p v W ∧ y ∈ W ∧ ∀ a ∈ chartLocalRing L y W, w a ≤ 1 ∧ (W.valuation a < 1 → w a < 1) := by
  have yL : y ∈ L := C.sm.1.1
  have hv := C.hv
  have f1w : ∀ b ∈ dsB L y, w b ≤ 1 := fun b hb =>
    mem_valuationSubring_of_isIntegral_integralPolynomialRing (abvValuationSubring w nv.1) (fun c hc => by show w _ ≤ 1; rw [nv.2]; exact hc) wy hb.2
  have f1v : ∀ b ∈ dsB L y, v b ≤ 1 := fun b hb =>
    mem_valuationSubring_of_isIntegral_integralPolynomialRing (abvValuationSubring v hv) (fun c hc => by show v _ ≤ 1; rw [C.hc]; exact hc) C.sm.1.2.1 hb.2
  have f2 : ∀ b ∈ dsB L y, v b < 1 → w b < 1 := by
    intro b hb hlt
    by_cases b0 : b = 0
    · simp [b0]
    obtain ⟨c, c0, e, e1⟩ := C.nrm' hb.1 b0
    have h1 := f1w _ (C.sat b hb c⁻¹ e1.le)
    rw [Algebra.smul_def, map_mul, nv.2, norm_inv] at h1
    have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
    have h2 : w b ≤ ‖c‖ := by
      rw [inv_mul_le_iff₀ cp, mul_one] at h1
      exact h1
    exact h2.trans_lt (e ▸ hlt)
  have hml : ∀ {m t : F}, v m < 1 → v t ≤ 1 → v (m * t) < 1 := fun {m t} hm ht => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) hm ht
  by_cases hA : ∀ b ∈ dsB L y, v b = 1 → w b = 1
  · left
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨c, c0, e, e1⟩ := C.nrm' ha a0
    obtain ⟨q, hq, hqa⟩ := C.den (IntermediateField.smul_mem L ha (x := c⁻¹)) e1.le
    have wq := hA q (mem_dsB_of_mem_integralPolynomialRing yL (mem_integralPolynomialRing_of_isNormOneDenominator hq)) (C.vD hq)
    have h1 := hA _ hqa (by rw [map_mul, C.vD hq, e1, one_mul])
    rw [map_mul, wq, one_mul, Algebra.smul_def, map_mul, nv.2, norm_inv] at h1
    have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
    rw [e]
    field_simp at h1
    linarith
  right
  obtain ⟨a0, ha0, va0, wa0⟩ : ∃ b ∈ dsB L y, v b = 1 ∧ w b < 1 := by
    by_contra hn
    exact hA fun b hb vb => le_antisymm (f1w b hb) (not_lt.1 fun h => hn ⟨b, hb, vb, h⟩)
  let R : Subring F :=
    { carrier := {r | ∃ b ∈ dsB L y, ∃ c ∈ dsB L y, w c = 1 ∧ v (r * c - b) < 1}
      mul_mem' := by
        rintro r r' ⟨b, hb, c, hc, wc, h⟩ ⟨b', hb', c', hc', wc', h'⟩
        refine ⟨b * b', mul_mem hb hb', c * c', mul_mem hc hc', by rw [map_mul, wc, wc', one_mul], ?_⟩
        have e : r * r' * (c * c') - b * b' = (r * c - b) * (r' * c' - b') + ((r * c - b) * b' + (r' * c' - b') * b) := by ring
        rw [e]
        exact st_lt hv (hml h h'.le) (st_lt hv (hml h (f1v _ hb')) (hml h' (f1v _ hb)))
      one_mem' := ⟨1, one_mem _, 1, one_mem _, map_one _, by simp⟩
      add_mem' := by
        rintro r r' ⟨b, hb, c, hc, wc, h⟩ ⟨b', hb', c', hc', wc', h'⟩
        refine ⟨b * c' + b' * c, add_mem (mul_mem hb hc') (mul_mem hb' hc), c * c', mul_mem hc hc',
          by rw [map_mul, wc, wc', one_mul], ?_⟩
        have e : (r + r') * (c * c') - (b * c' + b' * c) = (r * c - b) * c' + (r' * c' - b') * c := by ring
        rw [e]
        exact st_lt hv (hml h (f1v _ hc')) (hml h' (f1v _ hc))
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, map_one _, by simp⟩
      neg_mem' := by
        rintro r ⟨b, hb, c, hc, wc, h⟩
        refine ⟨-b, neg_mem hb, c, hc, wc, ?_⟩
        have e : -r * c - -b = -(r * c - b) := by ring
        rw [e, v.map_neg]
        exact h }
  have hBR : ∀ b ∈ dsB L y, b ∈ R := fun b hb => ⟨b, hb, 1, one_mem _, map_one _, by simp⟩
  let I : Ideal R :=
    { carrier := {r | ∃ b ∈ dsB L y, ∃ c ∈ dsB L y, w c = 1 ∧ w b < 1 ∧ v (r.1 * c - b) < 1}
      add_mem' := by
        rintro r r' ⟨b, hb, c, hc, wc, wb, h⟩ ⟨b', hb', c', hc', wc', wb', h'⟩
        refine ⟨b * c' + b' * c, add_mem (mul_mem hb hc') (mul_mem hb' hc), c * c', mul_mem hc hc',
          by rw [map_mul, wc, wc', one_mul], st_lt nv.1 (by rw [map_mul, wc', mul_one]; exact wb)
            (by rw [map_mul, wc, mul_one]; exact wb'), ?_⟩
        have e : (r + r').1 * (c * c') - (b * c' + b' * c) = (r.1 * c - b) * c' + (r'.1 * c' - b') * c := by
          rw [Subring.coe_add]
          ring
        rw [e]
        exact st_lt hv (hml h (f1v _ hc')) (hml h' (f1v _ hc))
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, map_one _, by simp, by simp⟩
      smul_mem' := by
        rintro ⟨r, b, hb, c, hc, wc, h⟩ r' ⟨b', hb', c', hc', wc', wb', h'⟩
        refine ⟨b * b', mul_mem hb hb', c * c', mul_mem hc hc', by rw [map_mul, wc, wc', one_mul], ?_, ?_⟩
        · rw [map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right (f1w _ hb) (w.nonneg _) wb'
        have e : r * r'.1 * (c * c') - b * b' = (r * c - b) * (r'.1 * c' - b') + ((r * c - b) * b' + (r'.1 * c' - b') * b) := by ring
        show v (r * r'.1 * (c * c') - b * b') < 1
        rw [e]
        exact st_lt hv (hml h h'.le) (st_lt hv (hml h (f1v _ hb')) (hml h' (f1v _ hb))) }
  have hI : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    rintro ⟨b, hb, c, hc, wc, wb, h⟩
    have h1 : v (c - b) < 1 := by simpa using h
    have h2 := st_lt nv.1 (f2 _ (sub_mem hc hb) h1) wb
    rw [sub_add_cancel, wc] at h2
    exact lt_irrefl _ h2
  obtain ⟨W, hRW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have g3 : ∀ b ∈ dsB L y, w b < 1 → W.valuation b < 1 := fun b hb wb =>
    (ValuationSubring.mem_nonunits_iff W).1 (hIW ⟨⟨b, hBR b hb⟩, ⟨b, hb, 1, one_mem _, map_one _, wb, by simp⟩, rfl⟩)
  have g1 : ∀ r, v r < 1 → W.valuation r < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff W).1 (hIW ⟨⟨r, 0, zero_mem _, 1, one_mem _, map_one _, by simpa using hr⟩,
      ⟨0, zero_mem _, 1, one_mem _, map_one _, by simp, by simpa using hr⟩, rfl⟩)
  have g2 : ∀ a ∈ W, v a ≤ 1 := by
    intro a ha
    by_contra hn
    have h1 : v a⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 hn)
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem W a⁻¹).1 (g1 _ h1) with h | h
    · rw [inv_eq_zero] at h
      rw [h, map_zero] at hn
      exact hn zero_le_one
    · exact h (by rwa [inv_inv])
  have g4 : ∀ b ∈ dsB L y, w b = 1 → W.valuation b = 1 := by
    intro b hb wb
    have b0 : b ≠ 0 := fun h => by simp [h] at wb
    exact valuation_eq_one_of_inv_mem₅ (hRW (hBR b hb)) (hRW ⟨1, one_mem _, b, hb, wb, by simp [inv_mul_cancel₀ b0]⟩) b0
  have a00 : a0 ≠ 0 := fun h => by simp [h] at va0
  refine ⟨W, ⟨g2, fun a h => (W.valuation_le_one_iff a).1 (g1 a h).le, fun c hc =>
    hRW (hBR _ ((dsB L y).algebraMap_mem ⟨c, hc⟩)), a0⁻¹, by rw [map_inv₀, va0, inv_one], fun h =>
      ((valuation_lt_one_iff_eq_zero_or_inv_notMem W a0).1 (g3 a0 ha0 wa0)).elim a00 (· h)⟩, hRW (hBR _ (mem_dsB_of_mem_integralPolynomialRing yL self_mem_integralPolynomialRing)), ?_⟩
  rintro a ⟨b, hb, vb, hab⟩
  have wb : w b = 1 := le_antisymm (f1w b hb) (not_lt.1 fun h => (g3 b hb h).ne vb)
  have e : w (a * b) = w a := by rw [map_mul, wb, mul_one]
  refine ⟨e ▸ f1w _ hab, fun h => ?_⟩
  rw [← e]
  refine lt_of_le_of_ne (f1w _ hab) fun h1 => ?_
  have := g4 _ hab h1
  rw [map_mul, vb, mul_one] at this
  exact h.ne this
end

theorem s1_of : S1 := by
  intro p _ X w L hL nv
  subst hL
  obtain ⟨hv, hc, dx, gd⟩ := X.gd
  obtain ⟨x0, ch⟩ := CurvesPositiveChar.d0_chart p X.T.KK X.v X.D _ X.odd hv hc X.g X.x X.auxiliaryFullCondition.1 (tower_isGalois_fixedField_top X.T) dx gd
  obtain ⟨y, hy, wy⟩ : ∃ y, (y = X.x ∨ y = X.x⁻¹) ∧ w y ≤ 1 := by
    rcases le_total (w X.x) 1 with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h⟩
  rcases s1_core (ch y hy).1 nv wy with h | ⟨W, pt, yW, h⟩
  · exact .inl h
  · refine .inr ⟨W, pt, fun a ha => h a ?_⟩
    rw [← chartLocalRing_eq_Lr x0 gd.1.1.1 yW hy] at ha
    exact ha
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
