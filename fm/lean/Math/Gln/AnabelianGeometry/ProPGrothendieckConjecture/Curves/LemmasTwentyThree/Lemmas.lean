import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part32

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup ProPGrothendieck.CurveTowers.T.K
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {a b a' b' : F}
def HasSameLeadingTerm₂ (w : AbsoluteValue F ℝ) (a b : F) : Prop := w (a - b) < w b
theorem HasSameLeadingTerm₂.ne (h : HasSameLeadingTerm₂ w a b) : b ≠ 0 := w.pos_iff.1 ((w.nonneg _).trans_lt h)
theorem HasSameLeadingTerm₂.rf (h : a ≠ 0) : HasSameLeadingTerm₂ w a a := by simpa [HasSameLeadingTerm₂] using h
include na
theorem HasSameLeadingTerm₂.eq (h : HasSameLeadingTerm₂ w a b) : w a = w b := le_antisymm (absoluteValue_le_of_sub_le na h.le le_rfl) (not_lt.1 fun o => by simpa using absoluteValue_sub_lt_of_lt₂ na o h)
theorem HasSameLeadingTerm₂.tr (h : HasSameLeadingTerm₂ w a b) (k : HasSameLeadingTerm₂ w b a') : HasSameLeadingTerm₂ w a a' := by simpa [HasSameLeadingTerm₂] using et_alt na (h.trans_eq (k.eq na)) k
theorem HasSameLeadingTerm₂.mul (h : HasSameLeadingTerm₂ w a b) (k : HasSameLeadingTerm₂ w a' b') : HasSameLeadingTerm₂ w (a * a') (b * b') := by
  rw [HasSameLeadingTerm₂, show a * a' - b * b' = a * (a' - b') + (a - b) * b' by ring]
  refine et_alt na ?_ ?_ <;> simp only [map_mul, h.eq na]
  exacts [mul_lt_mul_of_pos_left k (w.pos h.ne), mul_lt_mul_of_pos_right h (w.pos k.ne)]
theorem HasSameLeadingTerm₂.pow (h : HasSameLeadingTerm₂ w a b) (n : ℕ) : HasSameLeadingTerm₂ w (a ^ n) (b ^ n) := n.rec (by simp [HasSameLeadingTerm₂]) fun n i => by rw [pow_succ, pow_succ]; exact i.mul na h
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ ξ' s : T.KK} {ρ ρ' : ℝ}
theorem lead_mono_radius {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} (l : IsLeadApproximation T v D ζ e ξ ρ) (h : ρ ≤ ρ') : IsLeadApproximation T v D ζ e ξ ρ' := ⟨l.1, l.2.mono fun _ a y k => (a y k).trans_le h⟩
theorem w_sc {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} (l : IsLeadApproximation T v D ζ e ξ ρ) (h : s ≠ 0) : IsLeadApproximation T v (s • D) ζ e (s * ξ) (v s * ρ) := ⟨l.1, l.2.mono fun m a y k => by
  rw [Derivation.smul_apply, smul_eq_mul, show p ^ m * (s * D y) / y - s * ξ = s * (p ^ m * D y / y - ξ) by ring, map_mul]; exact mul_lt_mul_of_pos_left (a y k) (v.pos h)⟩
variable (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O O' : OpenSubgroup Y.Q} {e e' : O.toSubgroup →* Multiplicative ℤ_[p]}
include cv z
theorem lead_pow_prime_pow_iff (j : ℕ) : IsLeadApproximation T v D ζ (e ^ p ^ j) (p ^ j * ξ) (v p ^ j * ρ) ↔ IsLeadApproximation T v D ζ e ξ ρ := by
  have p0 := (absoluteValue_prime_pos_le_half cv).1
  refine ⟨fun l => ⟨?_, ((tendsto_add_atTop_nat j).eventually l.2).mono fun m a y k => ?_⟩, fun l => j.rec (by simpa using l) fun j i => ?_⟩
  · obtain ⟨f, c, q⟩ := g2_div l.1 j fun d => ⟨_, toAdd_pow_prime_pow_apply e j d⟩
    convert c using 2
    exact MonoidHom.ext fun d => toAdd.injective <| mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)) ((toAdd_pow_prime_pow_apply e j d).symm.trans (q ▸ toAdd_pow_prime_pow_apply f j d))
  · have := a y (isKummerRoot_pow_prime_pow z k j)
    rwa [show (p : T.KK) ^ (m + j) * D y / y - p ^ j * ξ = p ^ j * (p ^ m * D y / y - ξ) by ring, map_mul, map_pow, mul_lt_mul_iff_right₀ (pow_pos p0 j)] at this
  · convert leadApproximation_pow_prime z p0 i using 1
    exacts [by rw [← pow_mul, ← pow_add], by rw [pow_succ', mul_assoc], by rw [pow_succ', mul_assoc]]
include na
theorem w_ex (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) (c : Continuous e) (h : ∀ᶠ m in atTop, ∃ y, Km T ζ e m y ∧ v (p ^ m * D y / y - ξ) < ρ) : IsLeadApproximation T v D ζ e ξ ρ := by
  obtain ⟨m, y, -, r⟩ := h.exists
  refine ⟨c, (h.and (eventually_prime_pow_logDeriv_lt cv sm ((v.nonneg _).trans_lt r))).mono fun m ⟨⟨y, a, b⟩, k⟩ y' a' => ?_⟩
  have y0 := a.1
  have y1 := a'.1
  have := et_alt na (k (y' / y) ((tower_mem_fixedField_iff T _ _).2 fun d o => by
    rw [map_div₀, a.2 ⟨d, o⟩, a'.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((z m).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))))]) (div_ne_zero y1 y0)) b
  convert this using 2
  rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring
theorem lead_comp_inclusion₂ (h : O'.toSubgroup ≤ O.toSubgroup) (sm : IsSmoothWithCoordinate v D (fx _ T.af O') s) (l : IsLeadApproximation T v D ζ e ξ ρ) : IsLeadApproximation T v D ζ (e.comp (inclusion h)) ξ ρ :=
  w_ex na cv z sm (l.1.comp (continuous_subtype_val.subtype_mk _)) (l.2.mono fun m a => (U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 m).imp fun y k => ⟨⟨k.1, fun d => k.2 (inclusion h d)⟩, a y k⟩)
theorem w_ad (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) (l : IsLeadApproximation T v D ζ e ξ ρ) (l' : IsLeadApproximation T v D ζ e' ξ' ρ) : IsLeadApproximation T v D ζ (e * e') (ξ + ξ') ρ :=
  w_ex na cv z sm (l.1.mul l'.1) ((l.2.and l'.2).mono fun m a => by
    obtain ⟨y, k⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 m
    obtain ⟨y', k'⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O e' l'.1 m
    have y0 := k.1
    have y1 := k'.1
    refine ⟨y * y', ⟨mul_ne_zero y0 y1, fun d => by rw [map_mul, k.2, k'.2, smul_mul_smul_comm, ← xa_appr (z m).1.pow_eq_one]; rfl⟩, ?_⟩
    convert et_alt na (a.1 y k) (a.2 y' k') using 2
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; ring)
end ProPGrothendieck.CurveTowers.W
