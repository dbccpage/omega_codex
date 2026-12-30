import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative
section
variable {P : Type} [Group P] [TopologicalSpace P] {U : Subgroup P} {n : ℕ}
theorem pow_mem_levelKernel {u : P} (hu : u ∈ U) : u ^ n ∈ Lw U n :=
  (mem_Lw_iff_locallyConstant (d := (⟨u, hu⟩ : U) ^ n)).2 fun f _ => by
    rw [map_pow]
    exact toAdd.injective (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
theorem commutator_mem_levelKernel {u w : P} (hu : u ∈ U) (hw : w ∈ U) : u * w * u⁻¹ * w⁻¹ ∈ Lw U n :=
  (mem_Lw_iff_locallyConstant (d := (⟨u, hu⟩ : U) * ⟨w, hw⟩ * ⟨u, hu⟩⁻¹ * ⟨w, hw⟩⁻¹)).2 fun f _ => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f _) (f _), mul_inv_cancel_right, mul_inv_cancel]
theorem normal_levelKernel [IsTopologicalGroup P] [nU : U.Normal] : (Lw U n).Normal := ⟨fun d hd g => by
  have dU := Lw_le_self hd
  refine (mem_Lw_iff_locallyConstant (d := (⟨g * d * g⁻¹, nU.conj_mem d dU g⟩ : U))).2 fun f cf => ?_
  let κ : U →* U := ((MulAut.conj g).toMonoidHom.comp U.subtype).codRestrict U fun y => nU.conj_mem y y.2 g
  exact (mem_Lw_iff_locallyConstant (d := (⟨d, dU⟩ : U))).1 hd (f.comp κ) (cf.comp_continuous (Continuous.subtype_mk (by
    show Continuous fun y : U => g * (y : P) * g⁻¹
    fun_prop) _))⟩
end
theorem invariant_class_mul_pow_eq_add {P R : Type} [Group P] [CommRing R] [IsDomain R] {V H : Subgroup P} {l : ℕ} (l0 : (l : R) ≠ 0) (ex : ∀ h ∈ H, h ^ l ∈ V) (ab : ∀ h ∈ H, ∀ k ∈ H, h * k * h⁻¹ * k⁻¹ ∈ V)
    (hVH : V ≤ H) {e : P → R} (A : ∀ x ∈ V, ∀ y ∈ V, e (x * y) = e x + e y) (I : ∀ h ∈ H, ∀ x ∈ V, e (h * x * h⁻¹) = e x) {h k : P} (hh : h ∈ H) (hk : k ∈ H) :
    e ((h * k) ^ l) = e (h ^ l) + e (k ^ l) := by
  have nV : ∀ g ∈ H, ∀ x ∈ V, g * x * g⁻¹ ∈ V := fun g hg x hx => by simpa using V.mul_mem (ab g hg x (hVH hx)) hx
  have e1 : e 1 = 0 := by have := A 1 V.one_mem 1 V.one_mem; rw [mul_one] at this; linear_combination -this
  have ei : ∀ x ∈ V, e x⁻¹ = -e x := fun x hx => by
    have := A x hx x⁻¹ (V.inv_mem hx); rw [mul_inv_cancel, e1] at this; linear_combination -this
  have c0 : ∀ a ∈ H, ∀ b ∈ H, e (a * b * a⁻¹ * b⁻¹) = 0 := fun a ha b hb => by
    have st : ∀ j : ℕ, e (a ^ j * b * (a ^ j)⁻¹ * b⁻¹) = j * e (a * b * a⁻¹ * b⁻¹) := fun j => by
      induction j with
      | zero => simp [e1]
      | succ j ih =>
        rw [show a ^ (j + 1) * b * (a ^ (j + 1))⁻¹ * b⁻¹ = a * (a ^ j * b * (a ^ j)⁻¹ * b⁻¹) * a⁻¹ * (a * b * a⁻¹ * b⁻¹) by rw [pow_succ']; group,
          A _ (nV a ha _ (ab _ (H.pow_mem ha j) b hb)) _ (ab a ha b hb), I a ha _ (ab _ (H.pow_mem ha j) b hb), ih]
        push_cast; ring
    have t := st l
    rw [mul_assoc (a ^ l * b), mul_assoc (a ^ l), A _ (ex a ha) _ (by simpa [mul_assoc] using nV b hb _ (V.inv_mem (ex a ha))), ← mul_assoc b, I b hb _ (V.inv_mem (ex a ha)), ei _ (ex a ha), add_neg_cancel] at t
    exact (mul_eq_zero.1 t.symm).resolve_left l0
  have st : ∀ j : ℕ, ∃ v ∈ V, e v = 0 ∧ (h * k) ^ j = h ^ j * k ^ j * v := fun j => by
    induction j with
    | zero => exact ⟨1, V.one_mem, e1, by simp⟩
    | succ j ih =>
      obtain ⟨v, hv, ev, w⟩ := ih
      have hkH := H.mul_mem hh hk
      have m1 := nV _ (H.inv_mem hkH) v hv
      have m2 := ab _ (H.inv_mem hh) _ (H.pow_mem hk j)
      have m3 := nV _ (H.inv_mem (H.pow_mem hk (j + 1))) _ m2
      refine ⟨(k ^ (j + 1))⁻¹ * (h⁻¹ * k ^ j * h⁻¹⁻¹ * (k ^ j)⁻¹) * (k ^ (j + 1))⁻¹⁻¹ * ((h * k)⁻¹ * v * (h * k)⁻¹⁻¹), V.mul_mem m3 m1, ?_, ?_⟩
      · rw [A _ m3 _ m1, I _ (H.inv_mem (H.pow_mem hk (j + 1))) _ m2, I _ (H.inv_mem hkH) v hv, ev, c0 _ (H.inv_mem hh) _ (H.pow_mem hk j), add_zero]
      · rw [pow_succ, w, pow_succ h, pow_succ k]; group
  obtain ⟨v, hv, ev, w⟩ := st l
  rw [w, A _ (V.mul_mem (ex h hh) (ex k hk)) v hv, A _ (ex h hh) _ (ex k hk), ev, add_zero]
theorem nf_ext {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {V H : Subgroup P} (hVH : V ≤ H) {l : ℕ} (hl : ¬ p ∣ l) (ex : ∀ h ∈ H, h ^ l ∈ V)
    (ab : ∀ h ∈ H, ∀ k ∈ H, h * k * h⁻¹ * k⁻¹ ∈ V) {E : V → ℤ_[p]} (hE : E ∈ HomClassModule p) (inv : ∀ h ∈ H, ∀ d d' : V, d'.1 = h * d * h⁻¹ → E d' = E d) :
    ∃ E₁ ∈ HomClassModule (P := H) p, ∀ d : V, E₁ ⟨d, hVH d.2⟩ = E d := by
  classical
  obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 hE
  have l0 : (l : ℤ_[p]) ≠ 0 := by
    have : l ≠ 0 := by rintro rfl; exact hl (dvd_zero p)
    exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], u * (l : ℤ_[p]) = 1 := by
    have : IsUnit (l : ℤ_[p]) := PadicInt.isUnit_iff.2 (by
      by_contra c
      exact hl ((PadicInt.norm_int_lt_one_iff_dvd (p := p) l).1 (lt_of_le_of_ne (PadicInt.norm_le_one _) (by simpa using c)) |> Int.natCast_dvd_natCast.1))
    exact ⟨_, this.val_inv_mul⟩
  let e : P → ℤ_[p] := fun x => if hx : x ∈ V then E ⟨x, hx⟩ else 0
  have ee : ∀ x (hx : x ∈ V), e x = E ⟨x, hx⟩ := fun x hx => dif_pos hx
  have nV : ∀ g ∈ H, ∀ x ∈ V, g * x * g⁻¹ ∈ V := fun g hg x hx => by simpa using V.mul_mem (ab g hg x (hVH hx)) hx
  have A : ∀ x ∈ V, ∀ y ∈ V, e (x * y) = e x + e y := fun x hx y hy => by rw [ee _ (V.mul_mem hx hy), ee x hx, ee y hy]; exact aE ⟨x, hx⟩ ⟨y, hy⟩
  have I : ∀ h ∈ H, ∀ x ∈ V, e (h * x * h⁻¹) = e x := fun h hh x hx => by rw [ee _ (nV h hh x hx), ee x hx]; exact inv h hh ⟨x, hx⟩ ⟨_, nV h hh x hx⟩ rfl
  refine ⟨fun h => u * E ⟨h.1 ^ l, ex h.1 h.2⟩, mem_homClassModule_iff.2 ⟨continuous_const.mul (cE.comp ((continuous_subtype_val.pow l).subtype_mk _)), fun a b => ?_⟩, fun d => ?_⟩
  · have := invariant_class_mul_pow_eq_add l0 ex ab hVH A I a.2 b.2
    rw [ee _ (ex _ (H.mul_mem a.2 b.2)), ee _ (ex _ a.2), ee _ (ex _ b.2)] at this
    show u * E ⟨(a.1 * b.1) ^ l, _⟩ = _
    rw [this]; ring
  · have pw : ∀ j : ℕ, E (d ^ j) = j * E d := fun j => by
      induction j with
      | zero =>
        have := aE 1 1; rw [mul_one] at this
        simp only [pow_zero, Nat.cast_zero, zero_mul]; linear_combination -this
      | succ j ih => rw [pow_succ, aE, ih]; push_cast; ring
    show u * E ⟨d.1 ^ l, _⟩ = E d
    rw [show (⟨d.1 ^ l, ex d.1 (hVH d.2)⟩ : V) = d ^ l from rfl, pw]; linear_combination E d * hu
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
