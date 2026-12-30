import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open ComplexOrder Module
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

variable (V) in
@[ext] structure Graded where
  G : ℤ → Submodule ℂ V
  B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  L : End ℂ V
  mem {n v} : v ∈ G n → L v ∈ G (n - 2)
  skew (a b) : B (L a) b = -B a (L b)
  symm {n a} (b) : a ∈ G n → starRingEnd ℂ (B a b) = (-1) ^ n * B b a
  nondeg {n v} : v ∈ G n → (∀ w ∈ G (-n), B w v = 0) → v = 0

namespace Graded
variable (Y : Graded V) {a b v : V} {n m : ℤ} {k : ℕ}

def Q (k : ℕ) (a : V) : ℂ := Y.B a ((Y.L ^ k) a)

def prim (k : ℕ) : Submodule ℂ V := Y.G k ⊓ LinearMap.ker (Y.L ^ (k + 1))

theorem mem_prim : v ∈ Y.prim k ↔ v ∈ Y.G k ∧ (Y.L ^ (k + 1)) v = 0 := .rfl

def Hard : Prop := ∀ k : ℕ, ∀ v ∈ Y.G k, (Y.L ^ k) v = 0 → v = 0

def Semi : Prop := ∀ k, ∀ v ∈ Y.prim k, 0 ≤ Y.Q k v

structure Hodge : Prop where
  hard : Y.Hard
  semi : Y.Semi

theorem pow_L (k : ℕ) (v) : (Y.L ^ k) (Y.L v) = (Y.L ^ (k + 1)) v := rfl

theorem L_pow (k : ℕ) (v) : Y.L ((Y.L ^ k) v) = (Y.L ^ (k + 1)) v := by rw [pow_succ']; rfl

theorem pow_skew (k : ℕ) (a b) : Y.B ((Y.L ^ k) a) b = (-1) ^ k * Y.B a ((Y.L ^ k) b) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [← pow_L, ih, Y.skew, L_pow]; ring

theorem Q_smul (k) (r : ℝ) (a) : Y.Q k ((r : ℂ) • a) = r ^ 2 * Y.Q k a := by simp [Q, -Complex.coe_smul]; ring

@[fun_prop] theorem continuous_Q (k) : Continuous (Y.Q k) := by
  let e := finBasis ℂ V
  have this (a : V) : Y.Q k a = ∑ i, starRingEnd ℂ (e.coord i a) * (Y.B (e i) ∘ₗ Y.L ^ k) a := by
    simpa [Q, -Basis.sum_repr] using congr(Y.B $(e.sum_repr a) ((Y.L ^ k) a)).symm
  exact (continuous_finsetSum _ fun i _ => (Complex.continuous_conj.comp (LinearMap.continuous_of_finiteDimensional _)).mul
    (LinearMap.continuous_of_finiteDimensional _)).congr fun a => (this a).symm

theorem finrank_le (n) : finrank ℂ (Y.G (-n)) ≤ finrank ℂ (Y.G n) := by
  let e := finBasis ℂ (Y.G n)
  refine (LinearMap.finrank_le_finrank_of_injective (f := .pi fun i => Y.B (e i) ∘ₗ (Y.G (-n)).subtype) ?_).trans (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v h => Subtype.ext (Y.nondeg v.2 fun w m => ?_)
  have h (i) : Y.B (e i) v = 0 := congrFun h i
  simpa [h, -Basis.sum_repr] using congr(Y.B ($(e.sum_repr ⟨w, by simpa using m⟩) : Y.G n) v).symm

variable {Y}

theorem cast (h : v ∈ Y.G n) (e : n = m := by omega) : v ∈ Y.G m := e ▸ h

theorem pow_mem (h : v ∈ Y.G n) (k : ℕ) (e : n - 2 * k = m := by omega) : (Y.L ^ k) v ∈ Y.G m := by
  induction k generalizing v n with
  | zero => exact cast h
  | succ k ih => exact ih (Y.mem h) (by omega)

theorem Hard.exists_inv (h : Y.Hard) (k : ℕ) : ∃ S : End ℂ V, ∀ v ∈ Y.G (-k), S v ∈ Y.G k ∧ (Y.L ^ k) (S v) = v := by
  let f : Y.G k →ₗ[ℂ] Y.G (-k) := (Y.L ^ k).restrict fun _ m => pow_mem m k
  have inj : Function.Injective f := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (h k v v.2 (congrArg Subtype.val e))
  let e := f.linearEquivOfInjective inj ((f.finrank_le_finrank_of_injective inj).antisymm (Y.finrank_le _))
  obtain ⟨S, p⟩ := ((Y.G k).subtype ∘ₗ e.symm.toLinearMap).exists_extend
  refine ⟨S, fun v m => ?_⟩
  rw [show S v = e.symm ⟨v, m⟩ from congr($p ⟨v, m⟩)]
  exact ⟨Subtype.prop _, congrArg Subtype.val (e.apply_symm_apply ⟨v, m⟩)⟩

theorem Hard.eq_zero (h : Y.Hard) (le : ∀ v ∈ Y.prim k, 0 ≤ Y.Q k v) (p : v ∈ Y.prim k) (z : Y.Q k v = 0) : v = 0 := by
  have orth {w} (m : w ∈ Y.prim k) : Y.B w ((Y.L ^ k) v) = 0 := by
    have s : Y.B v ((Y.L ^ k) w) = starRingEnd ℂ (Y.B w ((Y.L ^ k) v)) := by simp [Y.symm _ m.1, pow_skew, ← mul_assoc, ← mul_pow]
    generalize e : Y.B w ((Y.L ^ k) v) = c at s
    by_contra ne
    have ne' : starRingEnd ℂ c ≠ 0 := by simpa
    have key (t : ℝ) : 0 ≤ Y.Q k w + 2 * t := by
      convert le _ (add_mem m (Submodule.smul_mem _ (t / c) p)) using 1
      unfold Q at z ⊢; simp [z, s, e]; field_simp; ring
    have := (key (-(Y.Q k w).re / 2 - 1)).1
    simp at this; linarith
  obtain ⟨S, inv⟩ := h.exists_inv (k + 1 + 1)
  refine h k v p.1 (Y.nondeg (pow_mem (m := -k) p.1 k) fun x m => ?_)
  obtain ⟨a, b⟩ := inv _ (pow_mem m (k + 1))
  simpa [Y.skew, L_pow, (Y.mem_prim.1 p).2] using orth (Y.mem_prim.2 ⟨sub_mem (cast m) (cast (Y.mem a)), by simp [pow_L, b]⟩)

theorem Hodge.pos (h : Y.Hodge) (p : v ∈ Y.prim k) (ne : v ≠ 0) : 0 < Y.Q k v := (h.semi k v p).lt_of_ne' (mt (h.hard.eq_zero (h.semi k) p) ne)

variable (Y) in
def slope (k : ℕ) (a b : V) : ℂ := 2 * (k + 1) * Y.Q (k + 1) b + k * Y.Q (k - 1) a

theorem Hodge.slope_pos (h : Y.Hodge) (m : a ∈ Y.G (k - 1)) (p : b ∈ Y.prim (k + 1)) (e : (Y.L ^ (k + 1)) b = (Y.L ^ k) a) (ne : a ≠ 0) :
    0 < Y.slope k a b := by
  obtain _ | k := k
  · simpa [slope] using h.pos p fun z => ne (by simpa [z] using e.symm)
  obtain ⟨c, rfl⟩ : ∃ c, a = c + Y.L b := ⟨_, (sub_add_cancel ..).symm⟩
  have z : (Y.L ^ (k + 1)) c = 0 := by simpa [pow_L] using e
  have q : c ∈ Y.prim k := ⟨by simpa using sub_mem (cast (m := k) m) (cast (Y.mem p.1)), z⟩
  rw [show Y.slope _ _ _ = (k + 3) * Y.Q (k + 1 + 1) b + (k + 1) * Y.Q k c by
    have : Y.B c ((Y.L ^ (k + 1)) b) = 0 := by simpa [z] using Y.pow_skew (k + 1) c b
    simp [slope, Q, Y.skew, pow_L, L_pow, z, this]; ring]
  by_cases b0 : b = 0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (h.semi _ _ p)) (mul_pos (by positivity) (h.pos q (by simpa [b0] using ne)))
  · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (h.pos p b0)) (mul_nonneg (by positivity) (h.semi _ _ q))

end Graded

structure Fibration (X : Graded W) (Y : Graded V) where
  p : W →ₗ[ℂ] V
  i : V →ₗ[ℂ] W
  p_mem {n w} : w ∈ X.G n → p w ∈ Y.G (n - 1)
  i_mem {n a} : a ∈ Y.G n → i a ∈ X.G (n - 1)
  p_L (w) : p (X.L w) = Y.L (p w)
  L_i (a) : X.L (i a) = i (Y.L a)
  p_i (a) : p (i a) = 0
  left (a w) : X.B (i a) w = -Y.B a (p w)
  right (w a) : X.B w (i a) = Y.B (p w) a
  inj {a} : i a = 0 → a = 0
  exact {n w} : w ∈ X.G n → p w = 0 → ∃ a ∈ Y.G (n + 1), i a = w

namespace Fibration
open Graded
variable {X : Graded W} {Y : Graded V} (F : Fibration X Y) {k : ℕ} {w : W}

theorem p_pow (k : ℕ) (w) : F.p ((X.L ^ k) w) = (Y.L ^ k) (F.p w) := by induction k <;> simp [← L_pow, F.p_L, *]

theorem pow_i (k : ℕ) (a) : (X.L ^ k) (F.i a) = F.i ((Y.L ^ k) a) := by induction k <;> simp [← L_pow, F.L_i, *]

@[simps G B] def tilt (ζ : ℝ) : Graded W := { X with
  L := X.L + (ζ : ℂ) • F.i ∘ₗ F.p
  mem := fun m => add_mem (X.mem m) (Submodule.smul_mem _ _ (Graded.cast (F.i_mem (F.p_mem m))))
  skew := by simp [X.skew, F.left, F.right, add_comm, -Complex.coe_smul] }

theorem tilt_L (ζ w) : (F.tilt ζ).L w = X.L w + (ζ : ℂ) • F.i (F.p w) := rfl

@[simps p i] def tilted (ζ : ℝ) : Fibration (F.tilt ζ) Y := { F with
  p_L := by simp [tilt_L, F.p_L, F.p_i]
  L_i := by simp [tilt_L, F.L_i, F.p_i] }

theorem tilt_zero : F.tilt 0 = X := by ext <;> simp [tilt_L]

theorem tilt_pow (ζ : ℝ) (k : ℕ) (w) : ((F.tilt ζ).L ^ k) w = (X.L ^ k) w + (k * ζ : ℂ) • F.i ((Y.L ^ (k - 1)) (F.p w)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← L_pow, ih, tilt_L]
    cases k
    · simp
    simp [F.p_i, F.L_i, L_pow, F.p_pow, -Complex.coe_smul]; module

theorem eq_zero (h : Y.Hard) (m : w ∈ X.prim k) (z : F.p w = 0) : w = 0 := by
  obtain ⟨a, p, rfl⟩ := F.exact m.1 z
  rw [h (k + 1) a p (F.inj (F.pow_i .. ▸ m.2)), map_zero]

variable {S : End ℂ V} (inv : ∀ v ∈ Y.G (-(k + 1 : ℕ)), S v ∈ Y.G (k + 1 : ℕ) ∧ (Y.L ^ (k + 1)) (S v) = v)
section
include inv

theorem exists_tilt (m : w ∈ X.prim k) (ζ : ℝ) :
    ∃ w' ∈ (F.tilt ζ).prim k, F.p w' = F.p w ∧ (F.tilt ζ).Q k w' = X.Q k w + ζ * Y.slope k (F.p w) (S ((Y.L ^ k) (F.p w))) := by
  obtain ⟨p, e⟩ := inv _ (pow_mem (F.p_mem m.1) k)
  generalize S _ = b at p e
  refine ⟨w - ((k + 1) * ζ : ℂ) • F.i b, (mem_prim _).2 ⟨sub_mem m.1 (Submodule.smul_mem _ _ (Graded.cast (Y := X) (F.i_mem p))), ?_⟩, by simp [F.p_i], ?_⟩
  · simp [tilt_pow, F.p_i, F.pow_i, e, (X.mem_prim.1 m).2]
  have : Y.B (F.p w) ((Y.L ^ k) b) = -Y.B b ((Y.L ^ k) (F.p w)) := mul_left_cancel₀ (a := (-1) ^ k) (by simp) (by
    rw [← pow_skew, ← e, pow_skew]; ring)
  simp [Q, Graded.slope, tilt_pow, F.p_i, F.pow_i, F.left, F.right, F.p_pow, this, e]; ring

theorem slope_pos (h : Y.Hodge) (m : w ∈ X.prim k) (ne : w ≠ 0) : 0 < Y.slope k (F.p w) (S ((Y.L ^ k) (F.p w))) := by
  obtain ⟨p, e⟩ := inv _ (pow_mem (F.p_mem m.1) k)
  exact h.slope_pos (F.p_mem m.1) (Y.mem_prim.2 ⟨p, by rw [← L_pow, e, L_pow, ← F.p_pow, (X.mem_prim.1 m).2, map_zero]⟩) e (mt (F.eq_zero h.hard m) ne)

theorem tilt_nonneg {ζ : ℝ} (h : ∀ w ∈ X.prim k, w ≠ 0 → 0 ≤ X.Q k w + ζ * Y.slope k (F.p w) (S ((Y.L ^ k) (F.p w)))) (w) (m : w ∈ (F.tilt ζ).prim k) :
    0 ≤ (F.tilt ζ).Q k w := by
  obtain ⟨v, p, e, f⟩ := (F.tilted ζ).exists_tilt inv m (-ζ)
  rw [show (F.tilted ζ).tilt (-ζ) = X by ext <;> simp [tilt_L]] at p f
  rw [show (F.tilt ζ).Q k w = X.Q k v + ζ * Y.slope k (F.p v) (S ((Y.L ^ k) (F.p v))) by rw [f, ← e]; simp]
  by_cases z : v = 0
  exacts [by simp [z, Q, Graded.slope], h v p z]

end

theorem semi_tilt (h : Y.Hodge) (s : X.Semi) {ζ : ℝ} (le : 0 ≤ ζ) : (F.tilt ζ).Semi := fun k =>
  let ⟨_, inv⟩ := h.hard.exists_inv (k + 1)
  F.tilt_nonneg inv fun w m ne => add_nonneg (s k w m) (mul_nonneg (by simpa) (F.slope_pos inv h m ne).le)

theorem hodge (h : Y.Hodge) (hard : ∀ ζ ≥ 0, (F.tilt ζ).Hard) : X.Hodge := by
  refine ⟨F.tilt_zero ▸ hard 0 le_rfl, fun k w m => ?_⟩
  by_cases ne : w = 0
  · simp [ne, Q]
  obtain ⟨S, inv⟩ := h.hard.exists_inv (k + 1)
  let f (w) := (X.Q k w).re
  let g (w) := (Y.slope k (F.p w) (S ((Y.L ^ k) (F.p w)))).re
  have ef {w} (m : w ∈ X.prim k) : X.Q k w = f w := (Complex.conj_eq_iff_re.1 (by simp [Q, X.symm _ m.1, pow_skew, ← mul_assoc, ← mul_pow])).symm
  have pos {w} (m : w ∈ X.prim k) (ne : w ≠ 0) : 0 < g w := (F.slope_pos inv h m ne).1
  have eg {w} (m : w ∈ X.prim k) (ne : w ≠ 0) : _ = (g w : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (F.slope_pos inv h m ne).le
  have unit {w} (m : w ∈ X.prim k) (ne : w ≠ 0) : ∃ v ∈ Metric.sphere 0 1 ∩ X.prim k, f v / g v = f w / g w := by
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ⟨by simp [norm_smul, ne], Submodule.smul_mem _ _ m⟩, .trans ?_ (mul_div_mul_left _ _ (c := ‖w‖⁻¹ ^ 2) (by simpa))⟩
    simp only [f, g, ← Complex.re_ofReal_mul, Graded.slope, map_smul, Q_smul]; congr 2 <;> push_cast <;> ring
  have nz {v : W} (m : v ∈ Metric.sphere 0 1) : v ≠ 0 := by rintro rfl; simp at m
  have := FiniteDimensional.proper ℂ W
  obtain ⟨v, ⟨p, q⟩, min⟩ := ((isCompact_sphere 0 1).inter_right (X.prim k).closed_of_finiteDimensional).exists_isMinOn (f := fun v => f v / g v)
    ((unit m ne).imp fun _ => And.left) <| by
      have := F.p.continuous_of_finiteDimensional
      have := S.continuous_of_finiteDimensional
      have := (Y.L ^ k).continuous_of_finiteDimensional
      exact .div (by fun_prop) (by unfold g Graded.slope; fun_prop) fun v m => (pos m.2 (nz m.1)).ne'
  have le {w} (m : w ∈ X.prim k) (ne : w ≠ 0) : f v / g v * g w ≤ f w :=
    let ⟨_, a, b⟩ := unit m ne; (le_div_iff₀ (pos m ne)).1 (b ▸ min a)
  rw [ef m, Complex.zero_le_real]
  refine le_trans (mul_nonneg (not_lt.1 fun lt => nz p ?_) (pos m ne).le) (le m ne)
  obtain ⟨v', a, b, c⟩ := F.exists_tilt inv q (-(f v / g v))
  refine F.eq_zero h.hard q ?_
  rw [← b, (hard _ (by linarith)).eq_zero (F.tilt_nonneg inv fun w m ne => ?_) a ?_, map_zero]
  · rw [c, ef q, eg q (nz p)]; simp [(pos q (nz p)).ne']
  · rw [ef m, eg m ne]; norm_cast; linarith [le m ne]

end Fibration
end ArthurParameters.Soergel
