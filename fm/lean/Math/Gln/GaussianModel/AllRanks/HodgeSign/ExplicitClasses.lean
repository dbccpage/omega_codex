import Gln.GaussianModel.AllRanks.HodgeSign.Primitive
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

namespace Grand.HodgeSignConclusion

open Limit Filter

variable {n k S T : ℕ} [HasField n] {P ι : Type} [Setting n P] {R : ι → ℝ} {U : ι → Set P} {e f u v a b : ι → P → ℝ} {𝓢 : Space P R} {X : ι → Class P}

def NearOn (𝓢 : Space P R) (U : ι → Set P) (u : ι → P → ℝ) : Prop := ∃ v, Reg 𝓢 v ∧ Thin R U 0 fun i p => u i p - v i p

theorem poly_term (he : Near 𝓢 e) (s : ∀ i, ∀ p ∉ U i, e i p = 0) {u : Fin k → ι → P → ℝ} (m : ∀ j, Mild R (u j)) (h : ∀ j, NearOn 𝓢 U (u j)) :
    Poly 𝓢 (k + 1) fun i => cls (e i) * ∏ j, cls (u j i) := by
  choose v a b using h
  exact (he.poly.mul (.prod a)).near ((lives_cl he.1 (.of_eq_zero s)).prod m (fun j => (a j).mild) b)

theorem mild_mirror (h : Mild R u) : Mild R fun i p => u i (mirror p) := isSymmetry_mirror.boundedTame h

theorem Lives.reflect (h : Lives R U X) : Lives R (fun i => mirror ⁻¹' U i) fun i => reflect (X i) := fun u m t => by
  simpa [reflect_cls] using (isPullback_reflect P).negligible (h (mild_mirror m) ((t.move majorant_mirror).mono fun i p h => by simpa))

namespace Frame

variable {F : Frame P}

variable (F R S) in
noncomputable def good : Space P R where
  Mem u := ∃ v, Reg (F.standard S R) v ∧ (Thin R (F.tube S R) 0 fun i p => u i p - v i p) ∧ (F.tubular S R).Mem fun i p => u i p - v i p
  zero := ⟨_, Space.zero _, Thin.zero.congr, Space.Mem.congr (Space.zero _)⟩
  add := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.add a', (b.add b').congr, (c.add c').congr⟩
  smul := fun ⟨_, a, b, c⟩ h => ⟨_, a.smul h, (b.smul h).congr, (c.smul h).congr⟩

variable (F R S) in
def Plain (u : ι → P → ℝ) : Prop := ∃ f g, (F.good S R).Mem f ∧ (F.good S R).Mem g ∧ (Thin R (F.tube S R) 0 fun i p => u i p - f i p) ∧
  (F.weak S R).Mem fun i p => f i (mirror p) - g i p

theorem plain_of_near : Near (F.standard S R) u → (F.weak S R).Mem u → F.Plain S R u := fun ⟨_, v, a, b⟩ w =>
  ⟨u, _, ⟨v, a, b.on, .of_forall fun _ => b.of_zero.on⟩, Space.zero _, .of_eq_zero (by simp), (weak_mirror w).congr⟩

theorem Plain.nearOn : F.Plain S R u → NearOn (F.standard S R) (F.tube S R) u := fun ⟨_, _, ⟨v, a, b, _⟩, _, c, _⟩ => ⟨v, a, (b.add c).congr⟩

theorem Plain.nearOn_mirror (h : F.Plain S R u) (A : F.Ample S R) : NearOn (F.standard S R) (fun i => mirror ⁻¹' F.tube S R i) fun i p => u i (mirror p) := by
  obtain ⟨f, g, ⟨v, a, b, c⟩, ⟨w, a', -, c'⟩, d, e⟩ := h
  obtain ⟨y, r, -, -, t⟩ := A.mirror a a' ((e.sub (weak_mirror (tubular_le_weak c))).add (tubular_le_weak c')).congr
  exact ⟨y, r, (t.add ((b.add d).move majorant_mirror)).congr⟩

theorem Ample.near_mirror (A : F.Ample S R) (h : Near (F.standard S R) e) (w : (F.weak S R).Mem e) (s : ∀ i, ∀ p ∉ F.tube S R i, e i p = 0) :
    Near (F.standard S R) fun i p => e i (Limit.mirror p) := by
  obtain ⟨m, v, a, b⟩ := h
  obtain ⟨y, r, -, l, t⟩ := A.mirror a (Space.zero _) (weak_mirror (w.sub (.of_forall fun _ => b.of_zero.on))).congr
  have b' : Thin R all 0 fun i p => e i (Limit.mirror p) - v i (Limit.mirror p) := b.move (f := Limit.mirror) majorant_mirror
  refine ⟨mild_mirror m, y, r, (Thin.union (t.add b'.on).congr (b'.on.of_abs_le (S := fun i => (Limit.mirror ⁻¹' F.tube S R i)ᶜ) fun i p h => ?_)).mono (by simp)⟩
  simpa [s i _ h] using l i p

section

variable {A : ι → Type} [∀ i, Fintype (A i)] {H : (Σ i, A i) → P → ℝ}

theorem std_fibre (s : Std (F.standard S fun a : Σ i, A i => R a.1) H) (hA : Bounded R fun i => (Fintype.card (A i) : ℝ)) :
    Std (F.standard S R) fun i p => ∑ a, H ⟨i, a⟩ p := by
  obtain ⟨T, c, c', v, bc, bc', ⟨mv, tv, nv⟩, t⟩ := s.3.out.exists
  refine ⟨fun i => .sum fun a _ => s.1 _, Thin.fibre hA s.2, std_le (T := T) ⟨_, _, _, bounded_fibre hA bc, bounded_fibre hA bc',
    ⟨mv.fibre hA, Thin.fibre hA tv, (negligible_fibre hA nv).congr fun i => ?_⟩, (Thin.fibre hA t).congr fun i p => ?_⟩⟩
  · rw [cl_sum fun a => mv.tame _, Finset.sum_mul]
  · simp only [Finset.sum_sub_distrib, Finset.sum_mul]

theorem near_fibre (h : Near (F.standard S fun a : Σ i, A i => R a.1) H) (hA : Bounded R fun i => (Fintype.card (A i) : ℝ)) :
    Near (F.standard S R) fun i p => ∑ a, H ⟨i, a⟩ p :=
  let ⟨m, _, ⟨b, _, s, d⟩, e⟩ := h
  ⟨m.fibre hA, _, ⟨Thin.fibre hA b, _, std_fibre s hA, fun _ => .sum fun _ _ => d _⟩, (Thin.fibre (w := 0) hA e).congr (by simp)⟩

theorem poly_fibre {X : (Σ i, A i) → Class P} (h : Poly (F.standard S fun a : Σ i, A i => R a.1) k X) (hA : Bounded R fun i => (Fintype.card (A i) : ℝ)) :
    Poly (F.standard S R) k fun i => ∑ a, X ⟨i, a⟩ := by
  classical
  obtain ⟨H, s, h⟩ := h
  exact ⟨_, std_fibre s hA, fun H' l => Spans.fibre (h (H' ·.1) fun ⟨i, a⟩ => ((l i).add (.sum (s := Finset.univ.erase a) fun b _ => s.1 ⟨i, b⟩)).congr fun p => by simp) hA⟩

end

theorem serves (A : F.Ample 1 nat) {a b v : ℕ → P → ℝ} {ξ' η η' : Class P} {Y : ℕ → Class P} (ra : Reg (F.standard 1 nat) a) (rb : Reg (F.standard 1 nat) b)
    (nv : (F.null nat).Mem v) (ta : (F.tubular 1 nat).Mem fun i p => a i p - F.x p) (tb : (F.tubular 1 nat).Mem fun i p => b i p - F.x (mirror p) - v i p)
    (aξ : Negligible nat fun i => cls (a i) * F.ξ - cls (z : P → ℝ) * η) (bξ : Negligible nat fun i => cls (b i) * F.ξ - cls (z : P → ℝ) * Y i)
    (aξ' : Negligible nat fun i => cls (a i) * ξ' - cls (z : P → ℝ) * η') (bξ' : Negligible nat fun i => cls (b i) * ξ' + cls (z' : P → ℝ) * η')
    (pη : Poly (F.standard 1 nat) (frank n) fun _ => η) (pY : Poly (F.standard 1 nat) (frank n) Y) (pη' : Poly (F.standard 1 nat) (frank n) fun _ => reflect η')
    (lξ : Lives nat (F.tube 1 nat) fun _ => ξ') (lη : Lives nat (F.tube 1 nat) fun _ => η') :
    F.Serves 0 F.ξ F.x ∧ F.Serves 0 F.ξ (fun p => F.x (mirror p)) ∧ F.Serves 3 (reflect ξ') F.x ∧ F.Serves 3 (reflect ξ') fun p => F.x (mirror p) := by
  have key {w X Y} (p : Poly (F.standard 1 nat) (frank n) Y) (e : Negligible nat fun i => X i - cls (z : P → ℝ) * Y i) :
      ∀ᶠ T in atTop, ∀ᶠ H₀ in large (F.std 1 T nat), StandardDivisorBound z w H₀ (F.std 1 T nat) X :=
    (large_out p).mono fun T p => (StandardDivisorBound.fibre (z := z) (w := w) (by have := Setting.two_le P; omega) p).mono fun _ h => (h.add (.of_negligible e)).congr fun i => by ring
  have wa := tubular_le_weak ta
  have wb := (tubular_le_weak tb).add (.of_forall fun _ => weak_of_null nv)
  obtain ⟨a', ra', ta', -, ea⟩ := A.mirror rb ra (((weak_mirror wb).sub wa).congr fun i p => by rw [mirror_twice]; ring)
  obtain ⟨b', rb', tb', -, eb⟩ := A.mirror ra rb ((weak_mirror wa).sub wb).congr
  refine ⟨⟨a, _, ra, Space.zero _, ta.congr, key pη aξ⟩, ⟨b, v, rb, nv, tb, key pY bξ⟩, ⟨a', _, ra', Space.zero _, (ta.add ta').congr, key (pη'.smul (.const (-1))) ?_⟩,
    b', v, rb', nv, (tb.add tb').congr, (large_out pη').mono fun T h => h.mono fun H₀ h => ?_⟩
  · refine (((isPullback_reflect P).negligible bξ').sub (lξ.reflect ((mild_mirror rb.mild).sub ra'.mild) ea)).congr fun i => ?_
    rw [cl_sub ((mild_mirror rb.mild).tame i) (ra'.mild.tame i), map_add, map_mul, map_mul, reflect_z', reflect_cls, neg_one_smul]
    ring
  obtain ⟨J, bJ, J1, l⟩ := F.z'_le 1 nat
  have h0 (i) (p : P) := mul_nonneg (zero_le_one.trans (J1 i)) (z_nonneg p)
  have rD : Reg (F.std 1 T nat) _ := (stable_reg thin_le_std).clip reg_z'.neg (reg_z.smul bJ) h0 (tubular_const_z.smul bJ) (.of_eq_zero fun _ p _ => by simpa using z'_nonneg p)
  have e := lη.reflect (rD.add reg_z').mild (.of_eq_zero fun i p m => by rw [clamp_eq_self_of_abs_le (by simpa [abs_of_nonneg (z'_nonneg p)] using l i p m), neg_add_cancel])
  refine ((StandardDivisorBound.vertical reg_z z_nonneg rD.neg bJ J1 (fun i p => (abs_neg _).trans_le (abs_clip_le (h0 i p))) h).add (.of_negligible
    ((((isPullback_reflect P).negligible aξ').sub (lξ.reflect ((mild_mirror ra.mild).sub rb'.mild) eb)).add e))).congr fun i => ?_
  rw [cl_sub ((mild_mirror ra.mild).tame i) (rb'.mild.tame i), cl_add (rD.mild.tame i) tame_z', cls_neg, map_sub, map_mul, map_mul, reflect_z, reflect_cls]
  ring

end Frame

end Grand.HodgeSignConclusion
