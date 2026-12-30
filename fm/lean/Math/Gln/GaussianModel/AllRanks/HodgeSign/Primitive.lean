import Gln.GaussianModel.AllRanks.HodgeSign.StandardDivisors

namespace Grand.HodgeSignConclusion.Frame

open Limit Filter

variable {n w : ℕ} [HasField n] {P ι : Type} [Setting n P] (F : Frame P) {X ζ : Class P}

def Exact (R : ι → ℝ) (T : ℕ) (y : ι → P → ℝ) : Prop := Thin R (fun i => {p | z p = 0} ∩ F.tube T R i) 0 fun i p => y i p - F.x p

def Local (R : ι → ℝ) (k : ℕ) (X : Class P) : Prop := ∀ T, ∃ T' E E₁ E₂, ∃ J : ι → ℝ,
  Near (F.standard 1 R) E ∧ Near (F.standard 1 R) E₁ ∧ Near (F.standard 1 R) E₂ ∧ Bounded R J ∧ Thin R all (F.reach T' R) E ∧
  (∀ i p, F.reach T R i p ≤ E i p) ∧ (∀ i p, |E₁ i p| ≤ J i * E i p) ∧ (∀ i p, |E₂ i p| ≤ J i * E i p) ∧
  ∀ D y, ∀ J : ι → ℝ, Mild R D → Mild R y → Bounded R J → (∀ i p, |D i p| ≤ J i * E i p) → F.Exact R T' y → Negligible R fun i =>
    cls (D i) * X - cls (z : P → ℝ) * (((cls fun p => D i p * E₁ i p / E i p) + Complex.I • cls fun p => D i p * E₂ i p / E i p) * cls (y i) ^ k)

def Serves (w : ℕ) (X : Class P) (x : P → ℝ) : Prop := ∃ a v, Reg (F.standard 1 nat) a ∧ (F.null nat).Mem v ∧
  ((F.tubular 1 nat).Mem fun i p => a i p - x p - v i p) ∧ ∀ᶠ T in atTop, ∀ᶠ H₀ in large (F.std 1 T nat), StandardDivisorBound z w H₀ (F.std 1 T nat) fun i => cls (a i) * X

def Rest (w : ℕ) (X : Class P) : Prop := ∀ᶠ H₀ in large (F.standard 1 nat), ∀ T r v, Near (F.std 1 T nat) r → (F.Tub 1 T nat fun i p => max (r i p) 0) →
  (F.null nat).Mem v → (Thin nat (F.both 1 nat) (fun _ => z) fun i p => r i p - v i p) → StandardDivisorBound z w H₀ (F.std 1 T nat) fun i => cls (r i) * X

variable {F}

theorem rest_first (h : ∀ u, Mild nat u → Thin nat (F.tube 1 nat) (fun _ => z) u → Negligible nat fun i => cls (u i) * F.ξ) : F.Rest 0 F.ξ :=
  .of_forall fun _ _ _ _ r _ v t => .of_negligible <| ((h _ (r.1.sub v.1) (t.mono fun _ => Set.subset_union_left)).add v.2.2).congr fun i => by
    rw [cl_sub (r.1.tame i) (v.1.tame i)]; ring

theorem rest_second (h : Lives nat (fun i => mirror ⁻¹' F.tube 1 nat i) fun _ => ζ) (pζ : Poly (F.standard 1 nat) (frank n) fun _ => ζ) : F.Rest 3 ζ := by
  refine Eventually.mono pζ fun H₀ pζ T r v ⟨mr, r', hr, e⟩ up hv t => ?_
  have t' : Thin nat _ _ r' := (((t.mono fun _ => Set.subset_union_right).add (hv.2.1.on.trans (Thin.refl.add (F.thin_z' 1 nat)))).sub e.of_zero.on).congr
  obtain ⟨J, bJ, J1, tJ⟩ := t'.excess' fun _ => z_nonneg
  have h0 (i) (p : P) := mul_nonneg (zero_le_one.trans (J1 i)) (z_nonneg p)
  have rD := (stable_reg thin_le_std).clip hr (reg_z.smul bJ) h0 (tubular_const_z.smul bJ) ((up.add e.abs.of_zero.on).le fun i p _ => by clear * -; grind)
  refine ((StandardDivisorBound.vertical reg_z z_nonneg rD bJ J1 (fun i p => abs_clip_le (h0 i p)) pζ).add (.of_negligible
    (h (mr.sub rD.mild) (e.on.add (tJ.le fun i p _ => (abs_sub_clamp (h0 i p)).le)).congr))).congr fun i => ?_
  rw [cl_sub (mr.tame i) (rD.mild.tame i)]; ring

theorem step (exact : ∀ᶠ T₀ in atTop, ∀ T, ∃ y, Reg (F.std 1 T₀ nat) y ∧ F.Exact nat T y) (loc : F.Local nat (frank n - 1) X) (sa : F.Serves w X F.x)
    (sb : F.Serves w X fun p => F.x (mirror p)) (rest : F.Rest w X) : ∀ᶠ T₀ in atTop, ∀ T, ∀ᶠ T' in atTop, ∀ᶠ H₀ in large (F.std 1 T₀ nat),
    ∀ H, Std (F.std 1 T nat) H → StandardDivisorBound z w H₀ (F.std 1 T' nat) fun i => cls (H i) * X := by
  obtain ⟨a, va, ra, na, ta, ca⟩ := sa
  obtain ⟨b, vb, rb, nb, tb, cb⟩ := sb
  filter_upwards [exact, reg_out ra, reg_out rb, ta.out, tb.out, ca, cb, large_out rest] with T₀ exact ra rb ta tb ca cb rest T
  obtain ⟨T₂, E, E₁, E₂, K, nE, n₁, n₂, bK, tE, lE, l₁, l₂, loc⟩ := loc (max T T₀)
  obtain ⟨y, ry, ey⟩ := exact T₂
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop T₀, eventually_ge_atTop T₂, near_out nE, near_out n₁, near_out n₂] with T' l l₀ l' nE n₁ n₂
  filter_upwards [ca, cb, rest, Poly.prod fun _ : Fin (frank n - 1) => ry] with H₀ ca cb rest py H s
  obtain ⟨c, c', v₀, bc, bc', nv₀, tH⟩ := s.3
  have nv₁ := (nv₀.sub (na.smul bc)).sub (nb.smul bc')
  obtain ⟨J, bJ, -, tJ⟩ := nv₁.2.1.excess fun _ => z'_nonneg
  obtain ⟨u, v, ru, nv, t, up, eu⟩ : ∃ u v, Reg (F.std 1 T' nat) u ∧ (F.null nat).Mem v ∧ (F.Tub 1 (max T T₀) nat fun i p => u i p - v i p) ∧
      (F.Tub 1 T' nat fun i p => max (v i p) 0) ∧ ∀ i, cls (u i) = cls (H i) - (c i : ℂ) • cls (a i) - (c' i : ℂ) • cls (b i) - (J i : ℂ) • cls (z' : P → ℝ) := by
    have r₁ := reg_mono (std_mono l₀) (ra.smul bc)
    have r₂ := reg_mono (std_mono l₀) (rb.smul bc')
    have r₀ := reg_mono (std_mono l) s.reg
    have r₃ : Reg (F.std 1 T' nat) _ := reg_z'.smul bJ
    refine ⟨_, _, ((r₀.sub r₁).sub r₂).sub r₃, nv₁.sub (null_z'.smul bJ),
      (((tubularBound_mono tH le_sup_left).sub ((tubularBound_mono ta le_sup_right).smul bc)).sub ((tubularBound_mono tb le_sup_right).smul bc')).congr,
      (tJ.on.trans tubular_const_z).le fun i p _ => by rw [abs_of_nonneg (le_max_right _ _)]; gcongr; exact le_abs_self _, fun i => ?_⟩
    rw [cl_sub (((r₀.sub r₁).sub r₂).mild.tame i) (r₃.mild.tame i), cl_sub ((r₀.sub r₁).mild.tame i) (r₂.mild.tame i), cl_sub (r₀.mild.tame i) (r₁.mild.tame i),
      cl_smul (ra.mild.tame i), cl_smul (rb.mild.tame i), cl_smul (tame_of_dominates convex_z'.dominates)]
  have up' : F.Tub 1 T' nat fun i p => max (u i p) 0 := ((tubularBound_mono t (max_le l l₀)).abs.add up).le fun i p _ => by clear * -; grind
  obtain ⟨J', bJ', J1, t'⟩ := t.excess (F.reach_nonneg _ _)
  have E0 (i p) := (F.reach_nonneg _ _ i p).trans (lE i p)
  have h0 (i p) := mul_nonneg (zero_le_one.trans (J1 i)) (E0 i p)
  have tE' : F.Tub 1 T' nat E := tE.on.trans (tubularBound_reach l')
  have nD := (stable_near thin_le_std).clip ru.near (nE.smul bJ') h0 (tE'.smul bJ') up'
  have lab {E'} (h : Near (F.std 1 T' nat) E') (l : ∀ i p, |E' i p| ≤ K i * E i p) := (stable_near thin_le_std).label nD h nE tE' (bJ'.max bK)
    (fun i p => (abs_clip_le (h0 i p)).trans (mul_le_mul_of_nonneg_right le_sup_left (E0 i p))) fun i p => (l i p).trans (mul_le_mul_of_nonneg_right le_sup_right (E0 i p))
  have c₁ := (StandardDivisorBound.tube (z := z) (w := w) ((lab n₁ l₁).poly.add ((lab n₂ l₂).poly.smul (.const Complex.I))) py).add
    (.of_negligible (loc _ y J' nD.1 ry.mild bJ' (fun i p => abs_clip_le (h0 i p)) ey))
  have c₂ := rest T' _ v (ru.near.sub nD) (up'.le fun i p _ => by have := h0 i p; clear * - this; grind [clip]) nv
    ((t'.add ((((tE.smul bJ').min_min nv.2.1).trans (F.thin_min T₂ nat)).smul (.const 2)).on).le fun i p _ => by
      have h := h0 i p
      have := mul_le_mul_of_nonneg_left (lE i p) (zero_le_one.trans (J1 i))
      generalize J' i * E i p = e at *
      generalize J' i * F.reach (max T T₀) nat i p = f at *
      clear * - h this; grind [clip])
  have c₃ := rest T' _ _ (reg_z'.smul (.const (-1))).near (.of_eq_zero fun _ p _ => by simpa using z'_nonneg p) (null_z'.smul (.const (-1))) (.of_eq_zero (by simp))
  refine (((((ca.smul bc).add (cb.smul bc')).mono (std_mono l₀)).add (c₁.add c₂)).add (c₃.smul bJ.neg)).congr fun i => ?_
  rw [cl_sub (ru.mild.tame i) (nD.1.tame i), eu, cl_smul (tame_of_dominates convex_z'.dominates), Fin.prod_const]
  simp only [Algebra.smul_def, Complex.ofReal_neg, map_neg, Complex.ofReal_one, map_one]
  ring

theorem orthogonal (zz : cls (z : P → ℝ) * cls (z : P → ℝ) = 0) (exact : ∀ᶠ T₀ in atTop, ∀ T, ∃ y, Reg (F.std 1 T₀ nat) y ∧ F.Exact nat T y)
    (zξ : cls (z : P → ℝ) * F.ξ = 0) (zζ : cls (z : P → ℝ) * ζ = 0) (pξ : Poly (F.standard 1 nat) (frank n) fun _ => F.ξ) (pζ : Poly (F.standard 1 nat) (frank n) fun _ => ζ)
    (lξ : F.Local nat (frank n - 1) F.ξ) (aξ : F.Serves 0 F.ξ F.x) (bξ : F.Serves 0 F.ξ fun p => F.x (mirror p)) (rξ : F.Rest 0 F.ξ)
    (lζ : F.Local nat (frank n - 1) ζ) (aζ : F.Serves 3 ζ F.x) (bζ : F.Serves 3 ζ fun p => F.x (mirror p)) (rζ : F.Rest 3 ζ)
    (iso : num (F.ξ * star F.ξ) = 0) : num (F.ξ * ζ) = 0 := by
  obtain ⟨T₀, pξ, pζ, a, b⟩ := ((large_out pξ).and ((large_out pζ).and ((step exact lξ aξ bξ rξ).and (step exact lζ aζ bζ rζ)))).exists
  choose f a b using fun T => ((a T).and (b T)).exists
  let t (j : ℕ) : ℕ := j.rec T₀ fun _ => f
  refine orthogonal_of_steps (by have := Setting.two_le P; omega) convex_z z_nonneg zz (fun j => F.std 1 (t j) nat) zξ zζ pξ pζ (fun j => ?_) iso
  filter_upwards [a (t j), b (t j)] with H₀ a b H s using ⟨a H s, b H s⟩

end Grand.HodgeSignConclusion.Frame
