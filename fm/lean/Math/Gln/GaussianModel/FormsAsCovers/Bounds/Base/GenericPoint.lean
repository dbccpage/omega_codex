import Gln.GaussianModel.FormsAsCovers.Bounds.Base.Divisors
import Gln.GaussianModel.FormsAsCovers.Bounds.Base.ModuleDifference

namespace FormsAsCovers.Bound.Base
open Flat

variable {Λ O : Type} [Ring Λ] [Ring O] {𝔹 : Band Λ} {j : Λ →+* O} {b : ℕ} {v w : ℕ → Λ → ℝ} {s t : ℝ}

theorem IsFlat.smul {y : O} {u} (h : IsFlat y b u) (pos : 0 ≤ s) : IsFlat y b fun x => s * u x :=
  ⟨⟨by simp [h.one], fun _ _ => mul_le_mul_of_nonneg_left (h.left ..) pos, fun _ _ => mul_le_mul_of_nonneg_left (h.right ..) pos,
    fun _ _ _ => by simpa only [mul_add] using mul_le_mul_of_nonneg_left (h.frobenius ..) pos⟩, h.two, fun d => by rw [h.congr d], by rw [h.flat]; ring⟩

theorem isCorank (p : 𝔹.IsGeneric b v) : IsCorank (v b) where
  one := p.eq (· b 1) (fun _ => 0) fun _ W d => by simp [d.weight_eq]
  left x y := p.le (· b x) (· b (x * y)) fun _ W d => by simpa only [d.weight_eq] using W.corank_mono (dvd_mul_right ..)
  right x y := p.le (· b y) (· b (x * y)) fun _ W d => by simpa only [d.weight_eq] using W.corank_le_mul ..
  frobenius x y z := p.le (fun v => v b (x * y * z) + v b y) (fun v => v b (x * y) + v b (y * z)) fun _ W d => by
    simpa only [d.weight_eq] using W.frobenius ..

theorem top_eq (p : 𝔹.IsGeneric b v) {a g} (m : g ∈ 𝔹.G) (h : a ∣ 𝔹.y * g) : v 1 a = v b a := by
  have hi := p.le (· b a) (fun v => v 1 a + v b g) fun _ W d => by
    have := W.shrink (W.act 𝔹.y) (S := W.im a) (T := W.im 𝔹.y ⊔ W.im a) le_top ((W.im_mul ..).ge.trans (W.im_le h)) (by rw [Submodule.map_top, sup_comm])
    simp only [d.weight_eq]
    rw [Band.weight, pow_one, Mod.top, Mod.corank, Mod.corank]; linarith [W.dim_top]
  refine (p.le (· 1 a) (· b a) fun _ W d => ?_).antisymm (by simpa [p.generic g m] using hi)
  simpa only [d.weight_eq] using! W.top_le _ a

namespace Localises
variable (l : Localises 𝔹.G j) (loc : IsLocal (j 𝔹.y))
include l

theorem exists_flat (two : 2 ≤ b) (p : 𝔹.IsGeneric b v) : ∃ u, IsFlat (j 𝔹.y) b u ∧ ∀ {x g a}, g ∈ 𝔹.G → x * j g = j a → u x = v b a := by
  obtain ⟨u, h, e⟩ := l.exists_extend (isCorank p) p.generic
  have key {x g a} (m : g ∈ 𝔹.G) (k : x * j g = j a) : u x = v b a := by rw [← e, ← k, h.mul_unit _ (l.unit g m)]
  have mod (a c) := p.eq (· b (a + 𝔹.y ^ b * c)) (· b a) fun _ W d => by simp only [d.weight_eq, Mod.corank]; rw [map_add, map_mul, d.zero, zero_mul, add_zero]
  refine ⟨u, ⟨h, two, fun {x z} ⟨q, k⟩ => ?_, ?_⟩, key⟩
  · obtain ⟨g, m, a, ea⟩ := l.surj z
    obtain ⟨g', m', c, ec⟩ := l.surj (q * j g)
    rw [key (x := z) (a := a * g') (mul_mem m m') (by simp [← ea, mul_assoc]), ← mod _ c]
    exact key (mul_mem m m') (by simp [← ea, ← ec, eq_add_of_sub_eq' k, add_mul, mul_assoc])
  · rw [← map_pow, e, e, ← top_eq p (one_mem _) (dvd_mul_right 𝔹.y 1), p.eq (· 1 𝔹.y) (· 1 0) fun _ W _ => by
      exact (Mod.top_of_dvd (W := W) (dvd_pow_self 𝔹.y one_ne_zero)).trans (by simp), ← p.flat]
    simpa using mod 0 1

include loc

theorem isFirm : 𝔹.IsFirm := fun b two v w p q e le a => by
  obtain ⟨⟨u, h, eu⟩, u', h', eu'⟩ := And.intro (l.exists_flat two p) (l.exists_flat two q)
  have one (a) : j a * j 1 = j a := by simp
  rw [← eu (one_mem _) (one _), ← eu' (one_mem _) (one _)] at e ⊢
  refine loc.le_of_isFlat_of_le h h' (by simpa using e) (fun x => ?_) _
  obtain ⟨g, m, a, k⟩ := l.surj x
  rw [eu m k, eu' m k]; exact le a

theorem gap_le (two : 2 ≤ b) (p : 𝔹.IsGeneric b v) (q : 𝔹.IsGeneric b w) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (le : ∀ e, s * v 1 e ≤ t * w 1 e) (a m c) :
    s * gap (v b) a m c ≤ t * gap (w b) a m c := by
  obtain ⟨⟨u, h, eu⟩, u', h', eu'⟩ := And.intro (l.exists_flat two p) (l.exists_flat two q)
  have one (a) : j a * j 1 = j a := by simp
  have := loc.defect_le (h.smul s0) (h'.smul t0) (fun x ⟨z, e⟩ => ?_) (j a) (j m) (j c)
  · simp only [← map_mul, Pi.sub_apply, eu (one_mem _) (one _), eu' (one_mem _) (one _)] at this
    simp only [gap]; linarith
  obtain ⟨g, m, a, ea⟩ := l.surj x
  obtain ⟨g', m', c, ec⟩ := l.ore m z
  obtain ⟨g'', m'', k⟩ := l.ker (a := 𝔹.y * g') (c := a * c) (by simp [e, ← ea, mul_assoc, ec])
  have d : a ∣ 𝔹.y * (g' * g'') := ⟨c * g'', by simpa only [mul_assoc] using k⟩
  rw [eu m ea, eu' m ea, ← top_eq p (mul_mem m' m'') d, ← top_eq q (mul_mem m' m'') d]; exact le a

variable [Algebra ℚ Λ] (sp : Hall.HasSpectators Λ) (finite : 𝔹.Z ⊆ {𝔹.y}) (two : 2 ≤ b) (p : 𝔹.IsGeneric b v) (q : 𝔹.IsGeneric b w) (s0 : 0 ≤ s) (t0 : 0 ≤ t)
include sp finite two p q s0 t0

theorem isGeneric_sub (le : ∀ e, s * v 1 e ≤ t * w 1 e) : 𝔹.IsGeneric b (t • w - s • v) := by
  obtain ⟨V, W, z, e⟩ := exists_sub sp p q (l.gap_le loc two p q s0 t0 le)
  refine ⟨subset_closure ⟨V, W, ⟨fun x m => ⟨b, ?_⟩, z⟩, e⟩, fun g m => by simp [p.generic g m, q.generic g m], ?_⟩
  · rwa [show x = 𝔹.y from finite m, ← map_pow]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p.flat, q.flat]; ring

theorem below (le : ∀ e, s * v 1 e ≤ t * w 1 e) : 𝔹.Below b 0 (s • v) (t • w) := fun f k => by
  simpa using (k _ (l.isGeneric_sub loc sp finite two p q s0 t0 le)).1

end Localises
end FormsAsCovers.Bound.Base
