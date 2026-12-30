import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.DegreeBound
import Mathlib.LinearAlgebra.Trace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {n : ℤ} {u : List C.Node} {s : C.Node} {e : Mat u u} {w y : C.AffWeyl}

theorem exists_rank (h : e * e = e) : ∃ n : ℕ, e.trace = n ∧ (n = 0 → e = 0) := by
  have p : IsIdempotentElem e.toLin' := (toLin'_mul ..).symm.trans (congrArg _ h)
  have := (LinearMap.IsIdempotentElem.isProj_range _ p).trace
  exact ⟨_, (trace_toLin'_eq e).symm.trans this, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩

structure Std (w : C.AffWeyl) where
  D : List C.Node
  e : Mat D D
  red : Reduced w D
  proj : IsProj e
  top : e (top D) (top D) = 1
  short (y : C.AffWeyl) : y.length < w.length → Gap e y 1

namespace Std
variable (B B' : Std w)

theorem gap (ne : y ≠ w) : Gap B.e y 1 := by
  by_cases lt : y.length < w.length
  exacts [B.short y lt, .of_ne fun i e => (shorter (e ▸ B.red.le i)).elim ne lt]

theorem gap_zero (y) : Gap B.e y 0 := by
  obtain ne | rfl := ne_or_eq y w
  · exact (B.gap ne).mono
  intro d v m supp _ lt
  have z (i) (ne : i ≠ Soergel.top B.D) : v i = 0 := by_contra fun z => ne ((B.red.endpoint_eq_iff_top i).1 (supp i z))
  have := B.red.length
  have := forms_neg (integral_mem m)
  rw [integral_apply, Fintype.sum_eq_single (Soergel.top B.D) (by simpa)] at this
  exact funext fun i => (eq_or_ne i _).elim (fun e => by simpa [e] using this) (z i)

theorem gap_whisker (l : birkhoff.Low s w) (y) : Gap (wh s B.e) y 0 := by
  by_cases k : birkhoff.Low s y
  · exact (Gap.wh k (B.gap_zero _).mono (B.gap_zero _)).1
  · simpa using (Gap.wh (n := 1) (birkhoff.low_mul.2 k) (B.gap_zero _) (B.gap (by rintro rfl; simp [k] at l))).2

theorem exists_entry {f} (h : Maps B.e e n f) (p : IsProj e) (g : ∀ y, Gap e y 0) (ne : f ≠ 0) (le : n ≤ 0 := by omega) :
    (∃ i, f i (Soergel.top _) ≠ 0) ∧ ∀ m, Gap e w m → m ≤ n := by
  obtain ⟨i, j, ne, k⟩ := h.exists_bound B.proj p ne
  have ep : (H B.D).ep j = w := by_contra fun ne => by have := k _ _ (B.gap ne) (g _); omega
  exact ⟨⟨i, (B.red.endpoint_eq_iff_top j).1 ep ▸ ne⟩, fun m g => by simpa using k _ m (B.gap_zero _) (by rwa [ep])⟩

theorem eq_zero (B' : Std y) {f} (h : Maps B.e B'.e n f) (k : n < 0 ∨ n = 0 ∧ w ≠ y) : f = 0 := by_contra fun ne => by
  have p := (B.exists_entry h B'.proj B'.gap_zero ne).2
  obtain k | k := k
  exacts [k.not_ge (p _ (B'.gap_zero _)), by have := p _ (B'.gap k.2); omega]

theorem scalar {f} (h : Maps B.e B.e 0 f) : ∃ c : ℂ, f = c • B.e := by
  obtain ⟨c, e⟩ := forms_zero (word_forms ((h.deg.hom (d := 0)).mem (one_mem_word _)) (Soergel.top _))
  rw [B.red.mulVec_one h.deg B.red.ep_top_eq] at e
  refine ⟨c, by_contra fun ne => ?_⟩
  have h := h.sub (B.proj.maps.smul c)
  obtain ⟨i, ne⟩ := (B.exists_entry h B.proj B.gap_zero (sub_ne_zero.2 ne)).1
  obtain rfl := (B.red.endpoint_eq_iff_top i).1 ((h.deg.ep ne).trans B.red.ep_top_eq)
  simp [e, B.top] at ne

theorem eq_of_top {f} (h : Maps B.e B.e 0 f) (e : f (Soergel.top _) (Soergel.top _) = 1) : f = B.e := by
  obtain ⟨c, rfl⟩ := B.scalar h
  rw [← smul_one_smul (Frac ι), show c • (1 : Frac ι) = 1 by simpa [B.top] using e, one_smul]

theorem exists_iso : ∃ a, Maps B.e B'.e 0 a ∧ adj a * a = B.e ∧ a * adj a = B'.e := by
  obtain ⟨a, h, e⟩ : ∃ a, Maps B.e B'.e 0 a ∧ a (Soergel.top _) (Soergel.top _) = 1 :=
    let ⟨a, h, e⟩ := B.red.exists_top B'.red
    ⟨_, h.maps B.proj B'.proj, by simp [B.red.mul_top B.red B.proj.deg, B.red.mul_top B'.red h, e, Std.top]⟩
  have k := h.adj B.proj B'.proj
  have f : adj a (Soergel.top _) (Soergel.top _) = 1 := by simp [adj_apply, e, B.red.walls_top, B'.red.walls_top, (cell_mem w).2]
  exact ⟨a, h, B.eq_of_top (k.mul h) (by simp [B.red.mul_top B'.red h.deg, e, f]), B'.eq_of_top (h.mul k) (by simp [B'.red.mul_top B.red k.deg, e, f])⟩

def toSimple : Simple w := ⟨B.D, B.e, B.red.prod, B.red.length, ⟨B.proj.hom, B.proj.idem, fun h => B.scalar (h.toDeg.maps B.proj B.proj),
  fun {_ d} h _ => B.eq_zero (n := 2 * d) B (h.toDeg.maps B.proj B.proj) (.inl (by omega))⟩, B.top⟩

theorem exists_section (l : ¬birkhoff.Low s w) : ∃ a, Maps B.e (wh s B.e) (-1) a ∧ dot s B.D * a = B.e := by
  obtain ⟨D, r⟩ : ∃ D, Reduced (s.refl * w) D := by
    obtain ⟨x, e⟩ := inv_surjective (s.refl * w); rw [← e]; clear e
    induction x using AffWeyl.induction with
    | one => exact ⟨[], by simpa using .nil⟩
    | step x s p ih => obtain ⟨D, r⟩ := ih; exact ⟨_, by simpa using r.cons (s := s) (by simpa [Half.Low, birkhoff])⟩
  have r : Reduced w (s :: D) := by simpa using r.cons (birkhoff.low_mul.2 l)
  obtain ⟨a, p, e⟩ := B.red.exists_top r
  obtain ⟨b, q, e'⟩ := r.exists_top B.red
  obtain ⟨f, h, k⟩ := exists_fork s D
  refine ⟨_, (((q.wh s).mul h rfl).mul p).maps B.proj (B.proj.wh s), .trans ?_ (B.eq_of_top ((q.mul p).maps B.proj B.proj) ?_)⟩
  · simp only [← Matrix.mul_assoc (wh s B.e), ← whisker_mul₂]; simp only [← Matrix.mul_assoc, dot_whisker]; rw [Matrix.mul_assoc _ _ f, k, Matrix.mul_one]
  · simp [← Matrix.mul_assoc, B.red.mul_top B.red B.proj.deg, B.red.mul_top r p, r.mul_top B.red q, e, e', B.top]

theorem descent (l : ¬birkhoff.Low s w) : ∃ a b a' b', Maps B.e (wh s B.e) 1 a ∧ Maps (wh s B.e) B.e (-1) b ∧ Maps B.e (wh s B.e) (-1) a' ∧
    Maps (wh s B.e) B.e 1 b' ∧ b * a = B.e ∧ b' * a' = B.e ∧ wh s B.e = a * b + a' * b' := by
  obtain ⟨a, h, e⟩ := B.exists_section l
  have p := B.proj; have q := p.wh s
  obtain ⟨d, k, da, dd⟩ : ∃ d, Maps (wh s B.e) B.e 1 d ∧ d * a = B.e ∧ d * adj d = root s.aff • B.e :=
    ⟨B.e * dot s B.D, ⟨p.deg.mul deg_dot, by rw [← Matrix.mul_assoc, p.idem], by rw [← dot_whisker, Matrix.mul_assoc, q.idem]⟩, by rw [Matrix.mul_assoc, e, p.idem], by
      rw [adj_mul, adj_dot, Matrix.mul_assoc, ← Matrix.mul_assoc (dot s B.D), dot_rootDotMorphism]; simp [p.adj, p.idem]⟩
  have h' := h.adj p q; have k' := k.adj q p
  have ad : adj a * adj d = B.e := by rw [← adj_mul, da, p.adj]
  have aa : adj a * a = 0 := B.eq_zero B (h'.mul h rfl) (.inl (by omega))
  obtain ⟨b, m, ba, bd⟩ : ∃ b, Maps (wh s B.e) B.e 1 b ∧ b * a = B.e ∧ b * adj d = 0 :=
    ⟨_, k.sub ⟨h'.deg.left (root_mem s.aff), by simp [h'.left], by simp [h'.right]⟩, by simp [Matrix.sub_mul, da, dd, ad, aa]⟩
  refine ⟨_, _, _, _, k', h', h, m, ad, ba, sub_eq_zero.1 ?_⟩
  obtain ⟨n, t, -⟩ := exists_rank p.idem
  obtain ⟨n', t', z⟩ := exists_rank (e := wh s B.e - (adj d * adj a + a * b)) <| by
    have (a c : Mat B.D (s :: B.D)) (b d : Mat (s :: B.D) B.D) : a * b * (c * d) = a * (b * c) * d := by simp only [Matrix.mul_assoc]
    simp [sub_mul, mul_sub, add_mul, mul_add, this, q.idem, ad, aa, ba, bd, h.right, k'.right, (k'.mul h' rfl).left, (k'.mul h' rfl).right,
      (h.mul m rfl).left, (h.mul m rfl).right]
  have : (wh s B.e).trace = B.e.trace + s.refl • B.e.trace := by simp [trace, Sub.sum_cons, Finset.smul_sum]
  rw [trace_sub, trace_add, trace_mul_comm, trace_mul_comm a, ad, ba, this, t, ← Int.cast_natCast, smul_int] at t'
  exact z (by simpa using t'.symm)

end Std
end ArthurParameters.Soergel
