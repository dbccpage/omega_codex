import Gln.GaussianModel.Cohomology.State.Restriction.Summands
import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms

noncomputable section
namespace GaussianCohomology.State.Restrict
open GaussianFoundations.Laurent Formula Angles Finset
open Submodule (mem_span_singleton)
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {r L n s i : ℕ} {z : R}

theorem moderate_extend {B : Subring R} {x y : R} {M : ℝ} {U V} (h : ∀ e ∈ [x, y], e * e = e ∧ ∀ b ∈ B, Commute b e) (u : Definable B U) (v : Definable B V)
    (a : Moderate B x y M 0 ⊤ (U ⊔ V)) (b : Moderate B x y M 0 U (U ⊓ V)) : Moderate B x y M 0 ⊤ V := fun W w l _ => by
  have key (e) (m : e ∈ [x, y]) : exc (img ⊤ e) W = exc (img ⊤ e) (U ⊔ W) + exc (img U e) (U ⊓ W) ∧
      exc (img W e) V = exc (img (U ⊔ W) e) (U ⊔ V) + exc (img (U ⊓ W) e) (U ⊓ V) := by
    obtain ⟨i, c⟩ := h e m
    have sub {A C} (d : Definable B C) (l : C ≤ A) : exc (img A e) C = rdim R (img A e) - rdim R (img C e) := by rw [← relDim_img_img_of_idempotent i (d.keeps c), relDim_of_ge (img_mono l)]
    have mod {C} (d : Definable B C) : rdim R (img (U ⊔ C) e) + rdim R (img (U ⊓ C) e) = rdim R (img U e) + rdim R (img C e) := by
      have : img (U ⊓ C) e = img U e ⊓ img C e := (Submodule.map_inf_le _).antisymm fun z m =>
        mem_img.2 ⟨z, ⟨mem_keeping.1 (u.keeps c) m.1, mem_keeping.1 (d.keeps c) m.2⟩, by obtain ⟨_, -, rfl⟩ := mem_img.1 m.1; rw [mul_assoc, i]⟩
      rw [this, img_sup, dim_modular]
    rw [sub w le_top, sub (u.sup w) le_top, sub (u.inf w) inf_le_left, sub v l, sub (u.sup v) (sup_le_sup_left l U), sub (u.inf v) (inf_le_inf_left U l)]
    constructor <;> linarith [mod v, mod w]
  have a := a _ (u.sup w) (sup_le_sup_left l U) le_top
  have b := b _ (u.inf w) (inf_le_inf_left U l) inf_le_left
  simp only [key x (by simp), key y (by simp)]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

variable (K : GenericBundleRepresentationTester k R r L) (C : Complexes k r)

def cut (s n : ℕ) : Submodule R R := ⨅ i : Ioc 0 n, pre (rels K C) (K.v (s + i + C.F.twist C.b))

theorem definable_cut (s n) : Definable (arrows K) (cut K C s n) := by
  refine .iInf fun _ => .pre ?_ (v_mem K _)
  rw [rels, Submodule.span_range_eq_iSup]; exact .iSup fun _ => .span (poly_mem K _)

variable {K C}

theorem mem_cut : z ∈ cut K C s n ↔ ∀ i ∈ Ioc 0 n, z * K.v (s + i + C.F.twist C.b) ∈ rels K C := by simp [cut]

theorem mem_cut_part (h : z * K.v (s + i + C.F.twist C.b) = z) : z ∈ cut K C s n ↔ i ∈ Ioc 0 n → z ∈ rels K C := by
  refine mem_cut.trans ⟨fun a m => h ▸ a i m, fun a j m => ?_⟩
  obtain rfl | e := eq_or_ne i j
  · rw [h]; exact a m
  · rw [← h, mul_assoc, K.arrows.idem.ortho (by omega)]; simp

theorem moderate_cut (l : s + n + C.D ≤ L) : Moderate (ratWords K.S K.z) K.pos K.neg 6 0 ⊤ (cut K C s n) := by
  induction n with
  | zero =>
    rw [show cut K C s 0 = ⊤ by ext; simp [mem_cut]]
    intro W _ l _; simp [top_le_iff.1 l, relDim_of_le]
  | succ n ih =>
    have le : arrows K ≤ ratWords K.S K.z := words_mono (Set.range_subset_iff.2 fun c => Lies.of_fixed (RamanujanBound.smul_algebraMap · c))
    have v (y : R) (t) : y * K.v t * K.v t = y * K.v t := by rw [mul_assoc, K.arrows.idem.idem t]
    refine moderate_extend ?_ (.span (le (v_mem K (s + (n + 1) + C.F.twist C.b)))) ((definable_cut ..).mono le) ?_ ?_
    · have c {f : R} (l : Lies K.S f) (h : ∀ j, Commute (K.z j) f) (b) (m : b ∈ ratWords K.S K.z) : Commute b f :=
        (words_le (B := .centralizer {f}) (fun j _ e => e ▸ (h j).symm) (fun _ m _ e => e ▸ (Apart.commute ⟨K.S, l, m⟩)) m _ rfl).symm
      simp only [List.forall_mem_cons]
      have l := lies_prod.1 (lies_prod.1 K.rep.lies).2
      exact ⟨⟨K.rep.idem_x, c l.1 K.rep.commute_x⟩, ⟨K.rep.idem_y, c l.2 K.rep.commute_y⟩, nofun⟩
    · convert ih (by omega) using 1
      refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem ..).2 ((mem_cut_part (K.arrows.idem.idem _)).2 (by simp)))
        fun z m => mem_cut.2 fun i a => mem_cut.1 m i (by grind)) fun z m => Submodule.mem_sup.2 ⟨_, mem_span_singleton.2 ⟨z, rfl⟩, _, mem_cut.2 fun i a => ?_, add_sub_cancel ..⟩
      obtain rfl | e := eq_or_ne i (n + 1)
      · simp [sub_mul, v]
      · rw [sub_mul, smul_mul_assoc, K.arrows.idem.ortho (by omega)]; simpa using mem_cut.1 m i (by grind)
    · convert K.moderate (shift C.F l) C.b C.one using 1
      simp only [Resolution.value, Matrix.of_apply, v_entry, ← img_span, ← img_iSup, ← Submodule.span_range_eq_iSup]
      refine le_antisymm (fun z m => ?_) (img_le.2 fun z m => ⟨mem_span_singleton.2 ⟨z, rfl⟩, (mem_cut_part (v ..)).2 fun _ => v_keeps K C _ z m⟩)
      obtain ⟨y, rfl⟩ := mem_span_singleton.1 m.1
      exact mem_img.2 ⟨_, (mem_cut_part (v ..)).1 m.2 (by simp), v ..⟩

end GaussianCohomology.State.Restrict
