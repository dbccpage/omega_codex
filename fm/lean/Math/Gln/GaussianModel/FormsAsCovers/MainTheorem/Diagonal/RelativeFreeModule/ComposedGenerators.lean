import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ExactRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement

namespace FormsAsCovers.Summit.Diagonal.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open AddSubmonoid (subset_closure closure_induction)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Base X) {A A' D E E' R W W' : P → ℝ} {w : ℝ}

def within {K : Type} [OpField K] (φ : K →ₒ X.self.Fn) : Base X := { B with
  secs E := B.secs E ∩ range φ
  le E := inter_subset_left.trans (B.le E)
  one z := ⟨B.one z, 1, map_one φ⟩
  copy γ _ _ := fun ⟨m, a, e⟩ => ⟨B.copy γ m, γ • a, by rw [map_smul, e]⟩
  mul a b := ⟨B.mul a.1 b.1, φ.toRingHom.range.mul_mem a.2 b.2⟩ }

def Generates (A E D W : P → ℝ) : Prop := ∃ g ∈ Diagonal.secs X A, IsUnit g ∧ ∃ Z ⊆ B.secs E, Z.Finite ∧ Seeds.Spans (Diagonal.secs X) g Z D W

namespace Generates

variable {B}

theorem of_unit : (∃ g ∈ Diagonal.secs X A, IsUnit g ∧ Seeds.Spans (Diagonal.secs X) g 1 D W) → B.Generates A 0 D W :=
  fun ⟨g, m, u, h⟩ => ⟨g, m, u, 1, one_subset.2 (B.one le_rfl), finite_one, h⟩

theorem add (c : IsConvex R) : B.Generates A E D W → B.Generates A E (D + R) (W + R) := fun ⟨g, m, u, Z, s, f, h⟩ => ⟨g, m, u, Z, s, f, h.add c⟩

theorem trans : B.Generates A E D W → B.Generates A' E' W W' → B.Generates (A' + A) (E + E') D W' := by
  rintro ⟨g, m, u, Z, sub, f, a⟩ ⟨h, n, v, Z', sub', f', b⟩
  obtain ⟨T, count, lies⟩ := exists_lies_all f.countable
  obtain ⟨γ, off⟩ := exists_copy_off h count
  refine ⟨_, mul_mem_sections₂ (smul_mem_sections₃ γ n) m, (v.map (MulSemiringAction.toRingHom _ _ γ)).mul u, Z * (γ • ·) '' Z',
    mul_subset_iff.2 fun _ i => forall_mem_image.2 fun _ j => B.mul (sub i) (B.copy γ (sub' j)), f.mul (f'.image _),
    a.trans (fun R c s m => ?_) fun z m => (commute_of_lies (lies z m) off).symm⟩
  rw [← smul_inv_smul γ s, ← smul_mul']
  exact closure_induction (forall_mem_image2.2 fun z i t k => subset_closure ⟨_, ⟨z, i, rfl⟩, _, smul_mem_sections₃ γ k, (smul_mul' ..).symm⟩) (by simp)
    (fun x y _ _ u v => smul_add γ x y ▸ add_mem u v) (b c _ (smul_mem_sections₃ γ⁻¹ m))

theorem lower (h : X.self.Lowers A 0 A') (c : IsConvex A) (c' : IsConvex A') : B.Generates A E D W → B.Generates A' E D (A' + W) := fun ⟨g, m, u, Z, sub, f, a⟩ => by
  obtain ⟨⟨h, n, v, b⟩, T, count, lies⟩ := And.intro (h.widen c convex_zero c') (exists_lies_all f.countable)
  obtain ⟨γ, off⟩ := exists_copy_off h count
  exact ⟨γ • h * g, by simpa using Seeds.Spans.one_iff.1 (b.copy (fun γ _ _ => smul_mem_sections₃ γ) (by simp) γ) convex_zero g (by rwa [add_zero]),
    (v.map (MulSemiringAction.toRingHom _ _ γ)).mul u, Z, sub, f, (a.trans (Seeds.Spans.one_iff.2 fun R _ _ m => add_assoc A' W R ▸ mul_mem_sections₂ (smul_mem_sections₃ γ n) m)
      fun z m => (commute_of_lies (lies z m) off).symm).mono (mul_one Z).le⟩

theorem of_steps {n : ℕ} (c : IsConvex D) (z : 0 ≤ D) (cR : IsConvex R) (p : 0 < w)
    (h : ∀ s > (0 : ℝ), ∀ r > (0 : ℝ), B.Generates (r • R) (s • D) ((n : ℝ) • s • D + s • D) ((n : ℝ) • s • D + r • R)) :
    ∃ g ∈ Diagonal.secs X (w • X.first), IsUnit g ∧ Seeds.Spans (Diagonal.secs X) g (B.secs D) D (w • X.first) := by
  have cv := Divisors.add_mem c cR
  obtain ⟨⟨C, C0, rest⟩, K, K0, den⟩ := And.intro (X.self.exists_lowers cv X.isBig_first) (X.self.exists_lowers cR X.isBig_first)
  obtain ⟨k, k0, small⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat (n + 1 : ℝ)).comp (tendsto_add_atTop_nat (n + 1))).const_mul
    (K + C)).eventually_le_const (u := w) (by simpa))).exists
  obtain ⟨s, s0, e⟩ : ∃ s : ℝ, 0 < s ∧ ((k + (n + 1) : ℕ) : ℝ)⁻¹ = s := ⟨_, by positivity, rfl⟩
  obtain ⟨r, r0, eq⟩ : ∃ r : ℝ, 0 < r ∧ k * r = (n + 1) * s := ⟨(n + 1) * s / k, by positivity, by field_simp⟩
  have one : (n + 1) * s + k * s = 1 := by rw [← e]; push_cast; field_simp; ring
  rw [Function.comp, div_eq_mul_inv, e, add_mul] at small
  have steps (k : ℕ) : B.Generates ((k * r) • R) ((k * s) • D) (((n + 1) * s + k * s) • D) (((n + 1) * s) • D + (k * r) • R) := by
    induction k with
    | zero => simpa using of_unit (B := B) (D := ((n + 1) * s) • D) ⟨1, one_mem_secs_of_nonneg le_rfl, isUnit_one, Seeds.Spans.one_iff.2 fun _ _ s m => (one_mul s).symm ▸ m⟩
    | succ k ih =>
      have next := (h s s0 r r0).add (Divisors.add_mem (Divisors.smul_mem s0.le c) (Divisors.smul_mem (by positivity : 0 ≤ k * r) cR))
      rw [show (n : ℝ) • s • D + s • D + (s • D + (k * r) • R) = ((n + 1) * s) • D + (k * r) • R + s • D by module] at next
      convert (ih.add (Divisors.smul_mem s0.le c)).trans next using 1 <;> push_cast <;> module
  have t0 : 0 < (n + 1) * s := by positivity
  replace steps := steps k
  rw [eq, one, one_smul, ← smul_add] at steps
  obtain ⟨g, m, u, Z, sub, -, spans⟩ := ((steps.lower (den _ t0) (Divisors.smul_mem t0.le cR) (convex_first X (by positivity))).trans
    (add_comm (((n + 1) * s) • (D + R)) _ ▸ (of_unit ((rest _ t0).widen (Divisors.smul_mem t0.le cv) convex_zero (convex_first X (by positivity)))).add
      (convex_first X (mul_pos K0 t0).le)))
  have le := (add_smul _ _ X.first).ge.trans (first_mono X ((add_comm ..).trans_le small))
  exact ⟨g, Diagonal.sections_mono₂ le m, u, (spans.mono (sub.trans (Base.sections_subset_of_le ((add_zero _).trans_le (smul_le_of_le_one_left z (by linarith)))))).weaken (by rwa [zero_add])⟩

end FormsAsCovers.Summit.Diagonal.Base.Generates
