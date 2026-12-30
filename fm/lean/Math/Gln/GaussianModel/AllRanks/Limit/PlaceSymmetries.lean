import Gln.GaussianModel.AllRanks.Limit.StandingHypotheses
import Gln.GaussianModel.AllRanks.Limit.Units

namespace Grand.Limit

open Filter Topology

variable {n : ℕ} {P 𝕜 : Type} [RCLike 𝕜] {ι : Type*} {R : ι → ℝ}

namespace IsPullback
variable [Classes n P] {f : P → P} {T : Class P →ₐ[ℂ] Class P} {x : ι → Class P}

theorem isSymmetry (h : IsPullback f T) : IsSymmetry f := fun _ => h.convex
protected theorem continuous (h : IsPullback f T) : Continuous T := let ⟨C, b⟩ := h.norm_le; AddMonoidHomClass.continuous_of_bound T C b
theorem bounded (h : IsPullback f T) (b : Bounded R x) : Bounded R fun i => T (x i) :=
  let ⟨C, e⟩ := h.norm_le; ((Bounded.const C).mul b.norm).of_le fun _ => e _
theorem negligible (h : IsPullback f T) (b : Negligible R x) : Negligible R fun i => T (x i) :=
  let ⟨C, e⟩ := h.norm_le; ((Bounded.const C).mul_negligible b.norm).of_le fun _ => e _

theorem map_cls (h : IsPullback f T) {u : P → 𝕜} (t : Tame u) : T (cls u) = cls fun p => u (f p) := by
  simp only [cls, t, h.isSymmetry.tame t, ite_true, map_add, map_smul]
  exact congrArg₂ (· + Complex.I • ·) (h.map_of (t.map RCLike.reLm)) (h.map_of (t.map RCLike.imLm))

theorem _root_.Grand.Limit.class_induction {Q : Class P → Prop} (closed : IsClosed {x | Q x}) (convex : ∀ u : P → ℝ, IsConvex u → Q (cls u))
    (const : ∀ c, Q (algebraMap ℂ _ c)) (add : ∀ x y, Q x → Q y → Q (x + y)) (mul : ∀ x y, Q x → Q y → Q (x * y)) (x : Class P) : Q x :=
  (Classes.dense P).induction (fun _ hx => Algebra.adjoin_induction (fun _ ⟨u, c, e⟩ => (c.tame.cls_eq.trans e) ▸ convex u c) const
    (fun x y _ _ => add x y) (fun x y _ _ => mul x y) hx) closed x

protected theorem map_star (h : IsPullback f T) (x : Class P) : T (star x) = star (T x) :=
  class_induction (isClosed_eq (h.continuous.comp continuous_star) h.continuous.star) (fun u c => by simp [h.map_cls c.tame])
    (by simp [Algebra.algebraMap_eq_smul_one]) (by simp +contextual) (by simp +contextual) x

end IsPullback

variable [HasField n]

section Places

variable [FixedPlaces n P]

@[simp] theorem mirror_mirror (p : P) : mirror (mirror p) = p := chain_injective P (by simp)

theorem z_mirror (p : P) : z (mirror p) = z' p := by simp [z]

theorem z'_mirror (p : P) : z' (mirror p) = z p := by rw [← z_mirror, mirror_mirror]

theorem z_smul (h : linearGL n) (p : P) : z (h • p) = z p := by simp [z]

theorem isSymmetry_mirror : IsSymmetry (mirror : P → P) := fun _ => FixedPlaces.convex_mirror

theorem isSymmetry_smul (h : linearGL n) : IsSymmetry fun p : P => h • p := fun _ => FixedPlaces.convex_act h

end Places

variable [Setting n P]

theorem reflect_cls (u : P → 𝕜) : reflect (cls u) = cls fun p => u (mirror p) := by
  by_cases t : Tame u
  · exact (isPullback_reflect P).map_cls t
  · rw [cls_of_not_tame t, cls_of_not_tame fun k => t (by simpa using isSymmetry_mirror.tame k), map_zero]

theorem pull_cls (h : linearGL n) (u : P → 𝕜) : pull h (cls u) = cls fun p => u (h • p) := by
  by_cases t : Tame u
  · exact (isPullback_pull P h).map_cls t
  · rw [cls_of_not_tame t, cls_of_not_tame fun k => t (by simpa using (isSymmetry_smul h⁻¹).tame k), map_zero]

@[simp] theorem reflect_reflect (x : Class P) : reflect (reflect x) = x :=
  class_induction (isClosed_eq ((isPullback_reflect P).continuous.comp' (isPullback_reflect P).continuous) continuous_id') (by simp [reflect_cls])
    (by simp) (by simp +contextual) (by simp +contextual) x

@[simp] theorem cls_G (φ : Test (Fin n) ℝ) : cls (fun p : P => (chain p).G φ) = 0 := cls_unit (G_mem_units φ)
@[simp] theorem reflect_z : reflect (cls (z : P → ℝ)) = cls (z' : P → ℝ) := (reflect_cls _).trans (cls_congr z_mirror)
@[simp] theorem reflect_z' : reflect (cls (z' : P → ℝ)) = cls (z : P → ℝ) := (reflect_cls _).trans (cls_congr z'_mirror)

theorem class_fibreWeight {d : ℕ} (h : d ≠ 0) : cls (fun p : P => (chain p).zp d) = (Real.log d : ℂ) • cls (z : P → ℝ) := by
  rw [← cls_real_mul]
  exact cls_eq_of_unit (by simpa only [Chain.anomaly_nat _ h, mul_comm] using anomaly_mem_units (P := P) d)

theorem cls_zp' {d : ℕ} (h : d ≠ 0) : cls (fun p : P => (chain p).mirror.zp d) = (Real.log d : ℂ) • cls (z' : P → ℝ) := by
  rw [← reflect_z, ← map_smul, ← class_fibreWeight h, reflect_cls]; simp

private theorem log_two : (Real.log (2 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

theorem z_mul_prod_eq_zero {A : Type*} [Fintype A] {u : A → P → 𝕜} (h : ∀ p, z p = 0 → ∃ a, u a p = 0) : cls (z : P → ℝ) * ∏ a, cls (u a) = 0 := by
  rw [← smul_eq_zero_iff_right log_two, ← smul_mul_assoc, ← class_fibreWeight two_ne_zero]
  have t : Tame fun p : P => ((chain p).zp 2 : 𝕜) := (isConvex_fibreWeight 2).tame.map (Algebra.linearMap ℝ 𝕜)
  simpa [t.cls_parts] using prod_cls_eq_zero (u := fun a : Option A => a.elim (fun p => ((chain p).zp 2 : 𝕜)) u) fun p =>
    (mul_eq_zero.1 ((chain p).z_mul_fibreWeight 2)).elim (fun e => let ⟨a, k⟩ := h p e; ⟨a, k⟩) fun e => ⟨none, by simpa⟩

@[simp] theorem z_mul_z : cls (z : P → ℝ) * cls (z : P → ℝ) = 0 := by
  simpa using z_mul_prod_eq_zero (u := fun _ : Unit => (z : P → ℝ)) fun _ e => ⟨(), e⟩

@[simp] theorem z'_mul_z' : cls (z' : P → ℝ) * cls (z' : P → ℝ) = 0 := by rw [← reflect_z, ← map_mul, z_mul_z, map_zero]

end Grand.Limit
