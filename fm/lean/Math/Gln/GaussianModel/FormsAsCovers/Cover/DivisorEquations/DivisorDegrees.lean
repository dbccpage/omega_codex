import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.FlowStability

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers Rules Filter MeasureTheory FormsAsCovers.Powers.Bands

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (Grand.thetaCode L) Z} {R : Realisation N L'}
  {D E E' : Triple L' Z} {s t : ℝ} {y : R.curve.Point} {θ : Z → ℝ} {J : L'.Place → ℝ}

namespace Triple

@[simp] theorem deg₁_flip : D.flip.deg₁ = D.deg₂ := by simp [deg₁, deg₂, flip]
@[simp] theorem deg₂_flip : D.flip.deg₂ = D.deg₁ := by simp [deg₁, deg₂, flip]
@[simp] theorem deg₁_smul : (s • D).deg₁ = s * D.deg₁ := by simp [deg₁, integral_const_mul, mul_add]
@[simp] theorem deg₂_smul : (s • D).deg₂ = s * D.deg₂ := by simp [deg₂, integral_const_mul, mul_add]

theorem linear_flip : IsLinearMap ℝ (flip : Triple L' Z → _) := ⟨by simp [flip, adj_add], by simp [flip, adj_smul]⟩

theorem linear_slice (y : R.curve.Point) : IsLinearMap ℝ fun D : Triple L' Z => D.slice y :=
  ⟨fun _ _ => by simp [slice, y.graph_add, add_add_add_comm], by simp [slice, y.graph_smul]⟩

structure HasDegrees (D : Triple L' Z) : Prop where
  band : Integrable D.1
  adj : Integrable (Z.adj D.1)
  first : Integrable D.2.1
  second : Integrable D.2.2

namespace HasDegrees
variable (h : D.HasDegrees) (k : E.HasDegrees)
include h

theorem flip : D.flip.HasDegrees := ⟨h.adj, by simpa [Triple.flip] using h.band, h.second, h.first⟩

theorem smul (s : ℝ) : (s • D).HasDegrees := ⟨h.1.smul s, (h.2.smul s).congr (.of_eq adj_smul.symm), h.3.smul s, h.4.smul s⟩

theorem integrable (f : y.Fine) : Integrable (D.slice y) := (f.integrable_graph h.band).add h.first

theorem integral (f : y.Fine) : ∫ v, D.slice y v = D.deg₁ := (integral_add (f.integrable_graph h.band) h.first).trans (by rw [f.integral_graph h.band.1]; rfl)

include k

theorem add : (D + E).HasDegrees := ⟨h.1.add k.1, (h.2.add k.2).congr (.of_eq adj_add.symm), h.3.add k.3, h.4.add k.4⟩

theorem deg₁_add : (D + E).deg₁ = D.deg₁ + E.deg₁ := (congrArg₂ (· + ·) (integral_add h.1 k.1) (integral_add h.3 k.3)).trans (add_add_add_comm ..)

theorem deg₂_add : (D + E).deg₂ = D.deg₂ + E.deg₂ := by simpa [← linear_flip.map_add] using h.flip.deg₁_add k.flip

theorem deg₁_sub : (D - E).deg₁ = D.deg₁ - E.deg₁ := by rw [sub_eq_add_neg, ← neg_one_smul ℝ E, h.deg₁_add (k.smul _), deg₁_smul]; ring

theorem deg₂_sub : (D - E).deg₂ = D.deg₂ - E.deg₂ := by simpa [← linear_flip.map_sub] using h.flip.deg₁_sub k.flip

end HasDegrees
end Triple

namespace Effective

theorem zero : Effective R 0 := ⟨.zero, .zero, .zero⟩
theorem add (h : Effective R D) (k : Effective R E) : Effective R (D + E) := ⟨h.1.add k.1, h.2.add k.2, h.3.add k.3⟩
theorem smul (h : Effective R D) (p : 0 ≤ s) : Effective R (s • D) := ⟨h.1.smul p, h.2.smul p, h.3.smul p⟩
theorem mem (h : Effective R D) : D ∈ triples R := Submodule.subset_span h

theorem hasDegrees (h : Effective R D) : D.HasDegrees := have i := integrable_of_both h.1.integrable; ⟨i.1, i.2.2, h.2.integrable, h.3.integrable⟩

theorem deg_nonneg (h : Effective R D) : 0 ≤ D.deg₁ ∧ 0 ≤ D.deg₂ :=
  ⟨add_nonneg h.1.null.mass_nonneg (integral_nonneg_of_ae h.2.nonneg), add_nonneg (by simpa using h.1.null.adj.mass_nonneg) (integral_nonneg_of_ae h.3.nonneg)⟩

theorem slice_nonneg (h : Effective R D) (y : R.curve.Point) : 0 ≤ᵐ[volume] D.slice y ∧ 0 ≤ᵐ[volume] D.flip.slice y :=
  ⟨h.2.nonneg.mono fun v => add_nonneg (mul_nonneg (y.unit_nonneg v) (h.1.nonneg _)),
    h.3.nonneg.mono fun v => add_nonneg (mul_nonneg (y.unit_nonneg v) (h.1.null.adj.nonneg _))⟩

end Effective

theorem mem_triples : D ∈ triples R ↔ ∃ E E', Effective R E ∧ Effective R E' ∧ E - E' = D := by
  refine ⟨fun h => ?_, fun ⟨_, _, a, b, e⟩ => e ▸ sub_mem a.mem b.mem⟩
  induction h using Submodule.span_induction with
  | mem D h => exact ⟨D, 0, h, .zero, sub_zero D⟩
  | zero => exact ⟨0, 0, .zero, .zero, sub_zero 0⟩
  | add _ _ _ _ h k => obtain ⟨⟨_, _, a, b, rfl⟩, _, _, c, d, rfl⟩ := And.intro h k; exact ⟨_, _, a.add c, b.add d, add_sub_add_comm ..⟩
  | smul s _ _ h =>
    obtain ⟨⟨_, _, a, b, rfl⟩, p | p⟩ := And.intro h (le_total 0 s)
    exacts [⟨_, _, a.smul p, b.smul p, by module⟩, ⟨_, _, b.smul (neg_nonneg.2 p), a.smul (neg_nonneg.2 p), by module⟩]

theorem hasDegrees_of_mem (h : D ∈ triples R) : D.HasDegrees := by
  obtain ⟨E, E', a, b, rfl⟩ := mem_triples.1 h
  simpa [sub_eq_add_neg] using a.hasDegrees.add (b.hasDegrees.smul (-1))

variable (R) in
def admissible : Submodule ℝ (Triple L' Z) where
  carrier := {D | Admissible R D}
  zero_mem' := ⟨zero_mem _, by simp [Triple.deg₁], by simp [Triple.deg₂]⟩
  add_mem' h k := have a := hasDegrees_of_mem h.1; have b := hasDegrees_of_mem k.1
    ⟨add_mem h.1 k.1, by simp [a.deg₁_add b, h.2, k.2], by simp [a.deg₂_add b, h.3, k.3]⟩
  smul_mem' s _ h := ⟨Submodule.smul_mem _ s h.1, by simp [h.2], by simp [h.3]⟩

namespace Pencil
variable (𝓧 : Pencil R)

theorem cut_add (d : D ∈ triples R) (e : E ∈ triples R) : 𝓧.cut (D + E) = 𝓧.cut D + 𝓧.cut E := by
  have a := hasDegrees_of_mem d; have b := hasDegrees_of_mem e
  simp [cut, a.deg₁_add b, a.deg₂_add b, ← add_sub_add_comm, add_smul]

theorem cut_smul (s : ℝ) (D) : 𝓧.cut (s • D) = s • 𝓧.cut D := by simp [cut, smul_sub, mul_smul]

def poles (s t : ℝ) : Triple L' Z := (0, s • 𝓧.pole, t • 𝓧.pole)

@[simp] theorem deg₁_poles : (𝓧.poles s t).deg₁ = s := by simp [poles, Triple.deg₁, integral_const_mul, 𝓧.deg_pole]
@[simp] theorem deg₂_poles : (𝓧.poles s t).deg₂ = t := by simp [poles, Triple.deg₂, integral_const_mul, 𝓧.deg_pole]

theorem effective_poles (p : 0 ≤ s) (q : 0 ≤ t) : Effective R (𝓧.poles s t) := ⟨.zero, 𝓧.stable_pole.smul p, 𝓧.stable_pole.smul q⟩

theorem poles_mem (s t) : 𝓧.poles s t ∈ triples R :=
  mem_triples.2 ⟨_, _, 𝓧.effective_poles (posPart_nonneg s) (posPart_nonneg t), 𝓧.effective_poles (negPart_nonneg s) (negPart_nonneg t), by simp [poles, ← sub_smul]⟩

theorem admissible_cut (d : D ∈ triples R) : Admissible R (𝓧.cut D) :=
  have m := 𝓧.poles_mem D.deg₁ D.deg₂; have a := hasDegrees_of_mem d; have b := hasDegrees_of_mem m
  ⟨sub_mem d m, (a.deg₁_sub b).trans (by simp), (a.deg₂_sub b).trans (by simp)⟩

end Pencil

namespace Eqns

variable (R) in
def Sized (D : Triple L' Z) (s : ℝ) : Prop :=
  ∃ E E', Effective R E ∧ Effective R E' ∧ E'.deg₁ = E.deg₁ ∧ E'.deg₂ = E.deg₂ ∧ E.deg₁ + E.deg₂ ≤ s ∧ E - E' = D

theorem Sized.mono (h : Sized R D s) (l : s ≤ t) : Sized R D t := let ⟨E, E', a, b, c, d, e, f⟩ := h; ⟨E, E', a, b, c, d, e.trans l, f⟩

theorem Sized.nonneg : Sized R D s → 0 ≤ s := fun ⟨_, _, a, _, _, _, l, _⟩ => (add_nonneg a.deg_nonneg.1 a.deg_nonneg.2).trans l

theorem Sized.add : Sized R D s → Sized R E t → Sized R (D + E) (s + t) := by
  rintro ⟨_, _, a, b, c, d, l, rfl⟩ ⟨_, _, a', b', c', d', l', rfl⟩
  have x := a.hasDegrees; have x' := a'.hasDegrees; have y := b.hasDegrees; have y' := b'.hasDegrees
  refine ⟨_, _, a.add a', b.add b', ?_, ?_, ?_, add_sub_add_comm ..⟩ <;> simp only [x.deg₁_add x', x.deg₂_add x', y.deg₁_add y', y.deg₂_add y'] <;> linarith

theorem Sized.smul (t : ℝ) : Sized R D s → Sized R (t • D) (|t| * s) := by
  rintro ⟨_, _, a, b, c, d, l, rfl⟩
  replace l := mul_le_mul_of_nonneg_left l (abs_nonneg t)
  obtain e | e := abs_choice t
  · exact ⟨_, _, a.smul (abs_nonneg t), b.smul (abs_nonneg t), by simp [c], by simp [d], by simpa [mul_add] using l, by rw [e]; module⟩
  · exact ⟨_, _, b.smul (abs_nonneg t), a.smul (abs_nonneg t), by simp [c], by simp [d], by simpa [mul_add, c, d] using l, by rw [e]; module⟩

theorem exists_sized (h : Admissible R D) : ∃ s, Sized R D s := by
  obtain ⟨E, E', a, b, rfl⟩ := mem_triples.1 h.1
  exact ⟨_, E, E', a, b, by linarith [a.hasDegrees.deg₁_sub b.hasDegrees, h.2], by linarith [a.hasDegrees.deg₂_sub b.hasDegrees, h.3], le_rfl, rfl⟩

theorem Sized.slice (h : Sized R D s) (f : y.Fine) : ∀ E ∈ ({D, D.flip} : Set _), Integrable (E.slice y) ∧ ∫ v, |E.slice y v| ≤ 2 * s := by
  obtain ⟨E, E', a, b, c, d, l, rfl⟩ := h
  have key {E E' : Triple L' Z} (a : E.HasDegrees) (b : E'.HasDegrees) (p : 0 ≤ᵐ[volume] E.slice y) (q : 0 ≤ᵐ[volume] E'.slice y) (l : E.deg₁ + E'.deg₁ ≤ 2 * s) :
      Integrable ((E - E').slice y) ∧ ∫ v, |(E - E').slice y v| ≤ 2 * s := by
    rw [← a.integral f, ← b.integral f, ← integral_add (a.integrable f) (b.integrable f)] at l
    rw [(Triple.linear_slice y).map_sub]
    refine ⟨(a.integrable f).sub (b.integrable f), l.trans' (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((a.integrable f).add (b.integrable f)) ?_)⟩
    filter_upwards [p, q] with v (p : 0 ≤ _) (q : 0 ≤ _) using abs_le.2 (by dsimp; constructor <;> linarith)
  rintro _ (rfl | rfl)
  · exact key a.hasDegrees b.hasDegrees (a.slice_nonneg y).1 (b.slice_nonneg y).1 (by linarith [a.deg_nonneg.2])
  · rw [Triple.linear_flip.map_sub]
    exact key a.hasDegrees.flip b.hasDegrees.flip (a.slice_nonneg y).2 (b.slice_nonneg y).2 (by simp only [Triple.deg₁_flip]; linarith [a.deg_nonneg.1])

end Eqns
end FormsAsCovers.Cover
