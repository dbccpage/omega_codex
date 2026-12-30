import Gln.GaussianModel.AllRanks.Line.GenusZeroCurves
import Gln.GaussianModel.AllRanks.Line.Defs

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Filter Function

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {x y : P} {s : Finset P} {E A : Divisor G P} {α ψ φ : Profile G}

theorem disjoint_about (h : ∀ g : G, g • x ≠ y) (ψ φ : Profile G) : Disjoint (ψ.about x) (φ.about y) := Divisor.disjoint_def.2 fun _ => by_contra fun n =>
  let ⟨g, a⟩ := ψ.support_about x (not_or.1 n).1; let ⟨u, b⟩ := φ.support_about y (not_or.1 n).2
  h (u⁻¹ * g) (by rw [mul_smul, inv_smul_eq_iff]; exact a.trans b.symm)

omit [Points G P] in
theorem margin_add {A' E'} (h : Margin α A E) (h' : Margin α A' E') : Margin α (A + A') (E + E') := fun u x p q => by
  have := h u x p; have := h' u x p; have := E.nonneg (u • x); have := E'.nonneg (u • x)
  simp only [Divisor.add_apply] at *; grind

omit [Points G P] in
theorem exists_orbits (E : Divisor G P) : ∃ s : Finset P, (s : Set P).Pairwise (fun x y => ∀ g : G, g • x ≠ y) ∧ ∀ y, 0 < E y → ∃ x ∈ s, ∃ g : G, g • x = y := by
  classical
  obtain ⟨t, -, h⟩ := exists_net (G := G) (s := {y | 0 < E y}) (E.eventually_zero.mono fun _ h => h.not_gt) univ_mem
  refine ⟨t.image fun x => (⟦x⟧ : MulAction.orbitRel.Quotient G P).out, ?_, fun y p => ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ n g e
    exact n (congrArg _ ((Quotient.out_equiv_out (s := MulAction.orbitRel G P)).1 (MulAction.mem_orbit_iff.2 ⟨g, e⟩)).symm)
  obtain ⟨x, m, g, -, rfl⟩ := h y p
  obtain ⟨u, e⟩ := Quotient.mk_out (s := MulAction.orbitRel G P) x
  exact ⟨_, Finset.mem_image_of_mem _ m, g * u⁻¹, by simp [← e, mul_smul]⟩

section
variable (f : ∀ x : P, Injective fun g : G => g • x)

def part (E : Divisor G P) (x : P) : Profile G := .ofFun (E <| · • x) (fun _ => E.nonneg _) (E.continuous_orbit x) <|
  let ⟨_, c, h⟩ := exists_compact_of_far E.eventually_zero x
  .of_support_subset_isCompact c fun g n => let ⟨_, m, e⟩ := h ⟨⟨g, rfl⟩, n⟩; f x e ▸ m

@[simp] theorem part_apply (g : G) : part f E x g = E (g • x) := rfl

include f

theorem about_free (ψ : Profile G) (g : G) (x : P) : ψ.about x (g • x) = ψ g := Divisor.about_eq_single fun _ _ e => f x e

theorem sum_parts (d : (s : Set P).Pairwise fun x y => ∀ g : G, g • x ≠ y) (c : ∀ y, 0 < E y → ∃ x ∈ s, ∃ g : G, g • x = y) : ∑ x ∈ s, (part f E x).about x = E := by
  ext y
  rw [Divisor.sum_apply]
  by_cases h : ∃ x ∈ s, ∃ g : G, g • x = y
  · obtain ⟨x, m, g, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem x m fun z m' n => notMem_support.1 fun h => ?_, about_free f, part_apply]
    obtain ⟨u, e⟩ := Divisor.support_about _ _ h
    exact d m' m n (g⁻¹ * u) (by rw [mul_smul, inv_smul_eq_iff]; exact e)
  rw [Finset.sum_eq_zero fun x m => notMem_support.1 fun n => h ⟨x, m, Divisor.support_about _ _ n⟩]
  exact (E.nonneg y).antisymm (not_lt.1 (mt (c y) h))

theorem isBox_about : IsBox α (ψ.about x) (φ.about x) ↔ ∀ g h, 0 < ψ g → 0 < φ h → ψ g + φ h ≤ α (g * h⁻¹) := by
  have e (g h : G) : α.about (h • x) (g • x) = α (g * h⁻¹) := by rw [← Divisor.about_about, about_free f, Divisor.about_group_apply]
  refine ⟨fun b g h p q => ?_, fun b _ _ p q => ?_⟩
  · rw [← about_free f _ _ x] at p q; simpa only [about_free f, e] using b _ _ p q
  obtain ⟨g, p', rfl⟩ := Divisor.about_pos.1 p; obtain ⟨h, q', rfl⟩ := Divisor.about_pos.1 q
  simpa only [about_free f, e] using b g h p' q'

theorem K_ext {T T' : Frame k G P} (h : ∀ (ψ : Profile G) x, T.K (ψ.about x) = T'.K (ψ.about x)) : T.K = T'.K := funext fun E => by
  obtain ⟨s, d, c⟩ := exists_orbits E
  rw [← sum_parts f d c]; clear c
  induction s using Finset.cons_induction with
  | empty => simpa using h 0 (Points.nonempty G).some
  | cons x s n ih =>
    have := Divisor.disjoint_sum_right.2 fun y (m : y ∈ s) => disjoint_about (d (x := x) (by simp) (by simp [m]) (ne_of_mem_of_not_mem m n).symm) (part f E x) (part f E y)
    rw [Finset.sum_cons, T.K_add this, T'.K_add this, h, ih (d.mono (by simp))]

end

theorem exists_about_of_isBox (h : IsBox α A E) (a : A ≠ 0) (e : E ≠ 0) : ∃ (x : P) (ψ φ : Profile G), ψ.about x = A ∧ φ.about x = E := by
  have key {x y} (a : A y ≠ 0) (e : E x ≠ 0) : y ∈ MulAction.orbit G x :=
    have p := Divisor.apply_pos.2 a; have q := Divisor.apply_pos.2 e; α.support_about x ((add_pos p q).trans_le (h _ _ p q)).ne'
  obtain ⟨y, a⟩ := DFunLike.ne_iff.1 a; obtain ⟨x, e⟩ := DFunLike.ne_iff.1 e
  obtain ⟨ψ, s⟩ := A.exists_about fun _ n => key n e
  obtain ⟨φ, t⟩ := E.exists_about (x := x) fun _ n => MulAction.orbit_eq_iff.2 (key a e) ▸ MulAction.mem_orbit_symm.1 (key a n)
  exact ⟨x, ψ, φ, s, t⟩

theorem _root_.Maass.Curve.IsAffine.of_wide [Complete k] [IsRich k] [AddCommGroup P] [Translates G P] {C : Maass.Curve k G P} (f : C.IsFull)
    (h : ∀ w, ∃ T ∈ C.frames, w ≤ T.width ∧ ∀ y, T.plus y ∈ C.frames) : C.IsAffine := ⟨fun {U} u y =>
  let ⟨T, m, l, h⟩ := h U.width; let ⟨φ, w⟩ := exists_sub_width T l y
  f _ (C.sub_mem (h y) (φ.about 0)) _ ((C.isCopy (C.sub_mem m _) u w.symm).relabel (·.plus y) (by simp) (by simpa using w.symm) (by simp) (by simp))⟩

end Grand.Line
