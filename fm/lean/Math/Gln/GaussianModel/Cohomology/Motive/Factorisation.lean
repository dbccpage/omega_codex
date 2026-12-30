import Gln.GaussianModel.Cohomology.Motive.CorrespondenceLaws
namespace GaussianCohomology.Motive
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E X Y Z : Variety k} [E.Projective] [E.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth]

variable (E) in
inductive Through : CorrespondenceSpace X Y R → Prop
  | comp (a : CorrespondenceSpace E Y R) (b : CorrespondenceSpace X E R) : Through (a ⊚ b)
  | add {φ ψ} : Through φ → Through ψ → Through (φ + ψ)

namespace Through
variable {φ : CorrespondenceSpace X Y R}

theorem zero : Through E (0 : CorrespondenceSpace X Y R) := by simpa using comp (0 : CorrespondenceSpace E Y R) (0 : CorrespondenceSpace X E R)

theorem sum {ι : Type} [Fintype ι] {φ : ι → CorrespondenceSpace X Y R} (h : ∀ i, Through E (φ i)) : Through E (∑ i, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem left (h : Through E φ) (ψ : CorrespondenceSpace Y Z R) : Through E (ψ ⊚ φ) := by
  induction h with
  | comp a b => rw [← comp_assoc]; exact .comp ..
  | add _ _ a b => simpa using a.add b

theorem right (h : Through E φ) (ψ : CorrespondenceSpace Z X R) : Through E (φ ⊚ ψ) := by
  induction h with
  | comp a b => rw [comp_assoc]; exact .comp ..
  | add _ _ a b => simpa using a.add b

theorem smul (h : Through E φ) (c : ℝ) : Through E (c • φ) := by simpa using h.right (c • Δ X)

theorem box {t : ClassSpace E R} (h : t ⬝ t = 1) (x : ClassSpace X R) (y : ClassSpace Y R) : Through E (x ⊠ y) := by simpa [h] using comp (t ⊠ y) (x ⊠ t)

theorem mult_push (h : Through E (Δ Y : CorrespondenceSpace Y Y R)) (f : Map Y X) [f.Linear] : Through E (mult (push f 1 : ClassSpace X R)) := by
  rw [CorrespondenceSpace.mult_push]; exact (h.right _).left _

theorem tensor_box (φ : CorrespondenceSpace E E R) (x y : ClassSpace X R) : Through E (φ ⊛ (x ⊠ y)) ∧ Through E ((x ⊠ y) ⊛ φ) := by
  have key {W : Variety k} [W.Projective] [W.IsSmooth] (f : Map W E) (g : Map W X) [f.Linear] [g.Linear] :=
    ((comp (graph f)ᵀ (φ ⊚ graph f)).left (mult (pull g y))).right (mult (pull g x))
  simp only [comp_mult, mult_comp, comp_graph, transpose_graph_comp] at key
  constructor
  · convert key (E.fst X) (E.snd X) using 1; simp [tensor_def, cross_eq_mul, Map.prodMap]; ring
  · convert key (X.snd E) (X.fst E) using 1; simp [tensor_def, cross_eq_mul, Map.prodMap]; ring

theorem tensor (sq : Through E (Δ (E.prod E) : CorrespondenceSpace _ _ R)) (h : Through E φ) (ψ : CorrespondenceSpace E E R) : Through E (φ ⊛ ψ) := by
  induction h with
  | comp a b => simpa using (sq.left (a ⊛ ψ)).right (b ⊛ Δ E)
  | add _ _ a b => simpa using a.add b

theorem cancel (sq : Through E (Δ (E.prod E) : CorrespondenceSpace _ _ R)) {ψ : CorrespondenceSpace E E R} (n : trace ψ ≠ 0) (h : Through E (φ ⊛ ψ)) : Through E φ := by
  have a : Through E (φ ⊛ (ψ * Δ E)) := by
    convert ((sq.tensor h (Δ E)).right (graph ((Map.id _).pair (X.snd E)))).left (graph ((Map.id _).pair (Y.snd E)))ᵀ using 1
    rw [comp_graph, transpose_graph_comp]; simp [tensor_def, Map.prodMap, mul_assoc]
  have b := (a.right (graph (X.fst E))ᵀ).left (graph (Y.fst E))
  rw [graph_comp, comp_transpose_graph, tensor_eq_push, push_push, push_push] at b
  simpa [Map.prodMap, ← dot_def, dot_eq_trace, n] using b.smul (trace ψ)⁻¹

end Through
end GaussianCohomology.Motive
