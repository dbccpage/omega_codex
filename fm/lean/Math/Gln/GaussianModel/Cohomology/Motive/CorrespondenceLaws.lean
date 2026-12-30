import Gln.GaussianModel.Cohomology.Motive.Defs
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace Motive
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {V W X Y Z X' Y' Z' : Variety k} [V.Projective] [V.IsSmooth] [W.Projective] [W.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth] [X'.Projective] [X'.IsSmooth] [Y'.Projective] [Y'.IsSmooth] [Z'.Projective] [Z'.IsSmooth]
  (φ φ' : CorrespondenceSpace X Y R) (ψ : CorrespondenceSpace Y Z R) (x x' : ClassSpace X R) (y y' : ClassSpace Y R) (z : ClassSpace Z R) (f : Map X Y) [f.Linear]

namespace CorrespondenceSpace
@[simp] theorem comp_assoc (θ : CorrespondenceSpace Z W R) : (θ ⊚ ψ) ⊚ φ = θ ⊚ ψ ⊚ φ := by
  simp only [comp_def, pull_push_fst, mul_push, push_mul]
  rw [fubini]; simp [Map.prodMap, mul_assoc]
@[simp] theorem transpose_transpose : φᵀᵀ = φ := by simp [transpose_def]
@[simp] theorem transpose_comp : (ψ ⊚ φ)ᵀ = φᵀ ⊚ ψᵀ := by simp [transpose_def, comp_def, pull_push_fst, Map.prodMap, mul_comm]
@[simp] theorem app_comp : app (ψ ⊚ φ) x = app ψ (app φ x) := by
  simp only [app_def, push_snd, pull_mul, comp_def, pull_push_fst, mul_push]
  simp only [push_mul]
  rw [fubini]; simp [Map.prodMap, mul_assoc]
theorem comp_push (g : Map V X) (f : Map V Y) [g.Linear] [f.Linear] (v : ClassSpace V R) :
    ψ ⊚ push (g.pair f) v = push (g.prodMap (.id Z)) (pull (f.prodMap (.id Z)) ψ * pull (fst ..) v) := by
  have := pull_push_of_iso ((((X.fst Z).comp (fst _ Y)).pair (snd ..)).pair ((snd ..).comp (fst ..)))
    ((((fst ..).comp (fst ..)).pair (snd ..)).pair ((snd ..).comp (fst ..))) (g.pair f) v
  simp only [Map.fst_pair] at this
  simp [comp_def, this, mul_push, push_push, Map.prodMap]

@[simp] theorem transpose_box : (x ⊠ y)ᵀ = y ⊠ x := by simp [transpose_def, cross_eq_mul, mul_comm]
@[simp] theorem transpose_mul : (φ * φ')ᵀ = φᵀ * φ'ᵀ := by simp [transpose_def]
theorem transpose_eq_push : φᵀ = push ((X.snd Y).pair (X.fst Y)) φ := (transpose_def φ).trans (push_eq_pull (by simp) (by simp) _).symm
theorem transpose_push (g : Map V X) (f : Map V Y) [g.Linear] [f.Linear] (v : ClassSpace V R) : (push (g.pair f) v)ᵀ = push (f.pair g) v := by
  simp [transpose_eq_push, push_push]
@[simp] theorem transpose_mult : (mult x)ᵀ = mult x := by rw [mult_def, transpose_push]
@[simp] theorem transpose_Δ : (Δ X : CorrespondenceSpace X X R)ᵀ = Δ X := transpose_mult _
theorem transpose_injective : Function.Injective (transpose : CorrespondenceSpace X Y R → _) := Function.LeftInverse.injective transpose_transpose
@[simp] theorem chi_transpose : chi φᵀ = chi φ := by simp [transpose_eq_push]
@[simp] theorem transpose_dot : φᵀ ⬝ φ'ᵀ = φ ⬝ φ' := by rw [dot_def, ← transpose_mul, chi_transpose, dot_def]

theorem dot_box : φ ⬝ (x ⊠ y) = app φ x ⬝ y := by simp [app_def, dot_def, push_mul, cross_eq_mul, mul_assoc]
theorem app_dot : app φ x ⬝ y = x ⬝ app φᵀ y := by rw [dot_comm x, ← dot_box, ← dot_box, ← transpose_dot, transpose_box]
@[simp] theorem app_box : app (x ⊠ y) x' = (x ⬝ x') • y := by
  rw [dot_def, ← push_snd_box, app_def]; simp only [cross_eq_mul, pull_mul]; ring_nf
theorem app_push (g : Map V X) (f : Map V Y) [g.Linear] [f.Linear] (v : ClassSpace V R) : app (push (g.pair f) v) x = push f (v * pull g x) := by
  simp [app_def, push_mul, push_push]
@[simp] theorem app_mult : app (mult x) x' = x * x' := by simp [mult_def, app_push]
@[simp] theorem app_Δ : app (Δ X) x = x := by simp [Δ]
@[simp] theorem app_graph : app (graph f) x = push f x := by simp [graph, app_push]
@[simp] theorem app_transpose_graph : app (graph f)ᵀ y = pull f y := by simp [graph, transpose_push, app_push]

@[simp] theorem comp_box : ψ ⊚ (x ⊠ y) = x ⊠ app ψ y := by
  simp [comp_def, cross_eq_mul, app_def, push_snd, pull_push_fst, mul_push, Map.prodMap, mul_left_comm]
@[simp] theorem box_comp : (y ⊠ z) ⊚ φ = app φᵀ y ⊠ z := transpose_injective (by simp)
theorem comp_mult : φ ⊚ mult x = pull (X.fst Y) x * φ := by simp [mult_def, comp_push, Map.prodMap, mul_comm]
theorem mult_comp : mult y ⊚ φ = pull (X.snd Y) y * φ := transpose_injective <| by
  rw [transpose_comp, transpose_mult, comp_mult]; simp [transpose_def]
@[simp] theorem comp_Δ : φ ⊚ Δ X = φ := by simp [Δ, comp_mult]
@[simp] theorem Δ_comp : Δ Y ⊚ φ = φ := by simp [Δ, mult_comp]
theorem mult_mul : mult (x * x') = mult x ⊚ mult x' := by rw [mult_comp]; simp [mult_def, mul_push]
theorem comp_graph : ψ ⊚ graph f = pull (f.prodMap (.id Z)) ψ := by simp [graph, comp_push, Map.prodMap]
theorem comp_transpose_graph (φ : CorrespondenceSpace X Z R) : φ ⊚ (graph f)ᵀ = push (f.prodMap (.id Z)) φ := by simp [graph, transpose_push, comp_push, Map.prodMap]
theorem graph_comp (φ : CorrespondenceSpace W X R) : graph f ⊚ φ = push ((Map.id W).prodMap f) φ := transpose_injective <| by
  rw [transpose_comp, comp_transpose_graph]; simp [transpose_eq_push, push_push, Map.prodMap]
theorem transpose_graph_comp (φ : CorrespondenceSpace W Y R) : (graph f)ᵀ ⊚ φ = pull ((Map.id W).prodMap f) φ := transpose_injective <| by
  rw [transpose_comp, transpose_transpose, comp_graph]; simp [transpose_def, Map.prodMap]
theorem graph_comp_graph (g : Map Y Z) [g.Linear] : graph g ⊚ graph f = (graph (g.comp f) : CorrespondenceSpace X Z R) := by rw [graph_comp]; simp [graph, push_push]
theorem mult_push : mult (push f x) = graph f ⊚ mult x ⊚ (graph f)ᵀ := by simp [graph_comp, comp_transpose_graph, mult_def, push_push]
theorem mult_comp_graph : mult y ⊚ graph f = graph f ⊚ mult (pull f y) := by rw [mult_comp, comp_mult]; simp [graph, mul_push]

theorem dot_eq_trace : φ ⬝ φ' = trace (φᵀ ⊚ φ') := by simp [dot_def, trace_def, comp_def, pull_push_fst, transpose_def]
@[simp] theorem trace_transpose (φ : CorrespondenceSpace X X R) : trace φᵀ = trace φ := by simp [trace_def, transpose_def]
theorem trace_comm (ψ : CorrespondenceSpace Y X R) : trace (ψ ⊚ φ) = trace (φ ⊚ ψ) := by
  have := transpose_dot φᵀ ψ
  rwa [dot_comm, dot_eq_trace, dot_eq_trace, transpose_transpose, transpose_transpose] at this
@[simp] theorem trace_box : trace (x ⊠ x') = x ⬝ x' := by simp [trace_def, dot_def]

theorem push_mul_push (F : ClassSpace (W.prod Y) R) (G : ClassSpace (W.prod Z) R) : push (W.fst Y) F * push (W.fst Z) G =
    push (W.fst (Y.prod Z)) (pull ((Map.id W).prodMap (fst ..)) F * pull ((Map.id W).prodMap (snd ..)) G) := by
  rw [push_mul, push_fst_prod]; simp [pull_push_fst, mul_push, Map.prodMap]

variable (α α' : CorrespondenceSpace X' Y' R) (β : CorrespondenceSpace Y' Z' R)
@[simp] theorem tensor_comp_tensor : (ψ ⊛ β) ⊚ (φ ⊛ α) = ψ ⊚ φ ⊛ β ⊚ α := by
  simp [comp_def, tensor_def, pull_push_fst, push_mul_push, Map.prodMap]; ring_nf
@[simp] theorem transpose_tensor : (φ ⊛ α)ᵀ = φᵀ ⊛ αᵀ := by simp [transpose_def, tensor_def]
@[simp] theorem trace_tensor (φ : CorrespondenceSpace X X R) (ψ : CorrespondenceSpace Y Y R) : trace (φ ⊛ ψ) = trace φ * trace ψ := by
  simp only [trace_def, ← chi_box (.sites k R)]; simp [tensor_def, cross_eq_mul]
@[simp] theorem app_tensor (c : CorrespondenceSpace X X' R) : app (φ ⊛ α) c = α ⊚ c ⊚ φᵀ := by
  simp only [comp_def, pull_push_fst, mul_push]
  rw [app_def, push_snd, push_fst_prod, fubini]
  simp [tensor_def, transpose_def]; ring_nf
theorem tensor_eq_push : φ ⊛ α = push (((X.fst Y).prodMap (X'.fst Y')).pair ((snd ..).prodMap (snd ..))) (φ ⊠ α) := by
  rw [push_eq_pull (g := ((X.fst X').prodMap (Y.fst Y')).pair ((snd ..).prodMap (snd ..))) (by simp) (by simp), pull_pair_box, tensor_def]
@[simp] theorem mult_tensor_mult : mult x ⊛ mult y = mult (x ⊠ y) := by simp [tensor_eq_push, mult_def, ← push_box, push_push]
@[simp] theorem box_tensor_box (x' : ClassSpace X' R) (y' : ClassSpace Y' R) : (x ⊠ y) ⊛ (x' ⊠ y') = (x ⊠ x') ⊠ (y ⊠ y') := by simp [tensor_def, cross_eq_mul]; ring
@[simp] theorem mult_one : mult (1 : ClassSpace X R) = Δ X := rfl
@[simp] theorem graph_id : graph (.id X) = (Δ X : CorrespondenceSpace X X R) := Δ_def.symm
@[simp] theorem Δ_tensor_Δ : (Δ X : CorrespondenceSpace X X R) ⊛ Δ Y = Δ (X.prod Y) := by rw [Δ, Δ, mult_tensor_mult]; simp [cross_eq_mul]
@[simp] theorem Δ_dot (φ : CorrespondenceSpace X X R) : Δ X ⬝ φ = trace φ := by simp [dot_eq_trace]
@[simp] theorem dot_Δ (φ : CorrespondenceSpace X X R) : φ ⬝ Δ X = trace φ := by simp [dot_eq_trace]
theorem comp_dot (θ : CorrespondenceSpace X Z R) : ψ ⊚ φ ⬝ θ = φ ⬝ ψᵀ ⊚ θ := by simp [dot_eq_trace]
theorem comp_dot' (θ : CorrespondenceSpace X Z R) : ψ ⊚ φ ⬝ θ = ψ ⬝ θ ⊚ φᵀ := by rw [← transpose_dot, transpose_comp, comp_dot, ← transpose_dot]; simp
theorem trace_graph (f : Map X X) [f.Linear] : trace (graph f : CorrespondenceSpace X X R) = chi (pull ((Map.id X).pair f) (Δ X : CorrespondenceSpace X X R)) := by
  rw [← dot_Δ, graph, push_dot, dot_def, one_mul]
theorem pull_prodMap (g : Map X' Y') [g.Linear] (c : CorrespondenceSpace Y Y' R) : pull (f.prodMap g) c = (graph g)ᵀ ⊚ c ⊚ graph f := by
  simp [comp_graph, transpose_graph_comp, Map.prodMap]
theorem push_prodMap (g : Map X' Y') [g.Linear] (c : CorrespondenceSpace X X' R) : push (f.prodMap g) c = graph g ⊚ c ⊚ (graph f)ᵀ := by
  simp [graph_comp, comp_transpose_graph, Map.prodMap]
end CorrespondenceSpace

namespace IsProj
open CorrespondenceSpace
protected theorem Δ : IsProj (Δ X : CorrespondenceSpace X X R) := ⟨by simp, by simp⟩
variable {e p : CorrespondenceSpace X X R} (he : IsProj e) (hp : IsProj p)
include he
protected theorem tensor {f : CorrespondenceSpace Y Y R} (h : IsProj f) : IsProj (e ⊛ f) := ⟨by simp [he.idem, h.idem], by simp [he.symm, h.symm]⟩
theorem idem' (φ : CorrespondenceSpace Y X R) : e ⊚ e ⊚ φ = e ⊚ φ := by rw [← comp_assoc, he.idem]
theorem left {φ : CorrespondenceSpace X Y R} (h : φ ⊚ e = φ) : e ⊚ φᵀ = φᵀ := by rw [← he.symm, ← transpose_comp, h]
theorem right {φ : CorrespondenceSpace Y X R} (h : e ⊚ φ = φ) : φᵀ ⊚ e = φᵀ := by rw [← he.symm, ← transpose_comp, h]
include hp
theorem flip (h : e ⊚ p = p) : p ⊚ e = p := hp.symm ▸ he.right h
theorem sub (h : e ⊚ p = p) : IsProj (e - p) := ⟨by simp [he.idem, hp.idem, h, he.flip hp h], by simp [he.symm, hp.symm]⟩
theorem sub_comp (h : e ⊚ p = p) (φ : CorrespondenceSpace Y X R) : (e - p) ⊚ e ⊚ φ = (e - p) ⊚ φ := by rw [← comp_assoc]; simp [he.idem, he.flip hp h]
end IsProj
end GaussianCohomology
