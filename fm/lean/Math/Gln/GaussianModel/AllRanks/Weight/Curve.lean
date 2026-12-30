import Gln.GaussianModel.MaassForms.Curve.Sections
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Finset

structure FunField (k : Lin) [Tensor k] (G : HaarGroup) where
  K : Lin
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  P : Type
  [action : MulAction G P]
  [points : Points G P]
  curve : Maass.Curve K G P
  var : curve.Var
  emb : SitedFieldEmbedding k K
  const_iff {ι : Type} [Finite ι] {A : K.Sub ι} : var.const A ↔ ∃ X, emb X = A
  field {ι : Type} [Finite ι] (A : K.Sub ι) : var.field A

attribute [instance] FunField.tensor FunField.complete FunField.rich FunField.action FunField.points
attribute [simp] FunField.field

namespace FunField

variable {k : Lin} [Tensor k] {G : HaarGroup} (F : FunField k G) {ι : Type} [Finite ι] (X : k.Sub ι)

@[simp] theorem const_emb : F.var.const (F.emb X) := F.const_iff.2 ⟨X, rfl⟩
@[simp] theorem bundle_emb : F.var.Subbundle₃ (F.emb X) := (F.var.const_iff.1 (F.const_emb X)).1
@[simp] theorem ht_emb : F.var.ht (F.emb X) = 0 := (F.var.const_iff.1 (F.const_emb X)).2

end FunField

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P}

structure HasZeros (v : C.Var) (N B Y : Ω.Sub Unit) (m D : ℝ) : Prop where
  const : v.const Y
  le : Y ≤ N
  nonneg : 0 ≤ D
  ht_le {R : Set Site} {g : ℕ → Equiv.Perm Site} : On R N → On R B → On R Y → Pairwise (fun a b => Disjoint (g a '' R) (g b '' R)) → ∀ n i : ℕ,
    v.ht ((range n).sup (fun a => perm (g a) B) ⊓ ((range n).inf (fun a => perm (g a) N) ⊓ atLeast (range n) (fun a => perm (g a) Y) (n - i))) ≤
      (rk N - rk B) ^ n * (n * (v.ht B / (rk N - rk B) - m) + i * D)

theorem HasZeros.ht_inf_le {v : C.Var} {N B Y : Ω.Sub Unit} {m D : ℝ} (h : HasZeros v N B Y m D) (l : B < N) :
    v.ht (B ⊓ Y) ≤ v.ht B - (rk N - rk B) * m := by
  obtain ⟨R, c, n, b, y⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and (eventually_on Y)))
  obtain ⟨g, d, -⟩ := exists_copies ℕ Set.countable_empty c c (Set.empty_disjoint R)
  have e : v.ht (perm (g 0) (B ⊓ (N ⊓ Y))) ≤ (rk N - rk B) * (v.ht B / (rk N - rk B) - m) := by
    simpa [atLeast_one] using h.ht_le n b y d.pairwise 1 0
  rwa [v.ht_perm, inf_eq_right.2 h.le, mul_sub _ _ m, mul_div_cancel₀ _ (sub_pos.2 (rk_strictMono l)).ne'] at e

inductive IsJoin (B : Ω.Sub Unit) : ℕ → Ω.Sub Unit → Prop
  | zero : IsJoin B 0 ⊥
  | succ {n A} (g : Equiv.Perm Site) : IsJoin B n A → Indep A (perm g B) → IsJoin B (n + 1) (A ⊔ perm g B)

end Grand
