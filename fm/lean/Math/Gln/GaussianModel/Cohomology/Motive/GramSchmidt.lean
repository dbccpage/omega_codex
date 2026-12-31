import Gln.GaussianModel.Cohomology.Motive.CorrespondenceLaws
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {T X Y Z : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth]

namespace Motive
variable {s : CorrespondenceSpace T T R} {e p q : CorrespondenceSpace X X R} {u w : CorrespondenceSpace T X R} {φ ψ : CorrespondenceSpace Y X R}

structure Simple (s : CorrespondenceSpace T T R) : Prop extends IsProj s where
  scalar {x : CorrespondenceSpace T T R} : s ⊚ x = x → xᵀ = x → ∃ c : ℝ, x = c • s
  definite {x : CorrespondenceSpace T T R} : s ⊚ x ⊚ s = x → x ⬝ x = 0 → x = 0

def Copies (s : CorrespondenceSpace T T R) (p : CorrespondenceSpace X X R) : Prop := ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u : ι → CorrespondenceSpace T X R) (c : ι → ℝ),
  (∀ i, u i ⊚ s = u i) ∧ (∀ i j, c i • (u i)ᵀ ⊚ u j = if i = j then s else 0) ∧ p = ∑ i, c i • u i ⊚ (u i)ᵀ

theorem sum_comp_eq {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → CorrespondenceSpace T X R} {c : ι → ℝ} (a : ∀ i, u i ⊚ s = u i)
    (b : ∀ i j, c i • (u i)ᵀ ⊚ u j = if i = j then s else 0) (h : p = ∑ i, c i • u i ⊚ (u i)ᵀ) (j : ι) : p ⊚ u j = u j := by
  have : p ⊚ u j = ∑ i, u i ⊚ (c i • (u i)ᵀ ⊚ u j) := by simp [h]
  simp [this, b, apply_ite, a]

theorem Copies.isProj (h : Copies s p) : IsProj p := by
  obtain ⟨ι, _, _, u, c, a, b, h⟩ := h
  refine ⟨?_, by simp [h]⟩
  nth_rw 2 3 [h]
  simp only [map_sum, map_smul, ← comp_assoc, sum_comp_eq a b h]

theorem Copies.zero : Copies s (0 : CorrespondenceSpace X X R) := ⟨Empty, inferInstance, inferInstance, 0, 0, by simp⟩

theorem Copies.add (hp : Copies s p) (hq : Copies s q) (h : p ⊚ q = 0) : Copies s (p + q) := by
  have ⟨ι, _, _, u, c, a, b, e⟩ := hp
  have ⟨κ, _, _, v, d, a', b', e'⟩ := hq
  have z (i j) : (u i)ᵀ ⊚ v j = 0 := by
    rw [← sum_comp_eq a b e, ← sum_comp_eq a' b' e', transpose_comp, comp_assoc, hp.isProj.symm, ← comp_assoc _ q, h]; simp
  have z' (i j) : (v j)ᵀ ⊚ u i = 0 := transpose_injective (by simp [z])
  exact ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim u v, Sum.elim c d, by simp [a, a', b, b', z, z', e, e']⟩

theorem Simple.line (hs : Simple s) (h : w ⊚ s = w) (n : w ⬝ w ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ Copies s (c • w ⊚ wᵀ) ∧ (c • w ⊚ wᵀ) ⊚ w = w := by
  obtain ⟨c, e⟩ := hs.scalar (x := wᵀ ⊚ w) (by rw [← comp_assoc, hs.left h]) (by simp)
  have n : c ≠ 0 := fun z => n (by simp [dot_eq_trace, e, z])
  exact ⟨c⁻¹, inv_ne_zero n, ⟨Unit, inferInstance, inferInstance, fun _ => w, fun _ => c⁻¹, by simp [h, e, n]⟩, by simp [h, e, n]⟩

def Catches (s : CorrespondenceSpace T T R) (e : CorrespondenceSpace X X R) (φ : CorrespondenceSpace Y X R) : Prop := ∃ p, Copies s p ∧ e ⊚ p = p ∧ (e - p) ⊚ φ = 0

theorem Catches.of_comp (he : IsProj e) : Catches s e (e ⊚ φ) → Catches s e φ :=
  fun ⟨p, a, b, c⟩ => ⟨p, a, b, he.sub_comp a.isProj b φ ▸ c⟩

theorem Catches.of_sub (he : IsProj e) (hp : Copies s p) (h : e ⊚ p = p) (z : (e - p) ⊚ φ = 0) :
    Catches s (e - p) ψ → Catches s e (φ + ψ) := fun ⟨q, a, b, c⟩ => by
  refine ⟨p + q, hp.add a ?_, ?_, ?_⟩
  · rw [← b, ← comp_assoc]; simp [he.flip hp.isProj h, hp.isProj.idem]
  · rw [map_add, h, ← b, ← comp_assoc, map_sub, he.idem, h]
  · rw [← sub_sub, map_add, c, ← (he.sub hp.isProj h).sub_comp a.isProj b, z]; simp

theorem Simple.catches (hs : Simple s) (he : IsProj e) (dual : ∀ u : CorrespondenceSpace T X R, (∀ v, u ⬝ v = 0) → u = 0) (h : u ⊚ s = u) : Catches s e u := by
  have easy {e : CorrespondenceSpace X X R} {u : CorrespondenceSpace T X R} (a : e ⊚ u = u) (h : u ⊚ s = u) (n : u ⬝ u ≠ 0) : Catches s e u := by
    obtain ⟨c, -, p, q⟩ := hs.line h n
    exact ⟨_, p, by rw [map_smul, ← comp_assoc, a], by rw [ContinuousLinearMap.map_sub₂, a, q, sub_self]⟩
  wlog a : e ⊚ u = u generalizing u
  · exact .of_comp he (this (by simp [h]) (he.idem' u))
  obtain rfl | n := eq_or_ne u 0
  · exact ⟨0, .zero, by simp⟩
  by_cases z : u ⬝ u = 0
  swap; exact easy a h z
  obtain ⟨w, a', h', n, m⟩ : ∃ w : CorrespondenceSpace T X R, e ⊚ w = w ∧ w ⊚ s = w ∧ w ⬝ w ≠ 0 ∧ w ⬝ u ≠ 0 := by
    obtain ⟨v, m⟩ := not_forall.1 (mt (dual u) n)
    replace m : e ⊚ v ⊚ s ⬝ u ≠ 0 := by rwa [comp_dot, comp_dot', he.symm, hs.symm, a, h, dot_comm]
    by_cases n : e ⊚ v ⊚ s ⬝ e ⊚ v ⊚ s = 0
    · exact ⟨e ⊚ v ⊚ s + u, by simp [he.idem', hs.idem, a, h, n, z, m, dot_comm u (e ⊚ _)]⟩
    · exact ⟨_, he.idem' _, by simp [hs.idem], n, m⟩
  obtain ⟨c, n, p, -⟩ := hs.line h' n
  have le : e ⊚ (c • w ⊚ wᵀ) = c • w ⊚ wᵀ := by rw [map_smul, ← comp_assoc, a']
  have he' := he.sub p.isProj le
  refine zero_add u ▸ .of_sub he p le (map_zero _) (.of_comp he' (easy (he'.idem' u) (by rw [comp_assoc, h]) fun x => m ?_))
  rw [comp_dot, he'.symm, he'.idem'] at x
  rw [dot_eq_trace, hs.definite (x := wᵀ ⊚ u) (by rw [comp_assoc, h, ← comp_assoc, hs.left h']) (by simpa [a, z, n, comp_dot] using x), map_zero]

end Motive
end GaussianCohomology
