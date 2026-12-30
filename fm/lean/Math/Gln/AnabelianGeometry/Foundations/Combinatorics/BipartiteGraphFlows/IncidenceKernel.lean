import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.BipartiteIncidenceKernel

variable {K : Type} [Field K] {E V V' : Type} [Fintype E] [Fintype V] [Fintype V']

def inc (a : E → V) (a' : E → V') : Matrix (V ⊕ V') E K :=
  Matrix.of fun x e => Sum.elim (fun v => if a e = v then (1 : K) else 0) (fun v' => if a' e = v' then (1 : K) else 0) x

theorem inc_mulVec_inl (a : E → V) (a' : E → V') (s : E → K) (v : V) :
    (Matrix.mulVec (inc a a') s) (Sum.inl v) = ∑ e with a e = v, s e := by
  simp [inc, Matrix.mulVec, dotProduct, Finset.sum_filter, ite_mul]

theorem inc_mulVec_inr (a : E → V) (a' : E → V') (s : E → K) (v : V') :
    (Matrix.mulVec (inc a a') s) (Sum.inr v) = ∑ e with a' e = v, s e := by
  simp [inc, Matrix.mulVec, dotProduct, Finset.sum_filter, ite_mul]

theorem vecMul_inc (a : E → V) (a' : E → V') (c : V ⊕ V' → K) (e : E) :
    (Matrix.vecMul c (inc a a')) e = c (Sum.inl (a e)) + c (Sum.inr (a' e)) := by
  simp [inc, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_ite]


def Conn (a : E → V) (a' : E → V') : Prop :=
  ∀ (S : Set V) (S' : Set V'), (∀ e, a e ∈ S ↔ a' e ∈ S') → (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ)

def wv : V ⊕ V' → K := Sum.elim (fun _ => -1) (fun _ => 1)

theorem ker_eq (a : E → V) (a' : E → V') (hc : Conn a a') (v0 : V') :
    LinearMap.ker (Matrix.transpose (inc (K := K) a a')).mulVecLin = K ∙ (wv : V ⊕ V' → K) := by
  apply le_antisymm
  · intro c hc0
    have hcz : ∀ e, c (Sum.inl (a e)) + c (Sum.inr (a' e)) = 0 := by
      intro e
      have := congrFun (LinearMap.mem_ker.mp hc0) e
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, vecMul_inc] at this
      simpa using this
    set l := c (Sum.inr v0)
    have h := hc {v | c (Sum.inl v) = -l} {v' | c (Sum.inr v') = l} (by
      intro e
      have h1 : c (Sum.inl (a e)) = - c (Sum.inr (a' e)) := eq_neg_of_add_eq_zero_left (hcz e)
      simp only [Set.mem_setOf_eq, h1, neg_inj])
    rcases h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h2 ▸ (show v0 ∈ {v' | c (Sum.inr v') = l} from rfl)) (Set.notMem_empty v0)
    · rw [Submodule.mem_span_singleton]
      refine ⟨l, funext fun x => ?_⟩
      rcases x with v | v
      · have : v ∈ {v | c (Sum.inl v) = -l} := h1 ▸ Set.mem_univ v
        simp [wv, this.symm]
      · have : v ∈ {v' | c (Sum.inr v') = l} := h2 ▸ Set.mem_univ v
        simp [wv, this.symm]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show _ ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    funext e
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, vecMul_inc]
    simp [wv]


theorem part1 (p : ℕ) [Fact p.Prime] (a : E → V) (a' : E → V') (hc : Conn a a') (hne : Nonempty V') : ∃ t : ℕ,
    t + Fintype.card V + Fintype.card V' = Fintype.card E + 1 ∧
    Nat.card {s : E → ZMod p // (∀ v, ∑ e with a e = v, s e = 0) ∧ ∀ v, ∑ e with a' e = v, s e = 0} = p ^ t ∧
    (AddSubgroup.closure {s : E → ZMod p | (∃ c, s = c ∘ a) ∨ ∃ c, s = c ∘ a'}).index = p ^ t := by
  obtain ⟨v0⟩ := hne
  set B := inc (K := ZMod p) a a' with hB
  have hw : (wv : V ⊕ V' → ZMod p) ≠ 0 := by
    intro h
    have := congrFun h (Sum.inr v0)
    simp [wv] at this
  have hk : Module.finrank (ZMod p) (LinearMap.ker (Matrix.transpose B).mulVecLin) = 1 := by
    rw [hB, ker_eq a a' hc v0]; exact finrank_span_singleton hw
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.transpose B).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrk : Module.finrank (ZMod p) (LinearMap.range (Matrix.transpose B).mulVecLin) = B.rank :=
    Matrix.rank_transpose B
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have hrk' : B.rank = Module.finrank (ZMod p) (LinearMap.range B.mulVecLin) := rfl
  refine ⟨Module.finrank (ZMod p) (LinearMap.ker B.mulVecLin), by omega, ?_, ?_⟩
  · have he : {s : E → ZMod p // (∀ v, ∑ e with a e = v, s e = 0) ∧ ∀ v, ∑ e with a' e = v, s e = 0} ≃
        LinearMap.ker B.mulVecLin := Equiv.subtypeEquivRight (fun s => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Sum.forall]
      simp only [hB, inc_mulVec_inl, inc_mulVec_inr, Pi.zero_apply])
    rw [Nat.card_congr he, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  · have hcl : AddSubgroup.closure {s : E → ZMod p | (∃ c, s = c ∘ a) ∨ ∃ c, s = c ∘ a'} =
        (LinearMap.range (Matrix.transpose B).mulVecLin).toAddSubgroup := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        rintro s (⟨c, rfl⟩ | ⟨c, rfl⟩)
        · refine ⟨Sum.elim c 0, funext fun e => ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hB, vecMul_inc]; simp
        · refine ⟨Sum.elim 0 c, funext fun e => ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hB, vecMul_inc]; simp
      · rintro s ⟨c, rfl⟩
        have : (Matrix.transpose B).mulVecLin c = (c ∘ Sum.inl) ∘ a + (c ∘ Sum.inr) ∘ a' := by
          funext e
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, hB, vecMul_inc]; rfl
        rw [this]
        exact add_mem (AddSubgroup.subset_closure (Or.inl ⟨_, rfl⟩))
          (AddSubgroup.subset_closure (Or.inr ⟨_, rfl⟩))
    rw [hcl]
    have hm := AddSubgroup.card_mul_index (LinearMap.range (Matrix.transpose B).mulVecLin).toAddSubgroup
    have hc1 : Nat.card (LinearMap.range (Matrix.transpose B).mulVecLin).toAddSubgroup = p ^ B.rank := by
      rw [← hrk]
      exact (Module.natCard_eq_pow_finrank (K := ZMod p)
        (V := LinearMap.range (Matrix.transpose B).mulVecLin)).trans (by rw [Nat.card_zmod])
    have hc2 : Nat.card (E → ZMod p) = p ^ (B.rank + Module.finrank (ZMod p) (LinearMap.ker B.mulVecLin)) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Module.finrank_fintype_fun_eq_card, hrk', h2]
    rw [hc1, hc2, pow_add] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) hm

end PadicSections.G.BipartiteIncidenceKernel
