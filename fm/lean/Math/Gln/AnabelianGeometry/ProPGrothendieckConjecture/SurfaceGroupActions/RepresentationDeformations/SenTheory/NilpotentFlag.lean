import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Matrix

section
variable {F ι Γ : Type} [Field F] [Fintype ι] [DecidableEq ι]

def killedByProducts (n : Γ → Matrix ι ι F) (m : ℕ) : Submodule F (ι → F) :=
  ⨅ (l : List Γ) (_ : l.length = m), LinearMap.ker (Matrix.toLin' (l.map n).prod)

lemma mem_killedByProducts_iff {n : Γ → Matrix ι ι F} {m : ℕ} {v : ι → F} :
    v ∈ killedByProducts n m ↔ ∀ l : List Γ, l.length = m → (l.map n).prod *ᵥ v = 0 := by
  simp [killedByProducts, Submodule.mem_iInf, Matrix.toLin'_apply]

lemma killedByProducts_zero (n : Γ → Matrix ι ι F) : killedByProducts n 0 = ⊥ := by
  ext v
  rw [mem_killedByProducts_iff, Submodule.mem_bot]
  constructor
  · intro h; simpa using h [] rfl
  · rintro rfl l _; simp

lemma killedByProducts_mono (n : Γ → Matrix ι ι F) (m : ℕ) : killedByProducts n m ≤ killedByProducts n (m + 1) := by
  intro v hv
  rw [mem_killedByProducts_iff] at hv ⊢
  intro l hl
  cases l with
  | nil => simp at hl
  | cons a l =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hv l (by simpa using hl), Matrix.mulVec_zero]

lemma killedByProducts_step (n : Γ → Matrix ι ι F) (m : ℕ) (s : Γ) (v : ι → F) (hv : v ∈ killedByProducts n (m + 1)) :
    n s *ᵥ v ∈ killedByProducts n m := by
  rw [mem_killedByProducts_iff] at hv ⊢
  intro l hl
  have := hv (l ++ [s]) (by simp [hl])
  rw [List.map_append, List.prod_append] at this
  simpa [Matrix.mulVec_mulVec] using this

def isBasisOfKilledByProducts (n : Γ → Matrix ι ι F) (m : ℕ) (S : Set (ι → F)) : Prop :=
  LinearIndepOn F id S ∧ S ⊆ killedByProducts n m ∧ (killedByProducts n m : Set (ι → F)) ⊆ Submodule.span F S

lemma exists_isBasisOfKilledByProducts_succ (n : Γ → Matrix ι ι F) (m : ℕ) (S : Set (ι → F)) (h : isBasisOfKilledByProducts n m S) :
    ∃ S', S ⊆ S' ∧ isBasisOfKilledByProducts n (m + 1) S' := by
  obtain ⟨b, hbt, hsb, htb, hli⟩ := exists_linearIndepOn_id_extension h.1
    (h.2.1.trans (killedByProducts_mono n m))
  exact ⟨b, hsb, hli, hbt, htb⟩

lemma isBasisOfKilledByProducts_zero (n : Γ → Matrix ι ι F) : isBasisOfKilledByProducts n 0 ∅ := by
  refine ⟨linearIndepOn_empty F id, Set.empty_subset _, ?_⟩
  rw [killedByProducts_zero]
  intro x hx
  have : x = 0 := hx
  rw [this]
  exact Submodule.zero_mem _

lemma exists_isBasisOfKilledByProducts_chain (n : Γ → Matrix ι ι F) : ∃ S : ℕ → Set (ι → F),
    (∀ m, isBasisOfKilledByProducts n m (S m)) ∧ (∀ m, S m ⊆ S (m + 1)) ∧ S 0 = ∅ := by
  let f : (m : ℕ) → {S : Set (ι → F) // isBasisOfKilledByProducts n m S} := fun m =>
    Nat.rec (motive := fun m => {S : Set (ι → F) // isBasisOfKilledByProducts n m S}) ⟨∅, isBasisOfKilledByProducts_zero n⟩
      (fun m T => ⟨Classical.choose (exists_isBasisOfKilledByProducts_succ n m T.1 T.2), (Classical.choose_spec (exists_isBasisOfKilledByProducts_succ n m T.1 T.2)).2⟩) m
  refine ⟨fun m => (f m).1, fun m => (f m).2, fun m => ?_, rfl⟩
  exact (Classical.choose_spec (exists_isBasisOfKilledByProducts_succ n m (f m).1 (f m).2)).1

end
end ProPGrothendieck.SurfaceGroupOuterActions.C

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Matrix
section
variable {F ι Γ : Type} [Field F] [Fintype ι] [DecidableEq ι]

lemma exists_basis_strictly_triangular_of_prod_eq_zero (n : Γ → Matrix ι ι F) (N : ℕ) (h : ∀ l : List Γ, l.length = N → (l.map n).prod = 0) :
    ∃ (b : Module.Basis ι F (ι → F)) (k : ι → Fin N), ∀ s i j, ¬ k i < k j → b.repr (n s *ᵥ b j) i = 0 := by
  classical
  obtain ⟨S, hS, hmono, h0⟩ := exists_isBasisOfKilledByProducts_chain n
  have KN : killedByProducts n N = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_killedByProducts_iff]
    intro l hl
    simp [h l hl]
  have monoS : Monotone S := monotone_nat_of_le_succ hmono
  have hsp : ⊤ ≤ Submodule.span F (Set.range (fun x : S N => (x : ι → F))) := by
    intro x _
    have hx := (hS N).2.2 (show x ∈ (killedByProducts n N : Set (ι → F)) by rw [KN]; trivial)
    rwa [Subtype.range_coe]
  let b0 : Module.Basis (S N) F (ι → F) := Module.Basis.mk (hS N).1 hsp
  have hb0 : ∀ x : S N, b0 x = x.1 := fun x => Module.Basis.mk_apply _ _ _
  have hN : ∀ x : S N, (x : ι → F) ∈ S (N - 1 + 1) := by
    intro x
    have hN0 : N ≠ 0 := by
      rintro rfl
      exact ((Set.eq_empty_iff_forall_notMem.mp h0) _ x.2).elim
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]
    exact x.2
  let lv : S N → ℕ := fun x => sInf {m | (x : ι → F) ∈ S (m + 1)}
  have lv_spec : ∀ x, (x : ι → F) ∈ S (lv x + 1) := fun x =>
    Nat.sInf_mem (s := {m | (x : ι → F) ∈ S (m + 1)}) ⟨N - 1, hN x⟩
  have lv_le : ∀ x, lv x ≤ N - 1 := fun x => Nat.sInf_le (hN x)
  have lv_lt : ∀ x, lv x < N := by
    intro x
    have := lv_le x
    have h1 : (x : ι → F) ∈ S (N - 1 + 1) := hN x
    by_cases hN0 : N = 0
    · subst hN0
      exact ((Set.eq_empty_iff_forall_notMem.mp h0) _ x.2).elim
    · omega
  have lv_min : ∀ x y : S N, (y : ι → F) ∈ S (lv x) → lv y < lv x := by
    intro x y hy
    rcases hx : lv x with _ | m
    · rw [hx, h0] at hy
      exact absurd hy (Set.notMem_empty _)
    · rw [hx] at hy
      have : lv y ≤ m := Nat.sInf_le hy
      omega
  let e : S N ≃ ι := b0.indexEquiv (Pi.basisFun F ι)
  refine ⟨b0.reindex e, fun i => ⟨lv (e.symm i), lv_lt _⟩, fun s i j hij => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
  set x := e.symm j
  set y := e.symm i
  have hyx : ¬ lv y < lv x := by simpa [Fin.lt_def] using hij
  have hmem : n s *ᵥ b0 x ∈ Submodule.span F (S (lv x)) := by
    rw [hb0]
    apply (hS (lv x)).2.2
    exact killedByProducts_step n (lv x) s _ ((hS (lv x + 1)).2.1 (lv_spec x))
  have hle : Submodule.span F (S (lv x)) ≤
      LinearMap.ker ((Finsupp.lapply y) ∘ₗ b0.repr.toLinearMap) := by
    rw [Submodule.span_le]
    intro z hz
    have hzB : z ∈ S N := monoS (Nat.le_of_lt (lv_lt x)) hz
    have hz' : z = b0 ⟨z, hzB⟩ := (hb0 ⟨z, hzB⟩).symm
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lapply_apply, LinearEquiv.coe_coe]
    rw [hz', Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    intro hzy
    apply hyx
    apply lv_min x y
    rw [← hzy]
    exact hz
  have := hle hmem
  simpa using this

end
end ProPGrothendieck.SurfaceGroupOuterActions.C
