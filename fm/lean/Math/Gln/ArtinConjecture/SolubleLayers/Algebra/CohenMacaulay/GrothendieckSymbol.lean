import Mathlib
noncomputable section
open Matrix
namespace ArtinSoluble.Symbol
variable {I A B : Type} [Fintype I] [DecidableEq I] [CommRing A] [CommRing B] (R : I → Subring A)

structure IsCof (u : I → A) (c : Matrix I I A) : Prop where
  mem : ∀ i j k, k ≠ i → c i j ∈ R k
  one : ∀ i, c i ⬝ᵥ u = 1

def triv : AddSubgroup A := ⨆ k, (R k).toAddSubgroup

def kap (c : Matrix I I A) (m : I →₀ ℕ) : A :=
  c.det * MvPowerSeries.coeff m (∏ i, Ring.inverse (1 - ∑ j, MvPowerSeries.C (c i j) * MvPowerSeries.X j))

variable {R} {u : I → A} {c c' : Matrix I I A}

omit [Fintype I] [DecidableEq I] in
theorem mem_triv {k : I} {a : A} (h : a ∈ R k) : a ∈ triv R := AddSubgroup.mem_iSup_of_mem k h

omit [Fintype I] [DecidableEq I] in
theorem mul_mem_triv {g a : A} (hg : ∀ k, g ∈ R k) (h : a ∈ triv R) : g * a ∈ triv R :=
  (iSup_le fun k _ hx => mem_triv (mul_mem (hg k) hx) : triv R ≤ (triv R).comap (AddMonoidHom.mulLeft g)) h

theorem det_mem (S : Subring A) (h : ∀ i j, c i j ∈ S) : c.det ∈ S := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem cramer_one (h : ∀ i, c i ⬝ᵥ u = 1) (r : I → A) : ∑ k, (c.updateRow k r).det = c.det * (r ⬝ᵥ u) := by
  have := congrArg (· ⬝ᵥ u) (mulVec_cramer cᵀ r)
  simp only [mulVec_transpose, ← dotProduct_mulVec, smul_dotProduct, smul_eq_mul, det_transpose] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by rw [cramer_transpose_apply, show (c *ᵥ u) k = 1 from h k, mul_one]

theorem IsCof.update_mem (h : IsCof R u c) {k : I} {r : I → A} (hr : ∀ j, r j ∈ R k) : (c.updateRow k r).det ∈ triv R :=
  mem_triv (k := k) <| det_mem _ fun i j => by
    rw [updateRow_apply]; split_ifs with e
    exacts [hr j, h.mem i j k (Ne.symm e)]

theorem IsCof.mul_det (h : IsCof R u c) (j : I) : u j * c.det ∈ triv R := by
  have := cramer_one h.one (Pi.single j 1)
  rw [single_one_dotProduct, mul_comm] at this
  rw [← this]
  exact sum_mem fun k _ => h.update_mem fun l => by rw [Pi.single_apply]; split_ifs <;> simp

theorem IsCof.det_sub (h : IsCof R u c) (h' : IsCof R u c') : c.det - c'.det ∈ triv R := by
  let d (s : Finset I) : Matrix I I A := .of fun i => if i ∈ s then c' i else c i
  have hd (s) : IsCof R u (d s) := ⟨fun i j k e => by
    change (if i ∈ s then c' i else c i) j ∈ _
    split_ifs; exacts [h'.mem i j k e, h.mem i j k e], fun i => by
    change (if i ∈ s then c' i else c i) ⬝ᵥ u = 1
    split_ifs; exacts [h'.one i, h.one i]⟩
  have key (s) : c.det - (d s).det ∈ triv R := by
    induction s using Finset.induction with
    | empty => rw [show d ∅ = c by ext; simp [d]]; simp
    | insert i s _ ih =>
      have e : d (insert i s) = (d s).updateRow i (c' i) := by
        ext a b; by_cases e : a = i <;> simp [d, e]
      have := cramer_one (hd s).one (c' i)
      rw [h'.one, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← e] at this
      rw [eq_sub_of_add_eq this, ← sub_add]
      exact add_mem ih (sum_mem fun k hk => (hd s).update_mem fun j => h'.mem i j k (Finset.ne_of_mem_erase hk))
  simpa [show d .univ = c' by ext; simp [d]] using key .univ

omit [DecidableEq I] in
theorem IsCof.mul {M : Matrix I I A} (h : IsCof R (M *ᵥ u) c) (hM : ∀ i j k, M i j ∈ R k) : IsCof R u (c * M) :=
  ⟨fun i j k e => sum_mem fun l _ => mul_mem (h.mem i l k e) (hM l j k), fun i => by
    rw [← h.one i, dotProduct_mulVec]; rfl⟩

theorem IsCof.transform {M : Matrix I I A} (h : IsCof R u c) (h' : IsCof R (M *ᵥ u) c') (hM : ∀ i j k, M i j ∈ R k) :
    c.det - M.det * c'.det ∈ triv R := by
  simpa [mul_comm] using h.det_sub (h'.mul hM)

omit [DecidableEq I] in
theorem IsCof.map {S : I → Subring B} (h : IsCof R u c) (f : A →+* B) (hf : ∀ k, ∀ a ∈ R k, f a ∈ S k) :
    IsCof S (f ∘ u) (c.map f) :=
  ⟨fun i j k e => hf k _ (h.mem i j k e), fun i => by rw [← f.map_one, ← h.one i, f.map_dotProduct]; rfl⟩

end ArtinSoluble.Symbol
