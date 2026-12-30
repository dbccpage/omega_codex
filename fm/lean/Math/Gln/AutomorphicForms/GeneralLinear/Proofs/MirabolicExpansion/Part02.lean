import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.AveragingRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicExpansionPart1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

section pure
variable {A : Type} [CommRing A] {n i l p : ℕ}

theorem blk_apply (x : Blk n i → A) (a b : Fin n) : blk x a b = if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0 := rfl

theorem uni_apply (x : Blk n i → A) (a b : Fin n) : (uni x).val a b = (if a = b then 1 else 0) + blk x a b := by
  show (1 + blk x) a b = _
  rw [Matrix.add_apply, one_apply]

theorem blk_add (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b
  simp only [blk_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem uni_add (x y : Blk n i → A) : uni (x + y) = uni x * uni y := by
  apply Units.ext
  show 1 + blk (x + y) = (1 + blk x) * (1 + blk y)
  have : (1 + blk x) * (1 + blk y) = 1 + (blk x + blk y) + blk x * blk y := by noncomm_ring
  rw [this, blk_add, blk_mul, add_zero]

def sh (v : Blk n l → A) (x : Blk n i → A) : Blk n i → A := fun q => -(blk x * blk v) q.1.1 q.1.2

theorem blk_cross (h : i ≤ l) (v : Blk n l → A) (x : Blk n i → A) : blk v * blk x = 0 := by
  ext a b
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [blk_apply, blk_apply]
  by_cases h1 : a.val < l ∧ l ≤ c.val
  · have : ¬ (c.val < i ∧ i ≤ b.val) := fun h2 => by omega
    rw [dif_neg this, mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem xv_zero (v : Blk n l → A) (x : Blk n i → A) (a b : Fin n) (e : ¬ (a.val < i ∧ l ≤ b.val)) :
    (blk x * blk v) a b = 0 := by
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [blk_apply, blk_apply]
  by_cases h1 : a.val < i ∧ i ≤ c.val
  · have : ¬ (c.val < l ∧ l ≤ b.val) := fun h2 => e ⟨h1.1, h2.2⟩
    rw [dif_neg this, mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem blk_sh (h : i ≤ l) (v : Blk n l → A) (x : Blk n i → A) : blk (sh v x) = -(blk x * blk v) := by
  ext a b
  rw [blk_apply, neg_apply]
  split_ifs with e
  · rfl
  · rw [xv_zero v x a b (fun e' => e ⟨e'.1, h.trans e'.2⟩), neg_zero]

theorem comm (h : i ≤ l) (v : Blk n l → A) (x : Blk n i → A) : uni v * uni x = uni (x + sh v x) * uni v := by
  apply Units.ext
  show (1 + blk v) * (1 + blk x) = (1 + blk (x + sh v x)) * (1 + blk v)
  rw [blk_add, blk_sh h]
  have e1 : (1 + (blk x + -(blk x * blk v))) * (1 + blk v) = 1 + blk x + blk v - blk x * (blk v * blk v) := by noncomm_ring
  have e2 : (1 + blk v) * (1 + blk x) = 1 + blk x + blk v + blk v * blk x := by noncomm_ring
  rw [e1, e2, blk_cross h, blk_mul, mul_zero, add_zero, sub_zero]

theorem sh_supp (v : Blk n l → A) (x : Blk n i → A) (q : Blk n i) (hq : ¬ l ≤ q.1.2.val) : sh v x q = 0 := by
  rw [sh, xv_zero v x _ _ (fun e => hq e.2), neg_zero]

theorem sh_dep (v : Blk n l → A) (x x' : Blk n i → A) (hx : ∀ q : Blk n i, ¬ l ≤ q.1.2.val → x q = x' q) : sh v x = sh v x' := by
  funext q
  simp only [sh, mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases h1 : c.val < l ∧ l ≤ q.1.2.val
  · congr 1
    rw [blk_apply, blk_apply]
    split_ifs with e
    · exact hx ⟨(q.1.1, c), e⟩ (not_le.2 h1.1)
    · rfl
  · rw [blk_apply v, dif_neg h1, mul_zero, mul_zero]

theorem uni_qs (h : i ≤ p) (ξ : Blk n i → A) : IsUnipotentFromRow p (uni ξ) := by
  intro a b ha _
  show (1 + blk ξ) a b = _
  have : ¬ (a.val < i ∧ i ≤ b.val) := fun e => by omega
  rw [Matrix.add_apply, blk_apply, dif_neg this, add_zero, one_apply]

theorem map_uni {B : Type} [CommRing B] (f : A →+* B) (ξ : Blk n i → A) : GeneralLinearGroup.map f (uni ξ) = uni (f ∘ ξ) := by
  apply Units.ext
  ext a b
  show f ((1 + blk ξ) a b) = (1 + blk (f ∘ ξ)) a b
  rw [Matrix.add_apply, Matrix.add_apply, blk_apply, blk_apply, map_add, one_apply, one_apply]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

def fcol (h : p < n) : Fin p → Blk n p := fun a => ⟨(⟨a.val, a.2.trans h⟩, ⟨p, h⟩), ⟨a.2, le_rfl⟩⟩

theorem mirabolicExpansion_lemma1 (h : p < n) : Function.Injective (fcol h) := by
  intro a b e
  have := congrArg (fun q : Blk n p => q.1.1.val) e
  exact Fin.ext this

theorem uni_col (h : p < n) (x : Blk n p → A) : ∃ y : GL (Fin n) A, IsUnipotentTrivialColumns₂ (p + 1) y ∧ sup p y = 0 ∧ uni x = y * col p (x ∘ fcol h) := by
  refine ⟨uni fun q => if q.1.2.val = p then 0 else x q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    have : ¬ (a.val < p ∧ p ≤ b.val) := fun e => by have : b.val ≤ a.val := hab; omega
    rw [uni_apply, blk_apply, dif_neg this, add_zero]
  · intro a b hb hab
    rw [uni_apply, if_neg hab, zero_add, blk_apply]
    split_ifs with e e'
    · rfl
    · exact absurd (show b.val = p by omega) e'
    · rfl
  · unfold sup
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    split_ifs with e
    · have h1 : ¬ (a.val < p ∧ p ≤ b.val) := fun e' => by omega
      have h2 : a ≠ b := fun e' => by rw [e'] at e; omega
      rw [uni_apply, blk_apply, dif_neg h1, add_zero, if_neg h2]
    · rfl
  · rw [RankinSelbergDefinitions.col, ← uni_add]
    congr 1
    funext q
    by_cases e : q.1.2.val = p
    · simp only [Pi.add_apply, if_pos e, zero_add, Function.comp]
      congr 1
      exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext e))
    · simp only [Pi.add_apply, if_neg e, add_zero]
end pure

section top
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n i l : ℕ}

theorem cont_blk : Continuous fun x : Blk n i → A => blk x := by
  refine continuous_matrix fun a b => ?_
  simp only [blk_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem cont_uni : Continuous fun x : Blk n i → A => (uni x : GL (Fin n) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add cont_blk
  · exact continuous_const.sub cont_blk

theorem cont_col : Continuous fun w : Fin l → A => (col l w : GL (Fin n) A) := by
  refine cont_uni.comp (continuous_pi fun q => ?_)
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem cont_sh (v : Blk n l → A) : Continuous fun x : Blk n i → A => sh v x :=
  continuous_pi fun _ => ((cont_blk.matrix_mul continuous_const).matrix_elem _ _).neg
end top

end GeneralLinearForms.Proofs₂.MirabolicExpansionPart1
