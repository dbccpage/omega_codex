import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.Invariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section ct
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def eBlk (i : ℕ) : RamanujanSelberg.Blk n i ≃ E n i (n - 1) where
  toFun q := ⟨q.1, q.2.1, q.2.2, by have := q.1.2.isLt; omega⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem uE_comp_eBlk_symm (i : ℕ) (x : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad K) : uE (fun p => x ((eBlk i).symm p)) = RamanujanSelberg.uni x := by
  apply Units.ext; ext a b
  show (1 + bE (fun p => x ((eBlk i).symm p)) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) a b = (1 + RamanujanSelberg.blk x) a b
  simp only [Matrix.add_apply, bE, RamanujanSelberg.blk, Matrix.of_apply]
  congr 1
  by_cases h : a.val < i ∧ i ≤ b.val
  · rw [dif_pos ⟨h.1, h.2, by have := b.isLt; omega⟩, dif_pos h]; rfl
  · rw [dif_neg (fun h' => h ⟨h'.1, h'.2.1⟩), dif_neg h]

theorem ct0 (hI : AdelicQuotientIntegralBasics) (hC : CuspConditionAsIntegral) (φ : RamanujanSelberg.G K n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ) (i : ℕ) (hi : 0 < i)
    (hin : i ≤ n - 1) (g : RamanujanSelberg.G K n) : AdelicQuotientIntegral₂ K (fun w : E n i (n - 1) → RamanujanSelberg.Ad K => φ (uE w * g)) = 0 := by
  rw [Iq_comp_equiv hI (eBlk i) (fun w => φ (uE w * g)) (hφ.cont.comp (continuous_blockUnipotent.mul continuous_const))]
  simp only [uE_comp_eBlk_symm]
  exact hC K n φ hφ i hi (by omega) g

def columnRowLexOrder (i k : ℕ) : LinearOrder (E n i k) :=
  LinearOrder.lift' (fun p : E n i k => toLex (p.1.2, p.1.1)) (fun p q h => Subtype.ext (by
    have h' := congrArg ofLex h
    simp only [ofLex_toLex, Prod.mk.injEq] at h'
    exact Prod.ext h'.2 h'.1))

variable {i : ℕ} (j : Fin n) (hij : i < j.val)

theorem cont_sh (y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K) (p : E n i j.val) :
    Continuous (fun w : E n i j.val → RamanujanSelberg.Ad K => sh j w y p) := by
  unfold sh
  refine Continuous.neg ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun c _ => Continuous.mul ?_ continuous_const
  simp only [bE, xw, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem dep_sh (y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K) (p : E n i j.val) (w w' : E n i j.val → RamanujanSelberg.Ad K)
    (hw : ∀ q : E n i j.val, toLex (q.1.2, q.1.1) < toLex (p.1.2, p.1.1) → w q = w' q) : sh j w y p = sh j w' y p := by
  unfold sh
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [columnMatrix_apply]
  split_ifs with hb
  · by_cases hc : c < j
    · congr 1
      simp only [bE, xw, Matrix.of_apply]
      split_ifs with hcond
      · apply hw
        show toLex (c, p.1.1) < toLex (p.1.2, p.1.1)
        rw [hb]; exact Prod.Lex.lt_iff.2 (Or.inl hc)
      · rfl
    · simp [cv, hc]
  · simp

def eq2 : (E n i (j.val - 1) ⊕ {a : Fin n // a < j}) ≃ ({a : Fin n // i ≤ a.val ∧ a < j} ⊕ E n i j.val) where
  toFun t := match t with
    | .inl p => .inr ⟨p.1, p.2.1, p.2.2.1, le_trans p.2.2.2 (Nat.sub_le _ _)⟩
    | .inr a => if h : a.val.val < i then .inr ⟨(a.1, j), h, hij.le, le_rfl⟩ else .inl ⟨a.1, not_lt.1 h, a.2⟩
  invFun t := match t with
    | .inl b => .inr ⟨b.1, b.2.2⟩
    | .inr p => if h : p.1.2 = j then .inr ⟨p.1.1, by rw [Fin.lt_def]; have := p.2.1; omega⟩
        else .inl ⟨p.1, p.2.1, p.2.2.1, by
          have := p.2.2.2; have : p.1.2.val ≠ j.val := fun e => h (Fin.ext e); omega⟩
  left_inv t := by
    rcases t with p | a
    · have : ¬ p.1.2 = j := fun e => by have := p.2.2.2; rw [e] at this; omega
      simp [this]
    · by_cases h : a.val.val < i
      · simp [h]
      · simp [h]
  right_inv t := by
    rcases t with b | p
    · have : ¬ b.1.val < i := not_lt.2 b.2.1
      simp [this]
    · by_cases h : p.1.2 = j
      · have : p.1.1.val < i := p.2.1
        simp [h, this]
        apply Subtype.ext; exact Prod.ext rfl h.symm
      · simp [h]

theorem eq2_inl (w : E n i j.val → RamanujanSelberg.Ad K) (y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K) :
    (fun p => Sum.elim y w (eq2 j hij (Sum.inl p))) = xw j w := rfl

theorem eq2_inr (w : E n i j.val → RamanujanSelberg.Ad K) (y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K) :
    (fun a => Sum.elim y w (eq2 j hij (Sum.inr a))) = yw j hij w y := by
  funext a
  by_cases h : a.val.val < i
  · simp [eq2, yw, h]
  · simp [eq2, yw, h]

end ct
end ArtinGaloisProofs.WhittakerNonvanishing
