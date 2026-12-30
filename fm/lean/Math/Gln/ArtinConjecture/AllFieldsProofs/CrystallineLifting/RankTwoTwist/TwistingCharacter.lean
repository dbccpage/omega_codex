import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RankTwoTwist.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open PadicHodge
open scoped Matrix TensorProduct Classical

noncomputable section
namespace ArtinAllFieldsProofs.RankTwoTwistBlock

variable {p : ℕ} [Fact p.Prime]

theorem R0_open : IsOpen ((R0 p).fixingSubgroup : Set (Γ p)) := by
  obtain ⟨y, b, c, hy, sp⟩ := ArtinSoluble.L.Loc.Quad.exists_gen p
  have : FiniteDimensional ℚ_[p] (R0 p) := by
    rw [R0_eq]
    exact Module.finite_of_finrank_pos (by rw [hy.finrank sp]; exact two_pos)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem twistingCharacter_crystalline_weight {χ u : Γ p → (Qp p)ˣ}
    (hc : Crys (R0 p).fixingSubgroup (c1 χ))
    (hw : ∀ γ, HasHT (R0 p).fixingSubgroup (c1 χ) γ {if γ ∈ (R0 p).fixingSubgroup then -1 else 0})
    (hu : IsCrystallineCharacterOfWeight₂ (R0 p).fixingSubgroup u fun _ => 0) {s : Γ p} (hs : s ∉ (R0 p).fixingSubgroup) (h k : ℤ) :
    IsCrystallineCharacterOfWeight₂ (R0 p).fixingSubgroup (fun g => epsL g ^ h * u g * ((χ g * (χ (s⁻¹ * g * s))⁻¹) ^ k)⁻¹)
      fun γ => if γ ∈ (R0 p).fixingSubgroup then -h + k else -h - k := by
  have C : IsCrystallineCharacterOfWeight₂ (R0 p).fixingSubgroup χ fun γ => if γ ∈ (R0 p).fixingSubgroup then -1 else 0 := ⟨hc, hw⟩
  refine ((((IsCrystallineCharacterOfWeight₂.eps hc.1.1).zpow h).mul hu).mul
    ((C.mul (C.conj s fun g hg => conj_mem s hg).inv).zpow k).inv).of_eq (fun _ => rfl) fun γ => ?_
  by_cases hg : γ ∈ (R0 p).fixingSubgroup <;> simp [mem_mul_iff hs, hg] <;> ring

theorem ends_outer {M : ℕ} {i : Fin (M + 2)} (h : i = 0 ∨ i = Fin.last (M + 1)) :
    ends M i = .inl (if i = 0 then 0 else 1) := by
  apply (ends M).symm.injective
  rw [Equiv.symm_apply_apply, ends_symm]
  rcases h with rfl | rfl <;> simp [endsInv]

theorem ends_middle {M : ℕ} {i : Fin (M + 2)} (h : ¬(i = 0 ∨ i = Fin.last (M + 1))) :
    ∃ m : Fin M, ends M i = .inr m ∧ m.succ.castSucc = i := by
  obtain ⟨q, rfl⟩ := (ends M).symm.surjective i
  rcases q with u | m
  · refine absurd ?_ h
    rw [ends_symm]
    fin_cases u <;> simp [endsInv]
  · exact ⟨m, by simp, (ends_symm M (.inr m)).symm⟩

theorem block_apply {M : ℕ} {F : Type} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F) (d : Fin (M + 2) → F)
    (i j : Fin (M + 2)) :
    (Matrix.fromBlocks A 0 0 (Matrix.diagonal fun m : Fin M => d m.succ.castSucc)).submatrix (ends M) (ends M) i j =
      if (i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1)) then
        A (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
      else if i = j then d i else 0 := by
  rw [Matrix.submatrix_apply]
  by_cases hi : i = 0 ∨ i = Fin.last (M + 1) <;> by_cases hj : j = 0 ∨ j = Fin.last (M + 1)
  · rw [if_pos ⟨hi, hj⟩, ends_outer hi, ends_outer hj, Matrix.fromBlocks_apply₁₁]
  · obtain ⟨m, em, -⟩ := ends_middle hj
    rw [if_neg (fun t => hj t.2), if_neg (by rintro rfl; exact hj hi), ends_outer hi, em,
      Matrix.fromBlocks_apply₁₂]
    rfl
  · obtain ⟨m, em, -⟩ := ends_middle hi
    rw [if_neg (fun t => hi t.1), if_neg (by rintro rfl; exact hi hj), ends_outer hj, em,
      Matrix.fromBlocks_apply₂₁]
    rfl
  · obtain ⟨m, em, rfl⟩ := ends_middle hi
    obtain ⟨l, el, rfl⟩ := ends_middle hj
    rw [if_neg (fun t => hi t.1), em, el, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
    by_cases e : m = l
    · subst e; simp
    · rw [if_neg e, if_neg fun t => e (Fin.succ_injective _ (Fin.castSucc_injective _ t))]

def V0 {M : ℕ} (θ : Γ p → (Qp p)ˣ) (ρ : LRep p 2) (d : Fin (M + 2) → Γ p → (Qp p)ˣ) : LRep p (M + 2) :=
  fun g => bs (ends M) (sm (θ g) (ρ g)) (dgL (fun m : Fin M => d m.succ.castSucc) g)

theorem twistedBlockRep_apply {M : ℕ} (θ : Γ p → (Qp p)ˣ) (ρ : LRep p 2) (d : Fin (M + 2) → Γ p → (Qp p)ˣ) (g : Γ p)
    (i j : Fin (M + 2)) : (V0 θ ρ d g).val i j =
      if (i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1)) then
        (θ g : Qp p) * (ρ g).val (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
      else if i = j then (d i g : Qp p) else 0 :=
  (block_apply (sm (θ g) (ρ g)).val (fun i => (d i g : Qp p)) i j).trans (by simp [scalarMul_generalLinear_val])

theorem twist_block {M : ℕ} {H : Subgroup (Γ p)} {θ : Γ p → (Qp p)ˣ} {ρ : LRep p 2}
    {d : Fin (M + 2) → Γ p → (Qp p)ˣ} {a : Γ p → ℤ} {b : Fin (M + 2) → Γ p → ℤ} {τ : LRep p (M + 2)}
    (hρ : Crys H ρ) (hθ : IsCrystallineCharacterOfWeight₂ H θ a) (hd : ∀ i : Fin M, IsCrystallineCharacterOfWeight₂ H (d i.succ.castSucc) (b i.succ.castSucc))
    (e : ∀ g ∈ H, τ g = V0 θ ρ d g) :
    Crys H τ ∧ ∀ γ A, HasHT H ρ γ A → HasHT H τ γ (A.map (· + a γ) +
      Finset.univ.val.map fun m : Fin M => b m.succ.castSucc γ) := by
  obtain ⟨c1', w1⟩ := tw hρ hθ
  obtain ⟨c2, w2⟩ := crystalline_and_hodgeTate_diagonal_characters hρ.1.1 hd
  have h : ∀ g ∈ H, (τ g).val = (Matrix.fromBlocks (sm (θ g) (ρ g)).val 0 0
      (dgL (fun m : Fin M => d m.succ.castSucc) g).val).submatrix (ends M) (ends M) := fun g hg => by
    rw [e g hg]; rfl
  have c := crys_block (ρ := fun g => sm (θ g) (ρ g)) h c1' c2
  exact ⟨c, fun γ A hA => ht_block (ρ := fun g => sm (θ g) (ρ g)) h (isHodgeTateLocal_of_crystalline_rep c1') (isHodgeTateLocal_of_crystalline_rep c2)
    (isHodgeTateLocal_of_crystalline_rep c) (w1 γ A hA) (w2 γ)⟩

end ArtinAllFieldsProofs.RankTwoTwistBlock
