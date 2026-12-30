import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.BasisExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section tri2
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

def IsUpperUnitriangular₅ {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : Prop := (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1
def UTs {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : Prop := (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1 ∨ M i i = -1

theorem mulVec_single_one' {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (j i : Fin n) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem col_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hA : ∀ i : Fin n, A i.succ 0 = 0)
    (hB : ∀ i : Fin n, B i.succ 0 = 0) (i : Fin n) : (A * B) i.succ 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hA, hB]

theorem tri_step {n : ℕ} (Q₀ : GL (Fin (n + 1)) k) {v : Fin (n + 1) → k} (hQ₀ : ∀ i, Q₀.val i 0 = v i)
    (x : GL (Fin (n + 1)) k) (c : k) (hx : x.val *ᵥ v = c • v) (i : Fin (n + 1)) :
    ((Q₀⁻¹ * x * Q₀ : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i 0 =
      if i = 0 then c else 0 := by
  have h1 : Q₀.val *ᵥ Pi.single 0 1 = v := funext fun i => by rw [mulVec_single_one', hQ₀]
  have h2 : (Q₀⁻¹).val *ᵥ v = Pi.single 0 1 := by
    rw [← h1, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have : (Q₀⁻¹ * x * Q₀).val *ᵥ Pi.single 0 1 = c • Pi.single 0 1 := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul, h2]
  have h3 := congrFun this i
  rw [mulVec_single_one'] at h3
  rw [h3]
  by_cases h : i = 0 <;> simp [h, Pi.single_apply]

theorem tri (hp2 : p ≠ 2) : ∀ (n : ℕ) (P : Subgroup (GL (Fin n) k)), Finite P → IsPGroup p P →
    ∀ σ : GL (Fin n) k, σ * σ = 1 → (∀ x ∈ P, σ * x * σ ∈ P) →
    ∃ Q : GL (Fin n) k, (∀ x ∈ P, IsUpperUnitriangular₅ (Q⁻¹ * x * Q).val) ∧ UTs (Q⁻¹ * σ * Q).val := by
  intro n
  induction n with
  | zero =>
    intro P _ _ σ _ _
    exact ⟨1, fun x _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
  intro P hfin hP σ hσ hN
  obtain ⟨v, hv0, hvP, hvσ⟩ := fixed_eig hp2 P hP σ hσ hN (Nat.succ_pos n)
  obtain ⟨Q₀, hQ₀⟩ := exists_first v hv0
  let y : GL (Fin (n + 1)) k → GL (Fin (n + 1)) k := fun x => Q₀⁻¹ * x * Q₀
  have arithmeticMulAction : ∀ a b, y a * y b = y (a * b) := fun a b => by simp only [y]; group
  have yval : ∀ a b, (y a).val * (y b).val = (y (a * b)).val := fun a b => by rw [← Units.val_mul, arithmeticMulAction]
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : k, (ε = 1 ∨ ε = -1) ∧ σ.val *ᵥ v = ε • v := by
    rcases hvσ with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  have colP : ∀ x ∈ P, ∀ i, (y x).val i 0 = if i = 0 then 1 else 0 := fun x hx i =>
    tri_step Q₀ hQ₀ x 1 (by rw [hvP x hx, one_smul]) i
  have colσ : ∀ i, (y σ).val i 0 = if i = 0 then ε else 0 := fun i => tri_step Q₀ hQ₀ σ ε hεv i
  have sP : ∀ x ∈ P, ∀ i : Fin n, (y x).val i.succ 0 = 0 := fun x hx i => by
    rw [colP x hx]; simp [Fin.succ_ne_zero]
  have sσ : ∀ i : Fin n, (y σ).val i.succ 0 = 0 := fun i => by rw [colσ]; simp [Fin.succ_ne_zero]
  have y1 : y 1 = 1 := by simp [y]
  let f : P →* GL (Fin n) k :=
    { toFun := fun x => ⟨bl (y x).val, bl (y (x : GL (Fin (n + 1)) k)⁻¹).val,
        by rw [← lowerBlock_mul (sP x x.2), yval, mul_inv_cancel, y1, Units.val_one, lowerBlock_one],
        by rw [← lowerBlock_mul (sP _ (P.inv_mem x.2)), yval, inv_mul_cancel, y1, Units.val_one, lowerBlock_one]⟩
      map_one' := Units.ext (by simp [y1, lowerBlock_one])
      map_mul' := fun a b => Units.ext (by
        show bl (y (a * b : P)).val = bl (y a).val * bl (y b).val
        rw [← lowerBlock_mul (sP a a.2), yval]; rfl) }
  have hfv : ∀ x : P, (f x).val = bl (y x).val := fun _ => rfl
  let σ' : GL (Fin n) k := ⟨bl (y σ).val, bl (y σ).val,
    by rw [← lowerBlock_mul sσ, yval, hσ, y1, Units.val_one, lowerBlock_one],
    by rw [← lowerBlock_mul sσ, yval, hσ, y1, Units.val_one, lowerBlock_one]⟩
  have hσ' : σ' * σ' = 1 := Units.ext (by
    show bl (y σ).val * bl (y σ).val = 1
    rw [← lowerBlock_mul sσ, yval, hσ, y1, Units.val_one, lowerBlock_one])
  have hN' : ∀ z ∈ f.range, σ' * z * σ' ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨σ * x * σ, hN x x.2⟩, Units.ext ?_⟩
    show bl (y (σ * x * σ)).val = bl (y σ).val * bl (y x).val * bl (y σ).val
    rw [← lowerBlock_mul sσ, yval, ← lowerBlock_mul (by intro i; rw [← yval]; exact col_mul sσ (sP x x.2) i), yval]
  have hfin' : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨Q', hQ'P, hQ'σ⟩ := ih f.range hfin' (hP.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
    σ' hσ' hN'
  let E : GL (Fin (n + 1)) k := ⟨ext1 Q'.val, ext1 (Q'⁻¹).val,
    by rw [ext1_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ext1_one],
    by rw [ext1_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, ext1_one]⟩
  have key : ∀ x : GL (Fin (n + 1)) k, ((Q₀ * E)⁻¹ * x * (Q₀ * E)).val = ext1 (Q'⁻¹).val * (y x).val * ext1 Q'.val := by
    intro x
    have : (Q₀ * E)⁻¹ * x * (Q₀ * E) = E⁻¹ * y x * E := by simp only [y]; group
    rw [this, Units.val_mul, Units.val_mul]; rfl
  refine ⟨Q₀ * E, fun x hx => ?_, ?_⟩
  · have hIH := hQ'P (f ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
    have e2 : ∀ i j : Fin n, (ext1 (Q'⁻¹).val * (y x).val * ext1 Q'.val) i.succ j.succ =
        (Q'⁻¹ * f ⟨x, hx⟩ * Q').val i j := fun i j => by
      rw [ext1_mul_mul_ext1_succ_succ _ _ (sP x hx), Units.val_mul, Units.val_mul]; rfl
    rw [key]
    constructor
    · intro i j hij
      refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun i' h => ?_) i hij
      refine Fin.cases (fun _ => conj_s0 _ _ (sP x hx) i') (fun j' h' => ?_) j h
      rw [e2]; exact hIH.1 i' j' (Fin.succ_lt_succ_iff.1 h')
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [conj_00, colP x hx]; simp
      · rw [e2]; exact hIH.2 i'
  · have e2 : ∀ i j : Fin n, (ext1 (Q'⁻¹).val * (y σ).val * ext1 Q'.val) i.succ j.succ =
        (Q'⁻¹ * σ' * Q').val i j := fun i j => by
      rw [ext1_mul_mul_ext1_succ_succ _ _ sσ, Units.val_mul, Units.val_mul]; rfl
    rw [key]
    constructor
    · intro i j hij
      refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun i' h => ?_) i hij
      refine Fin.cases (fun _ => conj_s0 _ _ sσ i') (fun j' h' => ?_) j h
      rw [e2]; exact hQ'σ.1 i' j' (Fin.succ_lt_succ_iff.1 h')
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [conj_00, colσ]; simpa using hε
      · rw [e2]; exact hQ'σ.2 i'
end tri2
end ArtinGaloisProofs.SchurConjugationElimination
