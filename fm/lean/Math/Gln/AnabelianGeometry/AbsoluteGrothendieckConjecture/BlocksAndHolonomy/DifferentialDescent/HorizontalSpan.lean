import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.FixedHorizontalScalar
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Restriction

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k} {R : ℕ} {C I : Type} [Field C]

def matrixConstantCoords (co : k →+ (I → C)) (M : Matrix (Fin R) (Fin R) k) : Fin R × Fin R × I → C :=
  fun p => co (M p.1 p.2.1) p.2.2

theorem matrixConstantCoords_add (co : k →+ (I → C)) (M N : Matrix (Fin R) (Fin R) k) :
    matrixConstantCoords co (M + N) = matrixConstantCoords co M + matrixConstantCoords co N := by
  funext p; simp [matrixConstantCoords]

theorem matrixConstantCoords_zero (co : k →+ (I → C)) : matrixConstantCoords co (0 : Matrix (Fin R) (Fin R) k) = 0 := by
  funext p; simp [matrixConstantCoords]

theorem matrixConstantCoords_smul {co : k →+ (I → C)} {cst : C →+* k} (hco : ∀ c a i, co (cst c * a) i = c * co a i) (c : C)
    (M : Matrix (Fin R) (Fin R) k) : matrixConstantCoords co (cst c • M) = c • matrixConstantCoords co M := by
  funext p; simp [matrixConstantCoords, hco]

theorem matrixConstantCoords_sum {co : k →+ (I → C)} {cst : C →+* k} (hco : ∀ c a i, co (cst c * a) i = c * co a i) {n : ℕ}
    (c : Fin n → C) (M : Fin n → Matrix (Fin R) (Fin R) k) :
    matrixConstantCoords co (∑ l, cst (c l) • M l) = ∑ l, c l • matrixConstantCoords co (M l) := by
  funext p
  simp [matrixConstantCoords, hco, Matrix.sum_apply, map_sum, Finset.sum_apply]

theorem matrixConstantCoords_inj {co : k →+ (I → C)} (hi : Function.Injective co) {M N : Matrix (Fin R) (Fin R) k}
    (h : matrixConstantCoords co M = matrixConstantCoords co N) : M = N := by
  ext i j
  apply hi
  funext l
  exact congrFun h (i, j, l)

def horizontalMatrixSpace (hE : Der E) (cst : C →+* k) (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c) (co : k →+ (I → C))
    (hco : ∀ c a i, co (cst c * a) i = c * co a i) (B : Matrix (Fin R) (Fin R) k) :
    Submodule C (Fin R × Fin R × I → C) where
  carrier := {u | ∃ M, isHorizontalMatrix E B M ∧ matrixConstantCoords co M = u}
  add_mem' := by
    rintro _ _ ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩
    exact ⟨M + N, horizontal_add hE hM hN, matrixConstantCoords_add co M N⟩
  zero_mem' := ⟨0, horizontal_zero₂ hE B, matrixConstantCoords_zero co⟩
  smul_mem' := by
    rintro c _ ⟨M, hM, rfl⟩
    exact ⟨cst c • M, horizontal_smul_of_deriv_eq_zero hE hM ((hcs _).mpr ⟨c, rfl⟩), matrixConstantCoords_smul hco c M⟩

theorem exists_dual_horizontal_matrices (hE : Der E) (cst : C →+* k) (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c) (co : k →+ (I → C))
    (hco : ∀ c a i, co (cst c * a) i = c * co a i) (B : Matrix (Fin R) (Fin R) k) {n : ℕ}
    (e : Fin n → Fin R × Fin R × I) (hs : Function.Surjective (coordinateRestriction (horizontalMatrixSpace hE cst hcs co hco B) e)) :
    ∃ Q : Fin n → Matrix (Fin R) (Fin R) k, (∀ l, isHorizontalMatrix E B (Q l)) ∧
      ∀ l i, matrixConstantCoords co (Q l) (e i) = (Pi.single l (1 : C) : Fin n → C) i := by
  have h : ∀ l : Fin n, ∃ Q : Matrix (Fin R) (Fin R) k, isHorizontalMatrix E B Q ∧
      ∀ i, matrixConstantCoords co Q (e i) = (Pi.single l (1 : C) : Fin n → C) i := by
    intro l
    obtain ⟨⟨u, Q, hQ, rfl⟩, hu⟩ := hs (Pi.single l 1)
    exact ⟨Q, hQ, fun i => congrFun hu i⟩
  choose Q hQ hQ' using h
  exact ⟨Q, hQ, hQ'⟩

theorem matrixConstantCoords_dual_sum {co : k →+ (I → C)} {cst : C →+* k} (hco : ∀ c a i, co (cst c * a) i = c * co a i) {n : ℕ}
    {e : Fin n → Fin R × Fin R × I} {Q : Fin n → Matrix (Fin R) (Fin R) k}
    (hQ : ∀ l i, matrixConstantCoords co (Q l) (e i) = (Pi.single l (1 : C) : Fin n → C) i) (c : Fin n → C) (i : Fin n) :
    matrixConstantCoords co (∑ l, cst (c l) • Q l) (e i) = c i := by
  rw [matrixConstantCoords_sum hco, Finset.sum_apply]
  simp [hQ, Pi.single_apply]

variable {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)}

theorem horizontal_eq_sum_fixed_horizontal (hE : Der E) (hc : ∀ γ, Comm E (τ γ)) (cst : C →+* k) (g : Γ → (C ≃+* C))
    (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c) (co : k →+ (I → C)) (hi : Function.Injective co)
    (hco : ∀ c a i, co (cst c * a) i = c * co a i) (hcτ : ∀ γ a i, co (τ γ a) i = g γ (co a i))
    {B : Matrix (Fin R) (Fin R) k} (hB : ∀ γ i j, τ γ (B i j) = B i j) {P : Matrix (Fin R) (Fin R) k}
    (hP : isHorizontalMatrix E B P) :
    ∃ (n : ℕ) (a : Fin n → k) (Q : Fin n → Matrix (Fin R) (Fin R) k), (∀ l, isHorizontalMatrix E B (Q l)) ∧
      (∀ l γ i j, τ γ (Q l i j) = Q l i j) ∧ P = ∑ l, a l • Q l := by
  obtain ⟨n, e, -, hinj, hs⟩ := exists_bijective_coordinateRestriction (horizontalMatrixSpace hE cst hcs co hco B) (R * R) (fun n e hs => by
    obtain ⟨Q, hQ, hQ'⟩ := exists_dual_horizontal_matrices hE cst hcs co hco B e hs
    refine card_le_sq_of_horizontal_independent hE cst hcs Q hQ fun c hc0 => ?_
    funext i
    rw [← matrixConstantCoords_dual_sum hco hQ' c i, hc0, matrixConstantCoords_zero]
    rfl)
  have huniq : ∀ M N : Matrix (Fin R) (Fin R) k, isHorizontalMatrix E B M → isHorizontalMatrix E B N →
      (∀ i, matrixConstantCoords co M (e i) = matrixConstantCoords co N (e i)) → M = N := by
    intro M N hM hN h
    have h1 : (⟨matrixConstantCoords co M, M, hM, rfl⟩ : horizontalMatrixSpace hE cst hcs co hco B) = ⟨matrixConstantCoords co N, N, hN, rfl⟩ :=
      hinj (funext h)
    exact matrixConstantCoords_inj hi (congrArg Subtype.val h1)
  obtain ⟨Q, hQ, hQ'⟩ := exists_dual_horizontal_matrices hE cst hcs co hco B e hs
  refine ⟨n, fun l => cst (matrixConstantCoords co P (e l)), Q, hQ, ?_, ?_⟩
  · intro l γ i j
    have h1 : (Q l).map (τ γ) = Q l := by
      refine huniq _ _ (horizontal_map (hc γ) (hB γ) (hQ l)) (hQ l) fun i => ?_
      have h2 : matrixConstantCoords co ((Q l).map (τ γ)) (e i) = g γ (matrixConstantCoords co (Q l) (e i)) := hcτ γ _ _
      rw [h2, hQ']
      by_cases h : i = l
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    exact congrFun (congrFun h1 i) j
  · refine huniq _ _ hP ?_ fun i => (matrixConstantCoords_dual_sum hco hQ' (fun l => matrixConstantCoords co P (e l)) i).symm
    refine Finset.sum_induction _ (isHorizontalMatrix E B) (fun a b => horizontal_add hE) (horizontal_zero₂ hE B) fun l _ => ?_
    exact horizontal_smul_of_deriv_eq_zero hE (hQ l) ((hcs _).mpr ⟨_, rfl⟩)

end
end AbsoluteGrothendieck.HolonomyTower.Desc
