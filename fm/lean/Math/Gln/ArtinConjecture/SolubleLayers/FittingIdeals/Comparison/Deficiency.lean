import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

namespace ArtinSoluble.R.ModelComparison₂
open Matrix IsLocalRing Function

variable {R m m' n : Type} [CommRing R] [Fintype n]

def SameSol (D : Matrix m n R) (D' : Matrix m' n R) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (x : n → M), mvec D x = 0 ↔ mvec D' x = 0

theorem exists_minimal [IsLocalRing R] [Fintype m] (D : Matrix m n R) :
    ∃ (l : ℕ) (D' : Matrix (Fin l) n R), SameSol D D' ∧ ∀ c, c ᵥ* D' = 0 → ∀ i, c i ∈ maximalIdeal R := by
  classical
  have ex : ∃ (l : ℕ) (D' : Matrix (Fin l) n R), SameSol D D' :=
    ⟨_, D.submatrix (Fintype.equivFin m).symm id, fun M _ _ x => by
      simp only [funext_iff]; exact (Fintype.equivFin m).symm.surjective.forall⟩
  obtain ⟨l, D', h⟩ := ex
  induction l with
  | zero => exact ⟨0, D', h, fun _ _ i => i.elim0⟩
  | succ l ih =>
    by_cases H : ∀ c, c ᵥ* D' = 0 → ∀ i, c i ∈ maximalIdeal R
    · exact ⟨_, D', h, H⟩
    push Not at H
    obtain ⟨c, hc, i, hi⟩ := H
    refine ih (D'.submatrix i.succAbove id) fun M _ _ x => (h M x).trans
      ⟨fun e => funext fun j => congrFun e (i.succAbove j), fun e => ?_⟩
    have e' : ∀ j, mvec D' x (i.succAbove j) = 0 := congrFun e
    have : ∑ j, c j • mvec D' x j = 0 := by
      have := congrFun (matVec_mul (Matrix.of fun _ : Unit => c) D' x) ()
      rw [show (Matrix.of fun _ : Unit => c) * D' = 0 from funext fun _ => hc] at this
      exact this.symm.trans (by simp [mvec])
    rw [Fin.sum_univ_succAbove _ i] at this
    simp only [e', smul_zero, Finset.sum_const_zero, add_zero] at this
    exact funext ((Fin.forall_iff_succAbove i).2 ⟨(notMem_maximalIdeal.1 hi).smul_eq_zero.1 this, e'⟩)

theorem mulVec_comp₂ {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (D : Matrix m n R) (x : n → M) : mvec D (fun j => φ (x j)) = fun i => φ (mvec D x i) := by
  ext; simp [mvec]

theorem exists_solvable [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)] [Fintype m] (D : Matrix m n R)
    (h : ∀ c, c ᵥ* D = 0 → ∀ i, c i ∈ maximalIdeal R) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Finite M) (T : Submodule R M), T ≠ ⊥ ∧
      ∀ t : m → T, ∃ x : n → M, mvec D x = fun i => (t i : M) := by
  classical
  let N : Submodule R (R × Matrix m n R) :=
    { carrier := {v | ∃ C : Matrix m m R, C * D = v.2 ∧ v.1 + C.trace ∈ maximalIdeal R}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨C, h1, h2⟩ ⟨C', h3, h4⟩
        refine ⟨C + C', by simp [Matrix.add_mul, h1, h3], ?_⟩
        convert add_mem h2 h4 using 1; simp; ring
      smul_mem' := by
        rintro r a ⟨C, h1, h2⟩
        refine ⟨r • C, by simp [h1], ?_⟩
        convert Ideal.mul_mem_left _ r h2 using 1; simp; ring }
  have h1 : N.mkQ (1, 0) ≠ 0 := by
    intro e
    obtain ⟨C, h1, h2⟩ := (Submodule.Quotient.mk_eq_zero N).1 e
    have : C.trace ∈ maximalIdeal R := sum_mem fun i _ => h (C i) (congrFun h1 i) i
    simpa using sub_mem h2 this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N.mkQ (1, 0) ∉ (maximalIdeal R ^ k • ⊤ : Submodule R (_ ⧸ N)) := by
    by_contra! H
    have := (Submodule.mem_iInf _).2 H
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at this
    exact h1 this
  have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) k
  let π := (maximalIdeal R ^ k • ⊤ : Submodule R (_ ⧸ N)).mkQ ∘ₗ N.mkQ
  refine ⟨_, inferInstance, inferInstance, Submodule.finite_quotient_smul (maximalIdeal R ^ k)
    (Module.Finite.fg_top (R := R) (M := _ ⧸ N)), R ∙ π (1, 0), ?_, fun t => ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun e => hk ((Submodule.Quotient.mk_eq_zero _).1 e)
  choose r hr using fun i => Submodule.mem_span_singleton.1 (t i).2
  refine ⟨fun j => π (0, vecMulVec r (Pi.single j 1)), ?_⟩
  rw [mulVec_comp₂ π]
  ext i
  rw [← hr, ← map_smul]
  refine congrArg (Submodule.mkQ _) ((Submodule.Quotient.eq N).2 ⟨vecMulVec r (Pi.single i 1), ?_, ?_⟩)
  · ext a b
    simp [mvec, Prod.snd_sum, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, mul_comm]
  · simp [mvec, Prod.fst_sum]

theorem card_preimage {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (P : Y → Prop)
    (h : ∀ y, P y → ∃ x, f x = y) : Nat.card {x // P (f x)} = Nat.card {x // f x = 0} * Nat.card {y // P y} := by
  choose! s hs using h
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun x := (⟨x.1 - s (f x.1), by simp [hs _ x.2]⟩, ⟨_, x.2⟩)
      invFun x := ⟨x.1.1 + s x.2.1, by simpa [x.1.2, hs _ x.2.2] using x.2.2⟩
      left_inv x := by simp
      right_inv x := by simp [x.1.2, hs _ x.2.2] }

theorem exists_deficiency [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)] [Fintype m]
    (D : Matrix m n R) (e : ℕ)
    (h : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup M'] [Module R M'] [Finite M']
      (π : M →ₗ[R] M'), Surjective π → Nat.card {x : n → M' // mvec D x = 0} * Nat.card M ^ e ≤
        Nat.card {x : n → M // mvec D x = 0} * Nat.card M' ^ e) :
    ∃ (l : ℕ) (D' : Matrix (Fin l) n R), SameSol D D' ∧ l + e ≤ Nat.card n := by
  obtain ⟨l, D', hs, hm⟩ := exists_minimal D
  obtain ⟨M, _, _, _, T, hT, H⟩ := exists_solvable D' hm
  refine ⟨l, D', hs, ?_⟩
  have : Finite (M ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  have h0 := h M _ T.mkQ T.mkQ_surjective
  simp only [hs M, hs (M ⧸ T)] at h0
  have cT : ∀ (k : Type) [Finite k], Nat.card {y : k → M // (fun i => T.mkQ (y i)) = 0} = Nat.card T ^ Nat.card k := by
    intro k _
    rw [← Nat.card_fun]
    exact Nat.card_congr ((Equiv.subtypeEquivRight (by simp [funext_iff])).trans
      (Equiv.subtypePiEquivPi (p := fun _ y => y ∈ T)))
  have h1 : Nat.card {x : n → M // (fun i => T.mkQ (mvec D' x i)) = 0} = Nat.card {x : n → M // mvec D' x = 0} * _ :=
    card_preimage (matVecLin M D').toAddMonoidHom (fun y => (fun i => T.mkQ (y i)) = 0) fun y hy =>
      H fun i => ⟨y i, (Submodule.Quotient.mk_eq_zero T).1 (congrFun hy i)⟩
  have h2 : Nat.card {x : n → M // mvec D' (fun i => T.mkQ (x i)) = 0} =
      Nat.card {y : n → M // (fun i => T.mkQ (y i)) = 0} * _ :=
    card_preimage (T.mkQ.compLeft n).toAddMonoidHom (fun y => mvec D' y = 0) fun y _ =>
      T.mkQ_surjective.comp_left y
  simp only [mulVec_comp₂] at h2
  rw [h1, cT, cT, Nat.card_fin] at h2
  rw [T.card_eq_card_quotient_mul_card, mul_pow, ← mul_assoc] at h0
  replace h0 := Nat.le_of_mul_le_mul_right h0 (pow_pos Nat.card_pos _)
  have : Nontrivial T := Submodule.nontrivial_iff_ne_bot.2 hT
  have : Nonempty {y : n → M ⧸ T // mvec D' y = 0} := ⟨0, map_zero (matVecLin _ D')⟩
  rw [← Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := T))]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := {y : n → M ⧸ T // mvec D' y = 0}))
  rw [← h2]
  exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ h0)

end ArtinSoluble.R.ModelComparison₂
