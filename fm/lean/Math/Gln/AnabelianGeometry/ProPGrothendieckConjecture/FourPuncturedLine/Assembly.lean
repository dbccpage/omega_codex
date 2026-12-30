import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField Filter
variable {p : ℕ} [Fact p.Prime]
section
variable (p) {Ω : Type} [Field Ω] [Algebra ℚ Ω] (L : IntermediateField ℚ Ω) (z : L) (S : Subgroup (Ω ≃ₐ[L] Ω))
def punctureKernelSubgroup : Subgroup (Ω ≃ₐ[L] Ω) := (MaxProPUnramifiedKernel L {V | V.valuation z ≠ 1} p).map (Ge L).subtype
def isSectionAtPlace (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) : Prop := (IsClosed (S : Set (Ω ≃ₐ[L] Ω)) ∧ S ⊓ Ge L = punctureKernelSubgroup p L z ∧ S ⊔ Ge L = ⊤ ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ O : ValuationSubring Ω, (N : Ω)⁻¹ ∈ O → ∀ γ ∈ S,
  (∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) → ∀ u ∈ Ge L, γ * u * γ⁻¹ * u⁻¹ ∈ punctureKernelSubgroup p L z) ∧ {γ : Ω ≃ₐ[L] Ω | ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ y : V, ∃ h : γ y ∈ V, e ⟨γ y, h⟩ = σ (e y)} ⊆ S
end
theorem isAlgClosure_algebraicClosure_rat (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] : IsAlgClosure ℚ (algebraicClosure ℚ Ω) := by
  convert algebraicClosure.isAlgClosure ℚ Ω <;> first | rfl | exact Subsingleton.elim _ _
theorem absoluteGaloisGroup_profinite_condition (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] : MeasureValuedCocycles.Pf (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω) :=
  have := isAlgClosure_algebraicClosure_rat Ω
  {}
theorem sq_sub_add_one_eq_zero_of_isOfFinOrder {x : ℚ_[p]} (a : IsOfFinOrder x) (b : IsOfFinOrder (1 - x)) : x ^ 2 - x + 1 = 0 := by
  have i : IsIntegral ℚ x := let ⟨n, n0, e⟩ := a.exists_pow_eq_one; .of_pow n0 (e ▸ isIntegral_one)
  have := adjoin.finiteDimensional i
  let f : ℚ⟮x⟯ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let y := AdjoinSimple.gen ℚ x
  have k : ∀ w : ℚ⟮x⟯, IsOfFinOrder w.1 → Complex.normSq (f w) = 1 := fun w h => by
    obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) n0.ne').1 (by rw [← map_pow, ← map_pow, show w ^ n = 1 from Subtype.ext e, map_one, map_one])
  have u := k y a
  have v := k (1 - y) b
  rw [map_sub, map_one] at v
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at u v
  refine congrArg Subtype.val (f.injective (show f (y ^ 2 - y + 1) = f 0 from ?_))
  have r : (f y).re = 1 / 2 := by linarith
  apply Complex.ext <;> simp [sq, r] <;> nlinarith
variable (gm : ExistsFunctionFieldModel) (p0 : P0) (pa : ScalarsOnManyMembers) (pb : CuspMovingPairOnSlopeCharacters) (ku : ExistsLocalCuspMovingPair p) (sm : SectionComparisonAtPlace p) (ra : AlgebraicPointRationality p) (pt : RationalPointSection p) (se : NearSectionsComparison p)
include gm p0 pa pb ku sm ra pt se
theorem one₄ : ForallSectionsWithPadicPoint p fun Ω _ _ t S V e x => ¬ IsOfFinOrder x → (∀ S', IsAlmostUnramifiedSectionPreimage p t S' ∧ LocalGaloisElements t V e ⊆ S' → S' = S) ∧
    (IsAlgebraic ℚ x → (∃ q : ℚ, x = q) ∧ ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S) := by
  intro Ω _ _ t _ S V e x a b c d f g h n
  obtain ⟨X, j, o⟩ := gm p Ω t a b c
  have := absoluteGaloisGroup_profinite_condition Ω
  obtain ⟨u, u1, v, v1, w⟩ := ku Ω t S V e x a b c d f g h n X j o
  have k := fun S' s => show IsNearSubgroup X j S S' (· ∈ X.K2) from fun γ y γ' y' i l => by
    obtain ⟨q, r⟩ := (X.M.ex (j γ' * (j γ)⁻¹)).1 (by rw [map_mul, map_inv, i, mul_inv_cancel])
    refine r ▸ pa p _ _ X a q (((sm Ω t S V e x a b c d f g h X j S' o s u u1 v v1 w).and_eventually (pb p _ _ X a _ _ w)).mono fun β m => ((m.1.and m.2).mono fun _ m => ?_).frequently)
    obtain ⟨ψ, z⟩ := (p0 p _ _ X a β _).1
    obtain ⟨c, z'⟩ := m.1 ψ z (m.2 ψ z) γ y γ' y' i l
    exact ⟨ψ, c, z, r ▸ z'⟩
  have r1 := fun S' s => se Ω t S V e x a b c d f g h X j S' o s.1 s.2 (k S' (.inl s))
  refine ⟨r1, fun i => ?_⟩
  let T : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := ⟨⟨⟨{γ | ∀ y ∈ V, γ y ∈ V}, fun a b y m => a _ (b y m)⟩, fun _ m => m⟩, fun {γ} a y m => by
    have := (stabilizer_isOpen_of_isIntegral (K := ℚ⟮t⟯) y)
    obtain ⟨n, n0, -, s⟩ := (MulAction.stabilizer _ y).exists_pow_mem_of_index_ne_zero (by
      rw [MulAction.index_stabilizer]
      exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self y) (((minpoly ℚ⟮t⟯ y).rootSet_finite Ω).subset (by
        rintro _ ⟨g, rfl⟩; exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (c.1 y).isIntegral, minpoly.aeval_algHom _ g.toAlgHom y⟩))) γ
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
    rw [← show (γ ^ (n + 1)) y = y from s, ← AlgEquiv.mul_apply, pow_succ', inv_mul_cancel_left]
    clear s n0
    induction n with
    | zero => exact m
    | succ n i => exact pow_succ' γ n ▸ a _ i⟩
  obtain ⟨q, rfl⟩ := ra Ω t S V e x a b c d f g h i X j T o (fun _ => .rfl) (k T (.inr ⟨i, fun _ => .rfl⟩))
  exact ⟨⟨q, rfl⟩, fun γ m => (r1 _ ⟨pt Ω t V e q T a b c f fun _ => .rfl, fun γ ⟨_, m⟩ => Subgroup.mem_sup_left fun y s => (m ⟨y, s⟩).1⟩).le (Subgroup.mem_sup_left m)⟩
theorem first_and_second_statement_hold : R1 p ∧ R2 p := by
  have k : ForallSectionsWithPadicPoint p fun Ω _ _ t S V e x => (∀ S', IsAlmostUnramifiedSectionPreimage p t S' ∧ LocalGaloisElements t V e ⊆ S' → S' = S) ∧ (IsAlgebraic ℚ x → (∃ q : ℚ, x = q) ∧ ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S) := by
    intro Ω _ _ t _ S V e x a b c d f g h
    refine (em _).elim (fun n => ?_) (one₄ gm p0 pa pb ku sm ra pt se Ω t S V e x a b c d f g h)
    have m : ∀ (L : IntermediateField ℚ Ω) (z : L) S, ℚ⟮1 - t⟯ = L → z.1 = (1 - t) * (1 - (1 - t)) → Algebra.IsAlgebraic L Ω → isSectionAtPlace p L z S V e → (∀ S', isSectionAtPlace p L z S' V e → S' = S) ∧
        (IsAlgebraic ℚ (1 - x) → (∃ q : ℚ, 1 - x = q) ∧ ∀ γ : Ω ≃ₐ[L] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S) := by
      rintro _ z S rfl i c d
      obtain rfl : z = AdjoinSimple.gen ℚ _ * (1 - AdjoinSimple.gen ℚ _) := Subtype.ext i
      obtain ⟨f1, f2, f3, f4, f5⟩ := f
      exact one₄ gm p0 pa pb ku sm ra pt se Ω (1 - t) S V e (1 - x) a (fun s => b (by simpa using isAlgebraic_one.sub s)) c d.1 ⟨sub_ne_zero.2 f2.symm, by simpa using f1, f3, V.toSubring.sub_mem V.one_mem f4,
        (map_sub e 1 ⟨t, f4⟩).trans (by rw [map_one, f5, map_sub, map_one])⟩ d.2 (fun s => h (by linear_combination s)) (mt (sq_sub_add_one_eq_zero_of_isOfFinOrder n) h)
    exact (m _ _ S (le_antisymm (adjoin_simple_le_iff.2 (sub_mem (one_mem _) (mem_adjoin_simple_self ℚ t))) (adjoin_simple_le_iff.2 (by simpa using sub_mem (one_mem _) (mem_adjoin_simple_self ℚ (1 - t)))))
      (show t * (1 - t) = _ by ring) c ⟨d, g⟩).imp_right fun r i => (r (isAlgebraic_one.sub i)).imp_left fun ⟨q, s⟩ => ⟨1 - q, by push_cast; linear_combination -s⟩
  exact ⟨fun Ω _ _ t _ S V e x a b c d f g h S' u v => (k Ω t S V e x a b c d f g h).1 S' ⟨u, v⟩, fun Ω _ _ t _ S V e x a b c d f g h => (k Ω t S V e x a b c d f g h).2⟩
end ProPGrothendieck.FourPuncturedLine
