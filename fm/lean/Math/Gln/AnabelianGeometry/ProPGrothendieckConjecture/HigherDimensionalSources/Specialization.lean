import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ResidueField

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial IntermediateField
theorem divisor_stays_prime_of_bertini_noether (zl : PencilMembersRelativelyClosed) (bn : BertiniNoether₂) : ExistsDivisorStayingPrime := by
  classical
  intro K Ω _ _ _ _ _ L _ A n ⟨B, g⟩ d
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨ι, β, hβ⟩ := exists_isTranscendenceBasis' K L
  obtain ⟨ε⟩ := Cardinal.eq.1 (show Cardinal.mk (Option (Fin (n + 1))) = .mk ι by rw [hβ.cardinalMk_eq_trdeg, d, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin])
  obtain ⟨b, bL, hb⟩ : ∃ b : Option (Fin (n + 1)) → Ω, (∀ o, b o ∈ L) ∧ IsTranscendenceBasis K b := ⟨_, fun o => (β (ε o)).2, ((isTranscendenceBasis_equiv ε).2 hβ).algebraMap_comp (A := Ω)⟩
  obtain ⟨N, e⟩ : ∃ N, adjoin (algebraicClosure K Ω) ((B ∪ A : Finset Ω) : Set Ω) = N := ⟨_, rfl⟩
  have le : L ⊔ algebraicClosure K Ω ⊔ adjoin K (A : Set Ω) ≤ N.restrictScalars K := sup_le (sup_le (g.ge.trans (adjoin_le_iff.2 fun y m => e.le (subset_adjoin _ _ (Finset.mem_union_left _ m))))
    fun c m => N.algebraMap_mem ⟨c, m⟩) (adjoin_le_iff.2 fun y m => e.le (subset_adjoin _ _ (Finset.mem_union_right _ m)))
  have lN : ∀ {z}, z ∈ L → z ∈ N := fun m => (le_sup_left.trans (le_sup_left.trans le)) m
  have : Algebra.IsAlgebraic N Ω := ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic (R := L) y).tower_top_of_subalgebra_le (B := (N.restrictScalars K).toSubalgebra) fun _ => lN⟩
  obtain ⟨c, hc⟩ := ((zl _ N ⟨_, lN (bL none)⟩ ⟨_, lN (bL (some 0))⟩ (fg_top_iff.2 (essFiniteType_iff.2 ⟨_, e⟩)) (.of_comp N.val (by
    convert hb.1.algebraicClosure.comp ![none, some 0] (by intro i j; fin_cases i <;> fin_cases j <;> simp) using 1; ext i; fin_cases i <;> rfl))).preimage Nat.cast_injective.injOn).exists_notMem
  obtain ⟨x0, n0⟩ := (AlgebraicIndependent.option_iff (a := b none) (x := b ∘ some)).1 (by convert hb.1 using 1; ext (_ | _) <;> rfl)
  generalize hx : b ∘ some = x at x0 n0
  have xL : ∀ i, x i ∈ L := fun i => hx ▸ bL _
  obtain ⟨t, ht⟩ : ∃ t, t = b none + c * x 0 := ⟨_, rfl⟩
  have tL : t ∈ L := ht ▸ add_mem (bL _) (mul_mem (_root_.natCast_mem L c) (xL 0))
  replace n0 : Transcendental (Algebra.adjoin K (Set.range x)) t := fun a => n0 (by
    simpa [ht] using a.sub ((isAlgebraic_natCast c).mul (isAlgebraic_algebraMap (⟨x 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ : Algebra.adjoin K (Set.range x)))))
  replace hb := (AlgebraicIndependent.option_iff.2 ⟨x0, n0⟩).isTranscendenceBasis_of_trdeg_le_of_finite hb.cardinalMk_eq_trdeg.ge
  obtain ⟨Z, fZ, hZ⟩ := mem_place_independent_off_exceptional bn ((Algebra.IsAlgebraic.isTranscendenceBasis_iff K (algebraicClosure K Ω)).1 hb) _ (fun o => e.ge (lN (o.rec tL xL))) e (by simp [ht, ← hx, Algebra.smul_def]) (not_not.1 hc)
  replace n0 := transcendental_adjoin_iff.2 n0
  have d0 : Algebra.trdeg K (adjoin K (Set.range x)) = (n + 1 : ℕ) := by
    rw [← x0.aevalEquivField.trdeg_eq, ← trdeg_add_eq K (MvPolynomial (Fin (n + 1)) K), trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin (n + 1)) K))), add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin]
  have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := K) (Set.finite_range x))
  have EL : adjoin K (Set.range x) ≤ L := adjoin_le_iff.2 (Set.range_subset_iff.2 xL)
  have xE : ∀ i, x i ∈ adjoin K (Set.range x) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  generalize adjoin K (Set.range x) = E at *
  have : Algebra.IsAlgebraic E⟮t⟯ Ω := ⟨fun y => (hb.isAlgebraic.1 y).tower_top_of_subalgebra_le (B := (E⟮t⟯.restrictScalars K).toSubalgebra) (Algebra.adjoin_le (by
    rintro _ ⟨_ | i, rfl⟩; exacts [mem_adjoin_simple_self E t, E⟮t⟯.algebraMap_mem ⟨_, xE i⟩]))⟩
  choose f f0 f1 using fun y : Ω => show ∃ a : E[X], a ≠ 0 ∧ IsIntegral (Algebra.adjoin E {t}) (aeval t a * y) by
    obtain ⟨⟨u, m⟩, u0, o⟩ := (isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := E⟮t⟯) y)).exists_integral_multiple
    obtain ⟨a, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval E t).le m
    exact ⟨a, fun e => u0 (Subtype.ext (by simp [e])), o⟩
  obtain ⟨a, ha⟩ := ((fZ.preimage Nat.cast_injective.injOn).union ((finite_setOfPred_isRoot (Finset.prod_ne_zero_iff.2 fun y (_ : y ∈ A) => f0 y)).preimage Nat.cast_injective.injOn)).exists_notMem
  obtain ⟨U, ⟨u1, u2⟩, -⟩ := existsUnique_place_at_natCast n0 rfl (u := AdjoinSimple.gen E t) rfl a
  obtain ⟨V, v⟩ := rep_ext (algebraMap E⟮t⟯ Ω) U
  have h : ∀ c, algebraMap E Ω c ∈ V := fun c => (v _).2 (u1 c)
  replace u2 : (t - a)⁻¹ ∉ V := fun o => u2 ((v _).1 (by simpa using o))
  have l := map_natCast (algebraMap E Ω) a ▸ (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr u2)
  obtain ⟨Ω0, _, _, r, L0, r1, r2, r3⟩ := exists_isResidueData_fg_trdeg_eq ⟨B, g⟩ (fun c => EL c.2) h l n0
  refine ⟨V, Ω0, _, _, r, L0, r1, fun y m => ?_, r2, r3.trans d0, fun W w z m => ?_⟩
  · simpa [((V.valuation_le_one_iff _).2 (aeval_mem_valuationSubring₅ h (coordinate_mem_valuationSubring h l) (f y))).eq_of_not_lt fun o => ha (.inr (IsRoot.dvd ((valuation_aeval_lt_one_iff h l _).1 o) (Finset.dvd_prod_of_mem f m)))] using (V.valuation_le_one_iff _).2
      (ProSigmaFreeGroups.by_i (fun z => Algebra.adjoin_le (S := ⟨V.toSubsemiring, h⟩) (by rintro _ rfl; exact coordinate_mem_valuationSubring h l) z.2) (f1 y))
  obtain ⟨P, p⟩ := hZ a (ha <| .inl ·) z (le m)
  have k : ∀ W : ValuationSubring Ω, (∀ c, algebraMap E Ω c ∈ W) → ∀ c ∈ adjoin (algebraicClosure K Ω) (Set.range x), c ∈ W := fun W h c o => mem_valuationSubring_of_isIntegral_base W h ((adjoin_le_iff (F := algebraicClosure K Ω) (T := (algebraicClosure E Ω).toSubfield.toIntermediateField
    fun y => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 y.2).tower_top E))).2 (Set.range_subset_iff.2 fun i => (algebraicClosure E Ω).algebraMap_mem ⟨_, xE i⟩) o)
  exact (p W (k W fun c => (w _ (EL c.2)).2 (h c)) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (mt (w _ (inv_mem (sub_mem tL (_root_.natCast_mem L a)))).1 u2)))).trans (p V (k V h) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr u2))).symm
end ProPGrothendieck.HigherDimensionalSources
