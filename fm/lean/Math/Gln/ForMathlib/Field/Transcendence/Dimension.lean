import Gln.ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent
import Gln.ForMathlib.Field.Transcendence.Basis
later_mathlib

open Cardinal IntermediateField MvPolynomial Set

section Hull

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] {s : Set Ω} {y : ι → Ω}

namespace IntermediateField

variable (K) in
noncomputable def algebraicHull (s : Set Ω) : IntermediateField K Ω :=
  (algebraicClosure (adjoin K s) Ω).restrictScalars K

instance : IsIntegrallyClosedIn (algebraicHull K s) Ω :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure (adjoin K s) Ω) Ω)

theorem mem_algebraicHull {z : Ω} : z ∈ algebraicHull K s ↔ IsAlgebraic (adjoin K s) z :=
  mem_algebraicClosure_iff

theorem subset_algebraicHull : s ⊆ algebraicHull K s :=
  fun _ mem ↦ mem_algebraicHull.2 (isAlgebraic_adjoin_of_mem K mem)

theorem algebraicHull_subset {k : Type*} [Field k] [Algebra k K] [Algebra k Ω]
    [IsScalarTower k K Ω] {t : Set Ω} (subset : t ⊆ algebraicHull K s) :
    (algebraicHull k t : Set Ω) ⊆ algebraicHull K s := fun _ mem ↦
  mem_algebraicHull.2 <| (isAlgebraic_adjoin_iff.1 (mem_algebraicHull.1 mem)).of_isAlgebraic_adjoin
    (fun c ↦ isAlgebraic_algebraMap (algebraMap k (adjoin K s) c)) fun _ mem ↦
      mem_algebraicHull.1 (subset mem)

end IntermediateField

theorem AlgebraicIndependent.isTranscendenceBasis_algebraicHull (hy : AlgebraicIndependent K y) :
    IsTranscendenceBasis K fun i =>
      (⟨y i, subset_algebraicHull (mem_range_self i)⟩ : algebraicHull K (range y)) :=
  isTranscendenceBasis_of_isAlgebraic hy fun _ => mem_algebraicHull.mp

end Hull

theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  ·
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      fun P Q lt => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) lt
  ·
    refine iSup_le fun chain => ?_
    obtain ⟨P, _, _⟩ := Ideal.nonempty_primesOver (S := S) chain.head.asIdeal
    obtain ⟨lift, length_eq, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain P
    exact length_eq ▸ Order.LTSeries.length_le_krullDim lift

theorem ringKrullDim_eq_of_trdeg_eq {K B : Type*} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] {n : ℕ} (trdeg_eq : Algebra.trdeg K B = n) : ringKrullDim B = n := by
  obtain ⟨s, φ, injective, integral⟩ := exists_integral_inj_algHom_of_fg K B
  algebraize [φ.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr injective
  obtain rfl : s = n := by
    simpa [trdeg_eq_zero, trdeg_eq] using lift_trdeg_add_eq K (MvPolynomial (Fin s) K) B
  rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) K) B]
  simp

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} {n : ℕ}

theorem exists_isTranscendenceBasis_comp_of_trdeg_eq (hn : Algebra.trdeg k K = n) {x : ι → K}
    (gen : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ T : Fin n → ι, IsTranscendenceBasis k (x ∘ T) := by
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top gen
  exact exists_isTranscendenceBasis_comp_of_isAlgebraic x hn

theorem exists_isTranscendenceBasis_of_trdeg_eq (hn : Algebra.trdeg k K = n) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z :=
  exists_isTranscendenceBasis_comp_of_trdeg_eq hn (x := id) (by simp)

theorem exists_isTranscendenceBasis_mem (hn : Algebra.trdeg k K = n) (X : Set K)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k X) K] :
    ∃ f : Fin n → K, IsTranscendenceBasis k f ∧ ∀ i, f i ∈ X := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : X → K))) K := by
    rwa [Subtype.range_coe, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  obtain ⟨f, basis⟩ := exists_isTranscendenceBasis_comp_of_isAlgebraic ((↑) : X → K) hn
  exact ⟨_, basis, fun i ↦ (f i).2⟩

end FunctionField

section Field

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]

local instance instFaithfulSMul_forMathlib {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

variable (K) in
noncomputable def pointDim (x : σ → L) : ℕ :=
  (Algebra.trdeg K (adjoin K (range x))).toNat

theorem trdeg_adjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (adjoin K (range x)) = pointDim K x :=
  (cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K _)).symm

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_algebraAdjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (Algebra.adjoin K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isFractionRing K _ (adjoin K (range x))).trans (trdeg_adjoin_eq_pointDim x)

theorem trdeg_algebraicHull_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (algebraicHull K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isAlgebraic K _ (algebraicClosure (adjoin K (range x)) L)).trans
    (trdeg_adjoin_eq_pointDim x)

theorem AlgebraicIndependent.pointDim_eq_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) : pointDim K x = Fintype.card σ := by
  simpa [trdeg_algebraicHull_eq_pointDim] using
    hx.isTranscendenceBasis_algebraicHull.lift_cardinalMk_eq_trdeg.symm

theorem pointDim_le_of_isAlgebraic [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (algebraic : ∀ t, IsAlgebraic (adjoin K (range x)) (y t)) : pointDim K y ≤ pointDim K x := by
  have le : algebraicHull K (range y) ≤ algebraicHull K (range x) :=
    algebraicHull_subset (range_subset_iff.2 fun t ↦ mem_algebraicHull.2 (algebraic t))
  simpa [trdeg_algebraicHull_eq_pointDim] using trdeg_le_of_injective _ (inclusion_injective le)

theorem pointDim_mono [Finite σ] [Finite τ] {c : σ → L} {x : τ → L} (h : range c ⊆ range x) :
    pointDim K c ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun i ↦ isAlgebraic_adjoin_of_mem K (h (mem_range_self i))

theorem exists_finset_algebraicIndependent_card_eq_pointDim [Finite σ] (x : σ → L) :
    ∃ T : Finset σ, T.card = pointDim K x ∧ AlgebraicIndependent K (fun t : T ↦ x t) ∧
      ∀ s, IsAlgebraic (adjoin K (range fun t : T ↦ x t)) (x s) := by
  obtain ⟨T, independent, algebraic⟩ := exists_algebraicIndependent_restrict K x
  lift T to Finset σ using T.toFinite
  simp only [← isAlgebraic_adjoin_iff] at algebraic
  have same : pointDim K (fun t : T ↦ x t) = pointDim K x :=
    (pointDim_mono (range_comp_subset_range _ x)).antisymm (pointDim_le_of_isAlgebraic algebraic)
  exact ⟨T, by simpa using independent.pointDim_eq_card.symm.trans same, independent, algebraic⟩

theorem pointDim_le_of_mem_span [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (mem : ∀ t, y t ∈ Submodule.span K (range x)) : pointDim K y ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun t ↦ isAlgebraic_adjoin_iff.2
    (isAlgebraic_algebraMap (⟨y t, Algebra.span_le_adjoin K _ (mem t)⟩ : Algebra.adjoin K _))

theorem Algebra.EssFiniteType.exists_isTranscendenceBasis_algebraicHull
    (fg : EssFiniteType K L) (S : Set L) :
    ∃ (p : ℕ) (τ : Fin p → algebraicHull K S), IsTranscendenceBasis K τ ∧ ∀ i, ↑(τ i) ∈ S := by
  obtain ⟨T, independent, algebraic⟩ := exists_algebraicIndependent_restrict K ((↑) : S → L)
  have : Finite T := finite_of_algebraicIndependent independent
  have subset : S ⊆ algebraicHull K (range fun a : T ↦ (a : L)) :=
    fun a ha ↦ mem_algebraicHull.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (algebraic ⟨a, ha⟩))
  have basis : IsTranscendenceBasis K fun a : T ↦
      (⟨a, subset_algebraicHull (Subtype.coe_prop _)⟩ : algebraicHull K S) :=
    isTranscendenceBasis_of_isAlgebraic independent fun _ mem ↦
      mem_algebraicHull.1 (algebraicHull_subset subset mem)
  exact ⟨_, _, basis.comp_equiv (Finite.equivFin T).symm, fun _ ↦ Subtype.coe_prop _⟩

theorem pointDim_le_fintypeCard [Fintype σ] (x : σ → L) : pointDim K x ≤ Fintype.card σ := by
  obtain ⟨T, card_eq, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  exact card_eq ▸ T.card_le_univ

theorem pointDim_le_iff_forall_not_algebraicIndependent [Finite σ] {x : σ → L} {a : ℕ} :
    pointDim K x ≤ a ↔ ∀ j : Fin (a + 1) → σ, ¬ AlgebraicIndependent K (x ∘ j) := by
  refine ⟨fun dim_le j independent => ?_, fun dependent => ?_⟩
  · have le : pointDim K (x ∘ j) ≤ pointDim K x :=
      pointDim_mono (range_comp_subset_range j x)
    rw [independent.pointDim_eq_card, Fintype.card_fin] at le
    omega
  · by_contra! lt_dim
    obtain ⟨T, card_eq, independent, -⟩ :=
      exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
    obtain ⟨j⟩ : Nonempty (Fin (a + 1) ↪ T) :=
      Function.Embedding.nonempty_of_card_le (by simpa [card_eq] using lt_dim)
    exact dependent (fun i => j i) (independent.comp j j.injective)

theorem pointDim_algebraicClosure [Finite σ] (x : σ → L) :
    pointDim (algebraicClosure K L) x = pointDim K x :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [pointDim_le_iff_forall_not_algebraicIndependent,
    Algebra.IsAlgebraic.algebraicIndependent_iff K (algebraicClosure K L)]

theorem exists_forall_mem_algebraicHull_comp [Finite σ] [Nonempty σ] {x : σ → L} {n : ℕ}
    (le : pointDim K x ≤ n) : ∃ T : Fin n → σ, ∀ i, x i ∈ algebraicHull K (range (x ∘ T)) := by
  obtain ⟨S, card, -, algebraic⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  obtain ⟨e⟩ : Nonempty (S ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa [card])
  refine ⟨Function.extend e (↑) (Classical.arbitrary _), fun i ↦ ?_⟩
  refine algebraicHull_subset (range_subset_iff.2 fun j ↦ ?_) (mem_algebraicHull.2 (algebraic i))
  exact subset_algebraicHull ⟨e j, by simp [e.injective.extend_apply]⟩

theorem pointDim_sum_elim [Finite σ] [Finite τ] (c : σ → L) (x : τ → L) :
    pointDim K (Sum.elim c x) = pointDim K c + pointDim (adjoin K (range c)) x := by
  set E := adjoin K (range c)
  have tower : Algebra.trdeg K (adjoin K (range (Sum.elim c x))) =
      Algebra.trdeg K E + Algebra.trdeg E (adjoin E (range x)) := by
    rw [trdeg_add_eq K E, Sum.elim_range]
    exact (equivOfEq (adjoin_adjoin_left K (range c) (range x))).trdeg_eq.symm
  rw [trdeg_adjoin_eq_pointDim, trdeg_adjoin_eq_pointDim, trdeg_adjoin_eq_pointDim] at tower
  exact mod_cast tower

end Field
