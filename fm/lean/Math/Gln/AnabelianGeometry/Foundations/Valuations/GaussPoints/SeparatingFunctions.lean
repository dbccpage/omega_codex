import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.StrictSmallness

noncomputable section

namespace PadicSections
namespace G

section R3

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

private lemma mem_comap_algEquiv_iff (σ : F' ≃ₐ[F] F') (u : ValuationSubring F') (x : F') :
    x ∈ u.comap σ.toAlgHom.toRingHom ↔ σ x ∈ u := Iff.rfl

private lemma incomparable_comap_algEquiv_of_ne [Finite (F' ≃ₐ[F] F')] (σ : F' ≃ₐ[F] F')
    (u : ValuationSubring F') (hne : u.comap σ.toAlgHom.toRingHom ≠ u) :
    ¬ u ≤ u.comap σ.toAlgHom.toRingHom ∧ ¬ u.comap σ.toAlgHom.toRingHom ≤ u := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hn : 0 < orderOf σ := hfin.orderOf_pos
  have key : σ ^ (orderOf σ - 1) * σ = 1 := by rw [pow_sub_one_mul hn.ne', pow_orderOf_eq_one]
  have key' : ∀ x, (σ ^ (orderOf σ - 1)) (σ x) = x := fun x => by
    rw [← AlgEquiv.mul_apply, key, AlgEquiv.one_apply]
  constructor
  · intro h
    apply hne
    refine le_antisymm ?_ h
    intro x hx
    have h' : ∀ y ∈ u, σ y ∈ u := fun y hy => (mem_comap_algEquiv_iff σ u y).1 (h hy)
    have hk : ∀ k : ℕ, ∀ y ∈ u, (σ ^ k) y ∈ u := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih => intro y hy; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h' y hy)
    have := hk (orderOf σ - 1) (σ x) ((mem_comap_algEquiv_iff σ u x).1 hx)
    rwa [key'] at this
  · intro h
    apply hne
    refine le_antisymm h ?_
    intro x hx
    have h' : ∀ y, σ y ∈ u → y ∈ u := fun y hy => h ((mem_comap_algEquiv_iff σ u y).2 hy)
    have hk : ∀ k : ℕ, ∀ y, (σ ^ k) y ∈ u → y ∈ u := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih => intro y hy; rw [pow_succ, AlgEquiv.mul_apply] at hy; exact h' _ (ih _ hy)
    refine (mem_comap_algEquiv_iff σ u x).2 (hk (orderOf σ - 1) (σ x) ?_)
    rw [key']
    exact hx

private lemma comap_algEquiv_valuation_lt_one_iff (σ : F' ≃ₐ[F] F') (u : ValuationSubring F') (x : F') :
    (u.comap σ.toAlgHom.toRingHom).valuation x < 1 ↔ u.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_zero_or_inv_notMem, valuation_lt_one_iff_mem_and_zero_or_inv_notMem, mem_comap_algEquiv_iff, mem_comap_algEquiv_iff,
    map_inv₀]
  simp

end R3

private lemma isClosed_setOf_bool_eval_three {X : Type} (x y z : X) (P : Bool → Bool → Bool → Prop) :
    IsClosed {f : X → Bool | P (f x) (f y) (f z)} := by
  have hc : Continuous (fun f : X → Bool => (f x, f y, f z)) :=
    (continuous_apply x).prodMk ((continuous_apply y).prodMk (continuous_apply z))
  exact (isClosed_discrete {p : Bool × Bool × Bool | P p.1 p.2.1 p.2.2}).preimage hc

private lemma isOpen_setOf_bool_eval_two {X : Type} (x y : X) (P : Bool → Bool → Prop) :
    IsOpen {f : X → Bool | P (f x) (f y)} := by
  have hc : Continuous (fun f : X → Bool => (f x, f y)) :=
    (continuous_apply x).prodMk (continuous_apply y)
  exact (isOpen_discrete {p : Bool × Bool | P p.1 p.2}).preimage hc

def valuationRingIndicators {k₁ F' : Type} [Field k₁] [Field F'] (ι : k₁ →+* F') (O : ValuationSubring k₁) :
    Set (F' → Bool) :=
  {f | f 0 = true ∧ f 1 = true} ∩
    (⋂ x : F', ⋂ y : F', {f | f x = true → f y = true → f (x + y) = true}) ∩
    (⋂ x : F', ⋂ y : F', {f | f x = true → f y = true → f (x * y) = true}) ∩
    (⋂ x : F', {f | f x = true → f (-x) = true}) ∩
    (⋂ x : F', {f | f x = true ∨ f x⁻¹ = true}) ∩
    (⋂ c : k₁, {f | f (ι c) = true ↔ c ∈ O})

private lemma isClosed_valuationRingIndicators {k₁ F' : Type} [Field k₁] [Field F'] (ι : k₁ →+* F')
    (O : ValuationSubring k₁) : IsClosed (valuationRingIndicators ι O) := by
  refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_setOf_bool_eval_three (0 : F') 1 1 (fun a b _ => a = true ∧ b = true)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_setOf_bool_eval_three x y (x + y) (fun a b c => a = true → b = true → c = true)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_setOf_bool_eval_three x y (x * y) (fun a b c => a = true → b = true → c = true)
  · exact isClosed_iInter fun x =>
      isClosed_setOf_bool_eval_three x (-x) (-x) (fun a b _ => a = true → b = true)
  · exact isClosed_iInter fun x =>
      isClosed_setOf_bool_eval_three x x⁻¹ x⁻¹ (fun a b _ => a = true ∨ b = true)
  · exact isClosed_iInter fun c =>
      isClosed_setOf_bool_eval_three (ι c) (ι c) (ι c) (fun a _ _ => (a = true ↔ c ∈ O))

private lemma exists_valuationSubring_of_mem_valuationRingIndicators {k₁ F' : Type} [Field k₁] [Field F'] (ι : k₁ →+* F')
    (O : ValuationSubring k₁) (f : F' → Bool) (hf : f ∈ valuationRingIndicators ι O) :
    ∃ u : ValuationSubring F', (∀ x, x ∈ u ↔ f x = true) ∧ valuationLiesOverAlong ι O u := by
  simp only [valuationRingIndicators, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, hadd⟩, hmul⟩, hneg⟩, hinv⟩, hov⟩ := hf
  refine ⟨{ carrier := {x | f x = true}
            mul_mem' := fun {a b} ha hb => hmul a b ha hb
            one_mem' := h1
            add_mem' := fun {a b} ha hb => hadd a b ha hb
            zero_mem' := h0
            neg_mem' := fun {a} ha => hneg a ha
            mem_or_inv_mem' := hinv }, fun x => Iff.rfl, fun c => hov c⟩

open Classical in
private lemma decide_mem_valuationRingIndicators {k₁ F' : Type} [Field k₁] [Field F'] (ι : k₁ →+* F')
    (O : ValuationSubring k₁) (u : ValuationSubring F') (hu : valuationLiesOverAlong ι O u) :
    (fun x => decide (x ∈ u)) ∈ valuationRingIndicators ι O := by
  simp only [valuationRingIndicators, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨zero_mem u, one_mem u⟩, fun x y hx hy => add_mem hx hy⟩,
    fun x y hx hy => mul_mem hx hy⟩, fun x hx => neg_mem hx⟩, fun x => u.mem_or_inv_mem x⟩,
    fun c => hu c⟩

def smallWithConjugateNearOne {F F' : Type} [Field F] [Field F'] [Algebra F F'] (σ : F' ≃ₐ[F] F') (y : F') :
    Set (F' → Bool) :=
  {f | f y = true ∧ (y = 0 ∨ ¬ f y⁻¹ = true)} ∩
    {f | f (σ y - 1) = true ∧ (σ y - 1 = 0 ∨ ¬ f (σ y - 1)⁻¹ = true)}

private lemma isOpen_smallWithConjugateNearOne {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (σ : F' ≃ₐ[F] F') (y : F') : IsOpen (smallWithConjugateNearOne σ y) :=
  (isOpen_setOf_bool_eval_two y y⁻¹ (fun a b => a = true ∧ (y = 0 ∨ ¬ b = true))).inter
    (isOpen_setOf_bool_eval_two (σ y - 1) (σ y - 1)⁻¹ (fun a b => a = true ∧ (σ y - 1 = 0 ∨ ¬ b = true)))

private lemma mem_smallWithConjugateNearOne_iff {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (σ : F' ≃ₐ[F] F') (y : F') (u : ValuationSubring F') (f : F' → Bool)
    (hu : ∀ x, x ∈ u ↔ f x = true) :
    f ∈ smallWithConjugateNearOne σ y ↔ u.valuation y < 1 ∧ u.valuation (σ y - 1) < 1 := by
  simp only [smallWithConjugateNearOne, Set.mem_inter_iff, Set.mem_ofPred_eq, valuation_lt_one_iff_mem_and_zero_or_inv_notMem, hu]

theorem finiteFunctionsSeparateConjugates_holds : FiniteFunctionsSeparateConjugates := by
  intro k₁ F F' _ _ _ _ _ O hfd hmove
  classical
  have : FiniteDimensional F F' := hfd
  have : Finite (F' ≃ₐ[F] F') := inferInstance
  set ι := (algebraMap F F').comp (algebraMap k₁ F) with hι
  have hC : IsCompact (valuationRingIndicators ι O) := (isClosed_valuationRingIndicators ι O).isCompact
  have hcov : ∀ σ : F' ≃ₐ[F] F', σ ≠ 1 →
      ∃ t : Finset F', valuationRingIndicators ι O ⊆ ⋃ y ∈ t, smallWithConjugateNearOne σ y := by
    intro σ hσ
    refine hC.elim_finite_subcover (smallWithConjugateNearOne σ) (fun y => isOpen_smallWithConjugateNearOne σ y) ?_
    intro f hf
    obtain ⟨u, hu, hov⟩ := exists_valuationSubring_of_mem_valuationRingIndicators ι O f hf
    obtain ⟨h1, h2⟩ := incomparable_comap_algEquiv_of_ne σ u (hmove σ hσ u hov)
    obtain ⟨y, hy1, hy2⟩ := exists_lt_one_and_sub_one_lt_one_of_incomparable u _ h1 h2
    refine Set.mem_iUnion.mpr ⟨y, (mem_smallWithConjugateNearOne_iff σ y u f hu).2 ⟨hy1, ?_⟩⟩
    have := (comap_algEquiv_valuation_lt_one_iff σ u (y - 1)).1 hy2
    simpa using this
  choose! g hg using hcov
  have := Fintype.ofFinite (F' ≃ₐ[F] F')
  refine ⟨Finset.univ.biUnion g, ?_⟩
  intro σ hσ u hu
  have hfu := decide_mem_valuationRingIndicators ι O u hu
  obtain ⟨y, hy, hyU⟩ := Set.mem_iUnion₂.mp (hg σ hσ hfu)
  refine ⟨y, Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, hy⟩, ?_⟩
  exact (mem_smallWithConjugateNearOne_iff σ y u _ (fun x => by simp)).1 hyU

end G
end PadicSections
