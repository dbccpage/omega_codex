import Gln.AnabelianGeometry.PadicSection.Covers.GenericFibre
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.SimpleExtensionIndependence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open SectionsAndComplements.FunctionField₂ Curve Module GenericFibre
open AnabelianReciprocityLaw.Layers.SectionRiemann (exists_algebra_ratFunc)
open scoped Pointwise IntermediateField

namespace Riemann

section Fields
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] {f t : F} {N : ℕ}

theorem polesLE_iff : PolesLE K f t N ↔ ∀ P : ValuationSubring F, IsPlace K P →
    P.valuation f ≤ P.valuation 1 ∨ P.valuation f ≤ P.valuation (t ^ N) := by
  refine forall₂_congr fun P _ => ?_
  rw [(pow_left_mono N).map_max, le_max_iff, one_pow, map_one, map_pow]

theorem polesLE_algebraMap_iff [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsAlgebraic F E] :
    PolesLE K (algebraMap F E f) (algebraMap F E t) N ↔ PolesLE K f t N := by
  have : Function.Surjective fun w : ValuationSubring E => w.comap (algebraMap F E) := exists_comap_eq
  rw [polesLE_iff, polesLE_iff, this.forall]
  refine forall_congr' fun w => ?_
  rw [isPlace_comap_iff, valuation_comap_le_iff, valuation_comap_le_iff, map_one (algebraMap F E),
    map_pow (algebraMap F E)]

variable (K t N) in
def space : Submodule K F where
  carrier := {f | PolesLE K f t N}
  zero_mem' P _ := by simp
  add_mem' hf hg P hP := P.valuation.map_add_le (hf P hP) (hg P hP)
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP.mem c))).trans (hf P hP)

open AbsoluteGrothendieck.ClassGroupPTorsion.C in
variable (N) in
theorem exists_le_rank_space [CharZero K] [IsAlgClosed K] (hF : IsCurve K F)
    (ht : Transcendental K t) : FiniteDimensional K⟮t⟯ F ∧ ∃ g n : ℕ, genus K F = g ∧
      n ≤ Module.rank K (space K t N) ∧ N * finrank K⟮t⟯ F + 1 ≤ n + g := by
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc hF
  obtain ⟨hfin, hdeg⟩ := finrank_eq_deg_poleDivisor₂ ht
  have := finiteDimensional_riemannRochSpace₂ ((N : ℤ) • poleDivisor₇ K t)
  refine ⟨hfin, _, finrank K (RiemannRochSubmodule₅ ((N : ℤ) • poleDivisor₇ K t)), genus_eq_gen K F,
    (finrank_eq_rank _ _).trans_le (Submodule.rank_mono fun f hf => ?_), ?_⟩
  · obtain rfl | h0 := eq_or_ne f 0
    · exact zero_mem _
    refine polesLE_iff.2 fun P hP => ?_
    let V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K F := ⟨P, hP.mem, hP.ne⟩
    have h := ((mem_riemannRochSpace _ _).1 hf).resolve_left h0 V
    rw [Finsupp.smul_apply, poleDivisor_apply₅] at h
    refine (max_choice 0 (-AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V t)).imp (fun e => (val_le_iff V h0 one_ne_zero).2 ?_)
      fun e => (val_le_iff V h0 (pow_ne_zero N (ne_zero_of_transcendental₄ ht))).2 ?_
    · simpa [e, ord_one] using h
    · simpa [e, ord_pow] using h
  · have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (k := K) (F := F)).1 ((N : ℤ) • poleDivisor₇ K t)
    rw [deg_smul, ← hdeg, riemannRochDim_eq_finrank] at this
    zify
    linarith

end Fields

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {t : X.F} {N : ℕ}

theorem polesLE_constants_iff {f x : X.Ω} : PolesLE X.constants f x N ↔ PolesLE X.k f x N := by
  simp only [PolesLE, isPlace_constants_iff]

theorem polesLE_apply {f x : X.Ω} (h : PolesLE X.k f x N) (σ : X.Galois) :
    PolesLE X.k (σ f) (σ x) N := by
  rw [polesLE_iff] at h ⊢
  refine (MulAction.surjective σ).forall.2 fun w hw => ?_
  rw [← map_pow σ, ← map_one σ, valuation_smul_le_iff, valuation_smul_le_iff]
  exact h w ((isPlace_smul_iff σ).1 hw)

variable {M : Type} [Field M] [Algebra X.F M] [Algebra M X.Ω] [IsScalarTower X.F M X.Ω]
  [Algebra X.constants M] [IsScalarTower X.constants M X.Ω]

theorem finrank_adjoin_le (ht : Transcendental X.k t)
    (hM : FiniteDimensional X.constants⟮algebraMap X.F M t⟯ M) :
    finrank X.k⟮t⟯ X.F ≤ finrank X.constants⟮algebraMap X.F M t⟯ M := by
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank X.k⟮t⟯ X.F))
  have h := (linearDisjoint_constants X).linearIndependent_right' (AbsoluteGrothendieck.ReductionOfPlaces.on_pow_mul ht u hu)
  rw [IsScalarTower.algebraMap_eq X.F M X.Ω] at h
  replace h : LinearIndependent X.constants fun i : ℕ × _ => algebraMap X.F M (t ^ i.1 * u i.2) :=
    .of_comp (IsScalarTower.toAlgHom X.constants M X.Ω).toLinearMap h
  simp only [map_mul, map_pow] at h
  simpa using (AbsoluteGrothendieck.ReductionOfPlaces.on_of_pow _ (fun i => algebraMap X.F M (u i)) h).fintype_card_le_finrank

variable [Algebra X.k M] [IsScalarTower X.k X.F M] [IsScalarTower X.k X.constants M]

theorem rank_space_le (hM : ∀ f : M, algebraMap M X.Ω f ∈ X.geometric) :
    Module.rank X.constants (space X.constants (algebraMap X.F M t) N) ≤
      Module.rank X.k (space X.k t N) := by
  have : Algebra.IsAlgebraic M X.Ω := .tower_top (K := X.F) M
  let β := Basis.ofVectorSpace X.k (space X.k t N)
  suffices h : space X.constants (algebraMap X.F M t) N ≤
      .span X.constants (Set.range fun j => algebraMap X.F M (β j)) from
    (Submodule.rank_mono h).trans ((rank_span_le _).trans (Cardinal.mk_range_le.trans β.mk_eq_rank''.le))
  intro f hf
  let b := Basis.ofVectorSpace X.k X.constants
  obtain ⟨s, u, hu⟩ := exists_sum_eq_of_mem_geometric b (hM f)
  replace hf := polesLE_constants_iff.1 ((polesLE_algebraMap_iff (E := X.Ω)).2 hf)
  rw [← hu, ← IsScalarTower.algebraMap_apply] at hf
  have hmem (i) (hi : i ∈ s) : PolesLE X.k (u i) t N := by
    rw [← polesLE_algebraMap_iff (E := X.Ω), ← polesLE_constants_iff]
    refine mem_of_forall_sum_apply_smul b.linearIndependent (space _ (algebraMap X.F X.Ω t) N) s
      (fun i => algebraMap X.F X.Ω (u i))
      (X.restrictConstants_surjective.forall.2 fun σ => polesLE_constants_iff.2 ?_) hi
    simpa [Algebra.smul_def] using polesLE_apply hf σ
  obtain rfl : ∑ i ∈ s, b i • algebraMap X.F M (u i) = f := by
    refine (algebraMap M X.Ω).injective (.trans ?_ hu)
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rfl
  refine sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.span_subset_span X.k _ _ ?_)
  have := Submodule.apply_mem_span_image_of_mem_span
    ((IsScalarTower.toAlgHom X.k X.F M).toLinearMap ∘ₗ (space X.k t N).subtype)
    (β.mem_span ⟨_, hmem i hi⟩)
  rwa [← Set.range_comp] at this

end Riemann

open Riemann in
theorem riemannStep : RiemannStep := by
  intro p _ X t N ht
  obtain ⟨hfin, g, n, hg, hn, h⟩ := exists_le_rank_space N (isCurve_sup_geometric (⊥ : X.Cover))
    (((transcendental_algebraMap_iff (algebraMap X.F ↥(⊥ ⊔ X.geometric)).injective).2 ht).extendScalars _)
  rw [← geometricGenus_eq, geometricGenus_bot] at hg
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank
    (hn.trans (rank_space_le fun f => (bot_sup_eq X.geometric).le f.2))
  exact ⟨g, n, fun i => f i, hg, hf.map' _ (Submodule.ker_subtype _), fun i => (f i).2,
    (Nat.succ_le_succ (Nat.mul_le_mul_left N (finrank_adjoin_le ht hfin))).trans h⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
