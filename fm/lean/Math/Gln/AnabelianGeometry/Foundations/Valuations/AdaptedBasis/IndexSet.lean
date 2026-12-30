import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.ApproximatingElements

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (A : ValuationSubring F) (t : F)
  (S : Finset (ValuationSubring L)) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A)
  (e : ValuationSubring L → ℕ)
  (hfd : ∀ O' (h : O' ∈ S), letI := (residueFieldMapOver₂ A O' ((hS O').1 h)).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O'))
  (hπ : ∀ O' ∈ S, ∃ π : L, O'.valuation π < 1 ∧
      (∀ y : L, O'.valuation y < 1 → O'.valuation y ≤ O'.valuation π) ∧
      O'.valuation (algebraMap F L t) = O'.valuation π ^ e O')
  (ht0 : t ≠ 0) (hU : ∀ O ∈ S, isDiscreteWithNonunit O (algebraMap F L t))

def nthValuationRingAbove (k : Fin S.card) : ValuationSubring L := (S.equivFin.symm k).1

theorem nthValuationRingAbove_mem (k : Fin S.card) : nthValuationRingAbove S k ∈ S := (S.equivFin.symm k).2

theorem nthValuationRingAbove_inj {k k' : Fin S.card} (h : nthValuationRingAbove S k = nthValuationRingAbove S k') : k = k' :=
  S.equivFin.symm.injective (Subtype.ext h)

abbrev TvI : Type :=
  {x : Fin S.card × Fin (S.sup e + 1) × Fin (S.sup (residueDegreeAbove A S hS) + 1) //
    x.2.1.1 < e (nthValuationRingAbove S x.1) ∧ x.2.2.1 < residueDegreeAbove A S hS (nthValuationRingAbove S x.1)}

variable {A t S hS e}

def indexValuationRing (x : TvI A S hS e) : ValuationSubring L := nthValuationRingAbove S x.1.1
def indexLevel (x : TvI A S hS e) : ℕ := x.1.2.1.1
def indexResiduePosition (x : TvI A S hS e) : ℕ := x.1.2.2.1

def indexResidueLift (x : TvI A S hS e) : L := residueBasisLift A S hS hfd (indexValuationRing x) (indexResiduePosition x)

def indexApproximatingElement (x : TvI A S hS e) : L :=
  approximatingElement t S ht0 hU (indexValuationRing x) (uniformizerAbove t S e hπ (indexValuationRing x) ^ indexLevel x * indexResidueLift hfd x)

theorem isAdaptedValuationFamily_holds : IsAdaptedValuationFamily A t S e (uniformizerAbove t S e hπ) (indexValuationRing (A := A) (hS := hS) (e := e)) indexLevel
    (indexApproximatingElement hfd hπ ht0 hU) (indexResidueLift hfd) := by
  have hpiB : ∀ B ∈ S, uniformizerAbove t S e hπ B ∈ B := fun B hB =>
    B.mem_of_valuation_le_one _ (uniformizerAbove_spec t S e hπ B hB).1.le
  have hyB : ∀ x : TvI A S hS e,
      uniformizerAbove t S e hπ (indexValuationRing x) ^ indexLevel x * indexResidueLift hfd x ∈ indexValuationRing x := fun x =>
    (indexValuationRing x).mul_mem _ _ ((indexValuationRing x).pow_mem (hpiB _ (nthValuationRingAbove_mem S _)) _)
      (residueBasisLift_mem A S hS hfd _ _ (nthValuationRingAbove_mem S _))
  refine ⟨hS, fun x => nthValuationRingAbove_mem S _, fun B hB => ?_, fun x => x.2.1, fun x B hB => ?_,
    fun x B hB hne => ?_, fun x => ?_, fun x => residueBasisLift_mem A S hS hfd _ _ (nthValuationRingAbove_mem S _), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := uniformizerAbove_spec t S e hπ B hB
    refine ⟨fun h0 => ?_, h1, h3⟩
    have hT := (hU B hB).2
    have h4 := h2 _ hT
    rw [h0, map_zero] at h4
    have h5 : B.valuation (algebraMap F L t) = 0 := le_antisymm h4 zero_le
    rw [Valuation.zero_iff] at h5
    exact ht0 ((map_eq_zero_iff _ (algebraMap F L).injective).mp h5)
  · exact (approximatingElement_spec t S ht0 hU (indexValuationRing x) _ (nthValuationRingAbove_mem S _) (hyB x)).1 B hB
  · exact (approximatingElement_spec t S ht0 hU (indexValuationRing x) _ (nthValuationRingAbove_mem S _) (hyB x)).2.2 B hB (Ne.symm hne)
  · exact (approximatingElement_spec t S ht0 hU (indexValuationRing x) _ (nthValuationRingAbove_mem S _) (hyB x)).2.1
  · intro B hB j
    have hBS : B ∈ S := (hS B).2 hB
    letI := (residueFieldMapOver₂ A B hB).toAlgebra
    let β := residueBasisAbove A S hS hfd B hBS
    have hrg : ∀ x : (Finset.univ.filter (fun i : TvI A S hS e => indexValuationRing i = B ∧ indexLevel i = j)),
        indexValuationRing x.1 = B := fun x => (Finset.mem_filter.mp x.2).2.1
    let φ : (Finset.univ.filter (fun i : TvI A S hS e => indexValuationRing i = B ∧ indexLevel i = j)) →
        Fin (residueDegreeAbove A S hS B) := fun x => ⟨indexResiduePosition x.1, by
      have h := x.1.2.2
      have h2 : nthValuationRingAbove S x.1.1.1 = B := hrg x
      rw [h2] at h; exact h⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      have hl : indexResiduePosition x.1 = indexResiduePosition y.1 := by
        have := congrArg Fin.val hxy
        exact this
      have hk : x.1.1.1 = y.1.1.1 := nthValuationRingAbove_inj S ((hrg x).trans (hrg y).symm)
      have hj : indexLevel x.1 = indexLevel y.1 :=
        ((Finset.mem_filter.mp x.2).2.2).trans ((Finset.mem_filter.mp y.2).2.2).symm
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext hk (Prod.ext (Fin.ext hj) (Fin.ext hl))
    have hfam : (fun l : (Finset.univ.filter (fun i : TvI A S hS e => indexValuationRing i = B ∧ indexLevel i = j)) =>
        residueOrZero₂ B (indexResidueLift hfd l.1)) = β ∘ φ := by
      funext x
      simp only [Function.comp, indexResidueLift]
      rw [hrg x]
      exact residue_residueBasisLift_eq A S hS hfd B hBS _ _
    rw [hfam]
    exact β.linearIndependent.comp φ hφ

end
