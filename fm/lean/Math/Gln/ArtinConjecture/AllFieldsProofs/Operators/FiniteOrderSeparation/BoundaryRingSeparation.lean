import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.CompleteQuotient
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.SpecialisationKernel
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.FlatIntersection
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.FiniteOrderPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem finite_chars (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup →* ℂ_[p]) := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have hn : 0 < Nat.card (G ⧸ U.toSubgroup) := Nat.card_pos
  refine Finite.of_injective (fun (χ : G ⧸ U.toSubgroup →* ℂ_[p]) (h : G ⧸ U.toSubgroup) =>
    (⟨χ h, by rw [Polynomial.mem_nthRootsFinset hn, ← map_pow, pow_card_eq_one', map_one]⟩ :
      (Polynomial.nthRootsFinset (Nat.card (G ⧸ U.toSubgroup)) (1 : ℂ_[p])))) ?_
  intro χ χ' e
  ext h
  exact congrArg Subtype.val (congrFun e h)

theorem sep_bdry (E : Edge p G) (b : E.𝔸 (ArtinSoluble.Iwasawa (Z2 p) G))
    (hb : ∀ (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]) [IsLocalRing (Pt U φ)] [PComplete p (Pt U φ)]
      [IsLocalHom (Ideal.Quotient.mk (RingHom.ker (ev U φ)))], E.spec (Ideal.Quotient.mk (RingHom.ker (ev U φ))) b = 0) :
    b = 0 := by
  refine ArtinSoluble.Iwasawa.Adic.eq_zero (E.𝕀 (ArtinSoluble.Iwasawa (Z2 p) G)) fun k => ?_
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal (Z2 p)) (PComplete.mem_maximalIdeal p (Z2 p)) k
  have hA : RingHom.ker (proj (A := Z2 p) U) ≤ (maximalIdeal (ArtinSoluble.Iwasawa (Z2 p) G)) ^ k := by
    rw [ker_proj, augIdeal_le]
    intro g hg
    rw [maximalIdeal_eq]
    simpa using hU g hg
  have hφ : ∀ φ : G ⧸ U.toSubgroup →* ℂ_[p], b ∈ (RingHom.ker (ev U φ)).map (algebraMap _ (E.𝔸 (ArtinSoluble.Iwasawa (Z2 p) G))) := by
    intro φ
    have := quot_isLocalRing _ (ker_ne_top U φ)
    have := quot_pComplete (RingHom.ker (ev U φ)) p
    have := quot_isLocalHom (RingHom.ker (ev U φ))
    exact mem_of_spec_eq_zero E _ (hb U φ)
  have := finite_chars (p := p) U
  have hb' := mem_map_of_flat (RingHom.ker (proj (A := Z2 p) U)) (fun φ => RingHom.ker (ev U φ))
    (fun φ => ker_proj_le U φ) (fun a ha => by
      rw [RingHom.mem_ker]
      exact proj_eq_zero U fun φ => RingHom.mem_ker.1 (Ideal.mem_iInf.1 ha φ)) hφ
  have hle : (RingHom.ker (proj (A := Z2 p) U)).map (algebraMap _ (E.𝔸 (ArtinSoluble.Iwasawa (Z2 p) G))) ≤
      E.𝕀 (ArtinSoluble.Iwasawa (Z2 p) G) ^ k := by
    refine (Ideal.map_mono hA).trans ?_
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) k
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply _ (ArtinSoluble.Iwasawa (ArtinSoluble.Iwasawa (Z2 p) G) G)]
    exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I ha)
  exact hle hb'

end ArtinAllFieldsProofs.FlatBoundarySeparation
