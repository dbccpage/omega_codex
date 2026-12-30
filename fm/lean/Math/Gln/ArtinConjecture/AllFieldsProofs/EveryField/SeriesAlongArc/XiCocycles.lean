import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}


theorem near_ball {χ : Chars 𝒯.G C} (h : χ ∈ 𝒯.E.nearSet C 1) :
    letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    χ ∈ Chars.ball C .univ ‖𝒯.E.t χ‖ := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  exact Edge.mem_ball_top 𝒯.top (𝒯.E.norm_t_lt χ) le_rfl fun g e => by
    simpa using h.2 g (by rw [𝒯.top]; trivial) e

theorem contCocycle_map_character {A : FiniteBanachAlgebra C} {ι₀ : 𝕆 R →+* A} (pt : IsPoint ι₀) {χ : Chars 𝒯.G C} {ρ : ℝ} (ρ1 : ρ < 1)
    (hχ : χ ∈ Chars.ball C .univ ρ) (z : contCocycles (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt x u)).lin ∅) :
    letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    (fun g => atU (pt.evHom χ) ∘ z.1 g) ∈ Blk.cocycles fun g => (χ (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase ι₀)) := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hf : ∀ y, atU (pt.evHom χ) y = ev (restrictToBase ι₀) y χ := fun y => ev_mapCoeff ι₀ _ y χ
  have zc : IsContCocycle (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt x u)).lin ∅ z.1 := z.2
  have ent : ∀ g, ((locTw 𝒯.π (cpt x u)) g).map (atU (pt.evHom χ)) = (χ (𝒯.π g) : C) • ((cpt x u g).map (restrictToBase ι₀)) := by
    intro g
    ext a b
    show atU (pt.evHom χ) (Iwasawa.of R (𝒯.π g) * algebraMap R _ (cpt x u g a b)) = (χ (𝒯.π g) : C) • (restrictToBase ι₀ (cpt x u g a b))
    rw [map_mul, hf, hf, ev_of, ev_algebraMap, Algebra.smul_def]
  refine ⟨?_, fun g h => ?_⟩
  · letI : Algebra (Iwasawa R 𝒯.G) A := (atU (pt.evHom χ)).toAlgebra
    have pR : IsPoint (restrictToBase ι₀) := pt.comp (algebraMap R (𝕆 R))
    obtain ⟨M, r0, r00, r01, hb⟩ := pR.exists_forall
    have hI : maximalIdeal (Iwasawa R 𝒯.G) ≤
        (maximalIdeal R).map (algebraMap R (Iwasawa R 𝒯.G)) ⊔ Iwasawa.augIdeal R (Set.univ : Set 𝒯.G) := by
      intro a ha
      rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal] at ha
      have e : a = (a - algebraMap R _ (Iwasawa.aug R 𝒯.G a)) + algebraMap R _ (Iwasawa.aug R 𝒯.G a) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
      rw [← Iwasawa.ker_aug, RingHom.mem_ker, map_sub, AlgHom.commutes]
      simp
    have ptf : IsPoint (algebraMap (Iwasawa R 𝒯.G) A) := by
      refine ⟨M, max r0 ρ, le_max_of_le_left r00, max_lt r01 ρ1, fun k a ha => ?_⟩
      have := norm_ev_of_mem (ι := restrictToBase ι₀) (le_max_of_le_left r00) (hb _ (le_max_left _ _))
        (Chars.ball_mono (le_max_right _ _) hχ) k a (Ideal.pow_right_mono hI k ha)
      rw [← hf] at this
      exact this
    refine continuous_pi fun i => ?_
    exact Crys.continuous_of_isCont ptf (zc.cont.map ((Algebra.linearMap (Iwasawa R 𝒯.G) A).comp (LinearMap.proj i)))
  · funext i
    simp only [Function.comp_apply, Pi.add_apply]
    rw [zc.mul g h, MatRep.lin_apply, Pi.add_apply, map_add, RingHom.map_mulVec, ent]


end ArtinAllFieldsProofs.PowerSeriesAlongArc
