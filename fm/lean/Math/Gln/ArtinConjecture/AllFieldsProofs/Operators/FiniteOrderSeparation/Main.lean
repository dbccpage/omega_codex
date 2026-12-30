import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.TensorVanishing
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.BoundaryRingSeparation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.Iwasawa
open ArtinAllFieldsProofs.CentralActionTwist (UnivRing specLin)

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem pt_isDomain (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]) : IsDomain (Pt U φ) :=
  (RingHom.kerLift_injective (ev U φ)).isDomain _

theorem pt_algebraMap_injective (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]) :
    Function.Injective (algebraMap (Z2 p) (Pt U φ)) := by
  intro x y e
  have hinj : Function.Injective (algebraMap (Z2 p) ℂ_[p]) := fun x y e =>
    Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective e)
  apply hinj
  have := congrArg (RingHom.kerLift (ev U φ)) e
  rwa [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk, RingHom.kerLift_mk,
    ev_algebraMap, ev_algebraMap] at this

theorem torsionFree_of {A : Type} [CommRing A] [IsDomain A] [Algebra (Z2 p) A]
    (h : Function.Injective (algebraMap (Z2 p) A)) : Module.IsTorsionFree (Z2 p) A := ⟨fun r hr x y e => by
  have hr0 : algebraMap (Z2 p) A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
  change r • x = r • y at e
  simp only [Algebra.smul_def] at e
  exact mul_left_cancel₀ hr0 e⟩

theorem flat_pt (E : Edge p G) (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]) [IsLocalRing (Pt U φ)] :
    Module.Flat (Z2 p) (E.𝔸 (Pt U φ)) := by
  have := pt_isDomain U φ
  have := quot_pComplete (RingHom.ker (ev U φ)) p
  have := torsionFree_of (pt_algebraMap_injective U φ)
  have : Module.Flat (Z2 p) (Pt U φ) := Module.Flat.of_shrink
  have : IsScalarTower (Z2 p) (Pt U φ) (E.𝔸 (Pt U φ)) := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply (Z2 p) (ArtinSoluble.Iwasawa (Pt U φ) G) (E.𝔸 (Pt U φ)),
      IsScalarTower.algebraMap_apply (Pt U φ) (ArtinSoluble.Iwasawa (Pt U φ) G) (E.𝔸 (Pt U φ)), ArtinSoluble.Iwasawa.algebraMap_apply]
  exact Module.Flat.trans (Z2 p) (Pt U φ) (E.𝔸 (Pt U φ))

theorem sep_main {E : Edge p G} [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] (t : E.𝔸 (UnivRing p G) ⊗[Z2 p] ℂ_[p])
    (h : ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
      [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (ι : O →+* ℂ_[p]), Function.Injective ι → IsPoint ι →
      (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) → ∀ (ψ : UnivRing p G →+* O) [IsLocalHom ψ]
      (hψ : ∀ z : Z2 p, ψ (algebraMap _ _ z) = algebraMap _ O z), (∃ n, 0 < n ∧ ∀ g, (ψ (ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G)) ^ n = 1) → LinearMap.rTensor ℂ_[p] (specLin ψ hψ) t = 0) : t = 0 := by
  have hloc : ∀ (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]), IsLocalRing (Pt U φ) :=
    fun U φ => quot_isLocalRing _ (ker_ne_top U φ)
  have hpc : ∀ (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]), PComplete p (Pt U φ) :=
    fun U φ => quot_pComplete _ p
  have hlh : ∀ (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]), IsLocalHom (Ideal.Quotient.mk (RingHom.ker (ev U φ))) :=
    fun U φ => quot_isLocalHom _
  have hfl : ∀ i : (Σ U : OpenSubgroup G, (G ⧸ U.toSubgroup →* ℂ_[p])), Module.Flat (Z2 p) (E.𝔸 (Pt i.1 i.2)) :=
    fun i => flat_pt E i.1 i.2
  have hinj : Function.Injective (algebraMap (Z2 p) ℂ_[p]) := fun x y e =>
    Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective e)
  have := torsionFree_of hinj
  refine tensor_eq_zero (R := Z2 p) (ι := Σ U : OpenSubgroup G, (G ⧸ U.toSubgroup →* ℂ_[p]))
    (N := fun i => E.𝔸 (Pt i.1 i.2))
    (fun i => specLin (Ideal.Quotient.mk (RingHom.ker (ev i.1 i.2))) (fun z => rfl)) ?_ t ?_
  · intro x hx
    exact sep_bdry E x fun U φ _ _ _ => hx ⟨U, φ⟩
  · rintro ⟨U, φ⟩
    have := quot_isAdicComplete (RingHom.ker (ev U φ))
    have := finite_pt U φ
    exact h (Pt U φ) (RingHom.kerLift (ev U φ)) (RingHom.kerLift_injective _) (isPoint_pt U φ)
      (fun z => by rw [← Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk, ev_algebraMap]; rfl) _ (fun z => rfl)
      ⟨_, Nat.card_pos, fun g => pt_pow U φ g⟩

end ArtinAllFieldsProofs.FlatBoundarySeparation
