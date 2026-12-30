import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnalyticTower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Bundles.Places
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Multivectors Function

variable {p : ℕ} [Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

variable {D : Setting p} {X : R.Slice D.toR} {S : Lev D} {L : D.Layer} {Q : Finset D.Probe}

variable {𝒯 : Fam.Tower D X.Λ} {V : Fam.Values D.B D.basic} (hM : (SliceTheory.Meas.of 𝒯 V).Layers)
include hM

theorem analytic [Fam.IsIso D.B] (hV : V.Laws) (prim : Fam.Prim D V (𝒯.forms (Z.reached_K _))) (mu : ∃ ζ : X.Λ, IsPrimitiveRoot ζ p) (pure : Pure 𝒯 V) :
    hM.tower.Analytic := fun L s => (pure L s).imp fun N pure Q k n => by
  have s' := R.Setting.Layer.safe_top (D := D.toR)
  filter_upwards [pure Q k n, eventually_extends hM s k, eventually_extends hM s' (k.mono le_top)] with S pure eL eT _
  refine Forms.Extends.analytic _ fun b n => ?_
  obtain ⟨x, C, _, _, _, _, _, _, _, _, _, j, n, inj, pure⟩ := pure b n
  obtain ⟨pt, eL⟩ := eL (fun h => hasPrim (S := S) (Q := Q) 𝒯 hV prim mu h) x C j inj (pure _ (.inl rfl))
  obtain ⟨_, eT⟩ := eT (fun h => hasPrim (S := S) (Q := Q) 𝒯 hV prim mu h) x C j inj (pure _ (.inr rfl))
  exact ⟨⟨x, C, j, pt, inj⟩, n, by rintro _ (rfl | rfl); exacts [eL, eT]⟩

end ArtinSoluble.L.LagrangianBundles
