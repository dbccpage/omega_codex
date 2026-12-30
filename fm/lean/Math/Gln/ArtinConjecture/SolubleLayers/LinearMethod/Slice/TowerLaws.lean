import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.PrimitiveLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.TwistNorm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AmplenessDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Layers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArtinFormalismGroupRing
import Gln.ArtinConjecture.SolubleLayers.Main.SliceLaws
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open KuriharaNumbers Fam.CentralTwist
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [Fam.IsIso D.B] {X : R.Slice D.toR} (𝒯 : Fam.Tower D X.Λ) (V : Fam.Values D.B D.basic)

local instance Inst.cnl : CA.IsCNL X.Λ := ⟨⟩

structure Inst.Hyp : Prop where
  laws : V.Laws
  prim : Fam.Prim D V (𝒯.forms (Z.reached_K _))
  mu : ∃ ζ : X.Λ, IsPrimitiveRoot ζ p
  F : Main.SliceFamilyLaws X
  H : (𝒯.fam _ (Z.reached_K _)).H = X.H

def Inst.AtR : Prop := ∀ (L : D.Layer) h, L.Clean X.n → (𝒯.fam L.U h).EulerAt D.R ∧
  ∀ w ∈ D.R, ∀ φ : D.GK, w.IsFrob L.U φ → ((𝒯.fam L.U h).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev

theorem Inst.pR {L : LimitField p} {T : KuriharaLevel L} (h : D.R ⊆ T.S) : D.pR ⊆ T.S := Set.union_subset T.level.2 h

theorem Inst.centre_coef (L : Fld D) (T : KuriharaLevel L.U) (a) : centre D X.Λ L.le_K T.S (algebraMap X.Λ _ a) = algebraMap X.Λ _ a := by
  rw [IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ (Cl L.U.toSubgroup T.S)), centre, Edge.twist_algebraMap, AlgHomClass.commutes]

open Inst

end ArtinSoluble.L.SliceTheory
