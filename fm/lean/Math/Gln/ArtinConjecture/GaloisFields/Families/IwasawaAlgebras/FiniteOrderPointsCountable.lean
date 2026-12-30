import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.FiniteOrderHomomorphisms
set_option autoImplicit false
set_option maxHeartbeats 400000
open ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointCountability

theorem pComplete_auxCoefficientRing {B : ArtinGalois.Fam.Base} (c : Coef B) : ArtinSoluble.PComplete B.p c.WW := by
  obtain ⟨⟨_, _, -, -, huO, -, ⟨_, _, hcW, hmW, -, -⟩⟩, -⟩ := coefficientRingProperties_holds B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have hp : ¬ IsUnit (B.p : c.O) := fun hu => by
    have h1 : ‖((B.p : c.O) : DworkFamily.St.Ql B.p)‖ = 1 := (huO _).1 hu
    have h2 : ‖(B.p : PadicAlgCl B.p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[B.p] (PadicAlgCl B.p)), PadicAlgCl.norm_extends]
      exact Padic.norm_p_lt_one
    exact h2.ne (by simpa using h1)
  refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
  rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
  exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hp)

variable [CanP] {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem countable_finiteOrderPoints (S : Slice a b) : {X | S.IsFiniteOrderSlicePoint X}.Countable := by
  have := B.fp
  have := pComplete_auxCoefficientRing b.c'
  have := S.fin
  let al := algebraMap (A.IW b.c') S.Λ
  let T := {F : A.IW b.c' →+* PadicComplexUltrapower B.p | (∀ o, F (algebraMap b.c'.WW _ o) = (ArtinGalois.Fam.WW (Oof B b.c'.Ep)).subtype o) ∧
    ∀ g, IsOfFinOrder (F (ArtinSoluble.Iwasawa.of _ g))}
  have hT : T.Countable := countable_finOrder (p := B.p) _
  refine (hT.biUnion fun f _ => (finite_ext (S := S.Λ) f).countable).mono ?_
  intro X hX
  exact Set.mem_biUnion (x := X.comp al) ⟨fun o => hX.1 o, hX.2⟩ rfl

end ArtinGaloisProofs.FiniteOrderPointCountability

theorem ArtinGalois.ZX.finiteOrderCountableAll_holds : ArtinGalois.ZX.FiniteOrderCountableAll := by
  unfold ArtinGalois.ZX.FiniteOrderCountableAll
  intro _
  unfold ArtinGalois.ZW.FiniteOrderCountableAll
  unfold ArtinGalois.ZW.FiniteOrderPointsCountable ArtinGalois.ZW.AllSl
  intro _ J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _
  exact ArtinGaloisProofs.FiniteOrderPointCountability.countable_finiteOrderPoints Sl
