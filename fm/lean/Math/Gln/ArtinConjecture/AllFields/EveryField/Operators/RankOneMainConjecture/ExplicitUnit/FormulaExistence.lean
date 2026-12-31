import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.ExplicitLocalUnit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.LocalUnit
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
variable [Fact (7 ≤ p)] {𝔫 : EF.Sh.Num F} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (O : Type) [CommRing O] [IsScal p O] [Algebra ℤ_[p] O] [Algebra (L.Op.Witt p) O] [Ints p O] [Fits p O]

theorem unit_isSupportedAwayFromP : IsSupportedAwayFromP (RankOneMainConjecture.RankOneTateIntegral.unit 𝔬 O).1 := fun A _ Φ Ψ al off => RankOneMainConjecture.RankOneTateIntegral.unit_congr 𝔬 (fun _ => al _) fun a => by
  have fin : (ArtinAllFields.Cx.wild 𝔨.j 𝔫.fld).Finite := have := Fact.mk 𝔨.prime.1; open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad in finite_wild _ _
  have fx (w) (m : w ∈ 𝔬.X) : w.IsFixed := ((𝔬.mem_X w).1 m).imp fun _ => And.right
  rw [← EF.Sh.FixedFieldPlaces.prod_part a fin]; simp only [map_prod]
  refine Finset.prod_congr rfl ((un_surjective 𝔫).forall.2 fun P m => ?_)
  have e := (un_mem_wild_iff_char_eq 𝔫 𝔨.prime.1).1 (fin.mem_toFinset.1 m)
  have i : Place.ofQ p P ∈ 𝔬.X := (𝔬.mem_X _).2 ⟨_, by simp [e], char_ofQ P⟩
  obtain ⟨w, hw⟩ := Z.PadicHeckeCharacter.recip_surj (K := 𝔫.fld) (v := P) (a.map (ArtinAllFields.Cx.ev (un 𝔫 P)).toMonoidHom)
  obtain ⟨d, l, -⟩ := of_weil 𝔫 fx ((un_mem_level_iff 𝔫 fx).2 i) (a := a) hw
  rw [l]
  exact off _ i (fun h => by simpa [e.symm.trans (ofQ_wild.1 h)] using 𝔨.ne) _ ⟨d, (weil 𝔫 w).2⟩

theorem nonempty_formula [Algebra (Z2 p) O] (z2 : ∀ z : Z2 p, Ints.e (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p]))
    (big : ∀ v : B.PrimesAboveP F.K, ∃ j : CompletedUnramifiedIntegers p v.K →+* O, ∀ a, Ints.e (j a) = a.1) : Nonempty (Formula 𝔬 (𝔬.one O)) := by
  have V (v) := (L.Vec.nonempty_vectors B.seven_le (𝔬.M v) .one).some
  choose u h using exists_unitAt 𝔬 V O
  choose j hj using big
  obtain ⟨l, hl, xi⟩ := RankOneMainConjecture.exists_xiLoc 𝔬 V j hj
  refine ⟨V, l, hl, u, h, _, unit_isSupportedAwayFromP 𝔬 O, fun S md => ?_⟩
  obtain ⟨v, un, e⟩ := RankOneMainConjecture.formula 𝔬 V md (interp z2 h md) (fun _ => RankOneMainConjecture.RankOneTateIntegral.has_unit 𝔬 O md) ⟨⟨O⟩, .id O, fun _ => rfl⟩ (b := xiLoc l S) (Ξ := 1) (by simp only [mul_one]; exact xi S md)
  have i (a : 𝔸 O S.LevelClassGroup) : a = measureRingMap (.id O) a := by rw [measureRingMap, show 𝕆.map (.id O) = .id _ from RingHom.ext fun _ => 𝕆.ext fun _ => 𝕆.coeff_map .., mapCoeff_id]
  exact ⟨v, un, (i _).trans (e.trans (mul_one _))⟩

end ArtinAllFields.EF.MC.ExplicitLocalUnit
