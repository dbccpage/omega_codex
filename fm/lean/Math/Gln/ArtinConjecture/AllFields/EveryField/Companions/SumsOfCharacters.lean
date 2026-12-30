import Gln.ArtinConjecture.AllFields.EveryField.Companions.CharacterSumInduction
import Gln.ArtinConjecture.AllFields.EveryField.Companions.RankOneExactFormula
import Gln.ArtinConjecture.AllFields.EveryField.Companions.OrderSemicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.Companions.IteratedProduct
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.GenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.GlobalUnit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.ReciprocityComparison
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Companions₂.CharacterSumInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Op (Witt)
open scoped An
open Pat (OO)
open ArtinAllFieldsProofs.MildCentre (IsSumS)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] [IsCNL R] [PComplete p R] {u : D.B.PrimesAboveP D.K.K}
  [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W] [Big D W] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} [Algebra (OO W) R] [IsDomain R] [CharZero R] [Algebra (Z2 p) R]

theorem rules (𝔬 : FieldChoices 𝔨 𝔫) (𝒯 : Torus u.K) {f : Witt p →+* R} [IsLocalHom f] (hf : f = (MC.const W R).comp (algebraMap _ _))
    (z2 : ∀ z : Z2 p, algebraMap _ R z = f (algebraMap _ _ z)) : letI := f.toAlgebra; Rules S W u 𝔬 f (IsSumS (W := W) S 𝔬 𝒯) := by
  let _ := f.toAlgebra
  have : EF.Op.Agree p R := ⟨fun x y e => (z2 x).trans (congrArg f (EF.Op.WittRing.agree.out x y e))⟩
  constructor
  · intro χ Θ k sm one wt
    obtain ⟨η, e⟩ := 𝒯.exists_desc (has_mu u) ((Units.coeHom R).comp (χ.comp (D.B.loc D.K.K u.emb).toMonoidHom))
      (((sm.1.2 () ()).comp (D.B.loc D.K.K u.emb).continuous).congr fun _ => MatRep.ofChar_apply ..) (fun g => by simpa using sm.one (D.B.loc D.K.K u.emb g) () ()) wt
    obtain ⟨δ, hδ⟩ : ∃ δ : 𝒯.G →* (𝕆 R)ˣ, ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (D.B.loc D.K.K u.emb g)) :=
      ⟨(Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η, fun g => congrArg (algebraMap R (𝕆 R)) (e g)⟩
    obtain ⟨c, β, ex, H⟩ := exact_one 𝔬 (fun z => (z2 z).trans (RingHom.congr_fun hf _)) sm one hδ wt
    exact .one ⟨sm, le_sup_left, Th.X_fixed 𝔬, D.fixed_K⟩ hδ wt ex H
  · intro a b w w' ω ω' d d' κ Θ Θ₁ Θ₂ c un h h' hd hd' anti hκ eq
    refine ((IsSumS.add (κ := fun T => glob (Gal.wildLev D.K) T κ) anti (fun T _ r => ?_) h h').smul _ (un.map (algebraMap R (𝕆 R)))).congr fun T dp => ?_
    · exact ArtinAllFieldsProofs.MildCentre.hκ_of_exists r (LocalAtP.TrivialZeros₂.FaceUnit₂.push_glob_unit 𝔬 f z2 r hd.small hd'.small hd.wt hd'.wt hκ)
    · rw [algebraMap_smul]; exact eq T dp.le

omit [Algebra (Z2 p) R] in
theorem mild {𝔬 : FieldChoices 𝔨 𝔫} {dual a} {A : D.Cls} {𝔅 : LocalAtP.Bases (OO W) A} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)} (h : z.IsGen) (hu : D.B.place u.emb ∈ D.V)
    (𝒯 : Torus u.K) {C : CompleteFieldOverPadicComplex p} {ι : 𝕆 z.R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom (z.j u)) ι) {φ : z.R →+* R} [IsLocalHom φ] {f : Witt p →+* R} [IsLocalHom f] {ι' : 𝕆 R →+* C}
    (alg : ∀ c, φ (algebraMap (OO W) _ c) = algebraMap _ _ c) (hf : f = (MC.const W R).comp (algebraMap _ _)) (pt' : IsPoint ι') (e : ι'.comp (𝕆.map φ) = ι)
    (sum : IsSum S W 𝔬 dual f _ (z.sol.toPar.map φ) fun T => measureRingMap φ (z.sys 𝔬 dual T)) :
    Mild 𝔨.s (𝔬.X ⊔ S) (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (z.edge 𝔬 dual 𝒯) ι := by
  have cst (c) : φ (MC.const W _ c) = MC.const W R c := alg _
  have wi (y) : restrictToBase ι' (MC.const W R (Big.j u y)) = algebraMap ℂ_[p] C y := by
    rw [← pt.wi, ← e, ← cst]; exact congrArg ι' (An.ContinuationRules.map_alg φ _).symm
  have witt (y) : restrictToBase ι' (f y) = algebraMap ℂ_[p] C y := by
    rw [← wi ⟨y, CharacterCase.GlobalRankOne.witt_le u.K y.2⟩, hf]
    exact congrArg (fun c => restrictToBase ι' (MC.const W R c)) (Ints.inj (p := p) (by rw [Big.e_j]; exact Fits.e_witt y))
  let _ := f.toAlgebra
  let _ := (f.comp (algebraMap (Z2 p) _)).toAlgebra
  have : EF.Op.Agree p R := ⟨fun x y e => congrArg f (EF.Op.WittRing.agree.out x y e)⟩
  exact ArtinAllFieldsProofs.MildCentre.main_core 𝔬 dual z u 𝒯 ι pt φ ι' pt' e (fun x => by rw [z.z2, cst]; exact RingHom.congr_fun hf _) ((rules 𝔬 𝒯 hf fun _ => rfl).gen h hu sum)
    ⟨⟨pt', fun x => witt (algebraMap _ _ x)⟩, wi⟩ witt (h.continues 𝔬 dual hu 𝒯) (fun _ => h.has_ext z 𝔬 dual hu) (has_mu u)

end ArtinAllFields.EF.Companions₂.CharacterSumInduction

open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W] {𝔅 : LocalAtP.Bases (OO W) A} {𝔜 : RankInduction₂.Chain (OO W) A}

theorem mild_centre (inp : Inputs) (un : 𝔅.Under 𝔜) (𝔬 : FieldChoices 𝔨 𝔫) (dual a) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V → ∀ (𝒯 : Torus u.K) (C : CompleteFieldOverPadicComplex p) (ι : 𝕆 z.R →+* C), IsCoefficientCompatiblePoint (baseCoefficientHom (z.j u)) ι →
      z.SpecialisesPrimeAbove (centreOf 𝔅 a S) ι → Mild 𝔨.s (𝔬.X ⊔ S) (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (z.edge 𝔬 dual 𝒯) ι := by
  filter_upwards [exists_sum inp un 𝔬 dual a] with S H 𝔣 z h u hu 𝒯 C ι pt on
  obtain ⟨R, _, _, _, _, _, _, φ, _, f, _, ι', alg, hf, pt', e, sum⟩ := H 𝔣 z h C ι pt.point on
  exact CharacterSumInduction.mild h hu 𝒯 pt alg hf pt' e sum

end ArtinAllFields.EF.Companions₂
