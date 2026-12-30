import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.RepresentationHomomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem rep_apply {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} (z : ParallelLocusPoint 𝔣 𝔫 𝔓)
    (hs : LocalAtP.conditionSolutionIdeal (OO W) 0 D.F (RankInduction₂.blk D 0) S ≤ 𝔓) (dual : Bool) (g : D.K.G) :
    z.rep dual g = Gal.toMat z.sol.t (cond dual (z.sol.x g⁻¹).yᵀ (z.sol.x g).y) := by
  have hker : LocalAtP.plainSolutionIdeal (OO W) (0 : LocalAtP.Exp Empty (2 * D.b)) D.F S ≤ RingHom.ker z.s :=
    (le_sup_left.trans hs).trans z.val.1
  have := z.loc
  have hpl := ((⟨LocalAtP.isAssociativeExponents_zero, Or.inr rfl⟩ : LocalAtP.Std D (0 : LocalAtP.Exp Empty (2 * D.b)) D.F).plainSolutionIdeal_le z.s).1 hker
  obtain ⟨one, mul⟩ := x_map_one_and_map_mul_of_isPl hpl D.K_le_F
  obtain ⟨φ, hφ⟩ := exists_hom z.sol.t (fun g : D.K.G => (z.sol.x g).y) one mul dual
  rw [ParallelLocusPoint.rep, MC.asHom, dif_pos ⟨φ, hφ⟩, Exists.choose_spec (p := fun ψ : D.K.G →* _ => ⇑ψ = _) ⟨φ, hφ⟩]

end ArtinAllFieldsProofs.ArcExistence
