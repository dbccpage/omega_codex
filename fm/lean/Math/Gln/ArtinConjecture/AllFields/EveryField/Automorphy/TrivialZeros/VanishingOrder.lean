import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.SimpleRoot
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Main
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  [Fact (7 ≤ p)]
open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}
  {X : Rat.Ctx W A} {𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} (H : Real C X 𝔬 k) (f : ∀ S, X.Ops (2 * D.b) S)
include H
local notation "ζ" => Rat.Ctx.zeta X (Companions₂.zetaOfOperator 𝔬 (Kind.dual k)) k f
variable (hf : ∀ᶠ S in high A, X.Picks (f S))
include hf

theorem Real.auto : Auto C X.B 𝔨.𝔈 ζ X.V where
  crit σ := by
    filter_upwards [H.centre f σ, H.crit f hf σ]
    rintro S ⟨Y, cY, ce⟩ ⟨Y', cY', cr⟩
    refine ⟨_, cY.union cY', fun N P g => ?_⟩
    filter_upwards [ce N P ⟨g.le, fun a h => g.out a (.inl h)⟩, cr N P ⟨g.le, fun a h => g.out a (.inr h)⟩] with b ce cr i hi c m
    obtain ⟨Z⟩ := ce i c
    filter_upwards [MeasureRatio.good Z H.toOk (MeasureRatio.wts_strictAnti (.inl rfl))] with a h via τ on
    obtain ⟨I, hI, h⟩ := h τ on (MeasureRatio.simple_root (𝔜 := X.𝔜) via on).1
    exact ⟨I, hI, fun x η θ pt le _ ct eq k => h _ x η θ pt (cr i hi c Z m _ x η θ pt le ct eq k).some⟩
  ord σ := by
    filter_upwards [H.centre₂ f σ, H.ord f σ, (X.𝔜.base 0 (2 * D.b + 2 * D.b + 1)).eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)]
    rintro S ⟨Y, cY, ce⟩ od U
    refine ⟨_, cY, fun N P y g gy e j z' hj ap l => ?_⟩
    filter_upwards [ce N P y g gy e j z' hj l, od N P y e j z' hj l] with b ce od i _ c
    obtain ⟨Z⟩ := ce i c
    have lt : 2 * D.h 0 < |j| := by rw [lt_abs]; split_ifs at hj <;> omega
    filter_upwards [MeasureRatio.good Z H.toOk (MeasureRatio.wts_strictAnti (.inr ⟨rfl, lt⟩))] with a h via τ on
    obtain ⟨I, hI, h⟩ := h τ on ((MeasureRatio.simple_root via on).2 j y z' ap l U)
    exact ⟨I, hI, fun x k pt ab e => (h _ x 1 _ pt (od i c Z _ x k pt ab e).some :)⟩

theorem Real.eventually_mostly_tests_operator : ∀ᶠ S in high A, CriticalPoints₂.Mostly fun v₀ : _ →ₐ[OO W] C => (ζ).HasTestPoints S X.B X.V v₀ := TrivialZeros₂.eventually_mostly_tests_zeta H.toOk (H.auto f hf)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
