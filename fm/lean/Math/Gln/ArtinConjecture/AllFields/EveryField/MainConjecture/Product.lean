import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Splitting
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneFactorization
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R R' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  [CommRing R'] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
variable {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) W] [IsCNL R] [PComplete p R] [IsCNL R']
variable [IsDomain R] [Algebra (OO W) R]

theorem FieldChoices.isUnit_kap (a b) : IsUnit (𝔬.kap a b) := MainConjecturePropagation.ThetaPropagation.isUnit_kap 𝔬 a b

theorem OnSheet.splits [OverWitt p W] [FFinite p R] [Algebra ℤ_[p] R] {P : GPt F n R} {𝔰} (h : OnSheet S P 𝔰) (inp : Inputs) (a : Simple 𝔣 𝔫 (RingHom.ker ((pointData P).hom (OO W))))
    (v : IsVal 𝔣 𝔫 ((pointData P).hom (OO W)).toRingHom ⊥ (.id R) θ) {𝔯 : Ideal R} [𝔯.IsPrime] (l : 𝔯 ≤ 𝔰) (t : ∀ j, P.t j ∈ 𝔯)
    (chain : ∃ 𝔮 : ℕ → Ideal R, Antitone 𝔮 ∧ 𝔮 0 ≤ 𝔯 ∧ (p : R) ∉ 𝔮 0 ∧ ∀ j, (𝔮 j).IsPrime ∧ ∀ i, P.t i ∈ 𝔮 j ↔ j ≤ i.1) :
    ∃ κ, IsUnit κ ∧ 𝔬.Splits 𝔣 κ 𝔯 (fun i g => P.χ i g) θ := by
  obtain ⟨e, y, φ, g, sm, lo, sc, ch, val⟩ := MainConjecturePropagation.isEis h inp a v l t chain
  obtain ⟨κ, s, u, has, H⟩ := 𝔬.exists_value (θ := θ) e h.large h.deep sm φ
  exact ⟨κ, u, H 𝔯 g _ lo sc ch fun c k => val _ _ (𝔬.central k) (has c k)⟩

theorem FieldChoices.rank_one {𝔣 : Frame W 0 S} {g : 𝕋 (OO W) F 0 →ₐ[OO W] R} [IsLocalHom g] {θ Θ} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g.toRingHom θ)
    (h : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) {χ : F.G →* Rˣ} (has : S.Has χ) (e : ∀ v ∉ S.primes, ((eig 𝔣 g.toRingHom).hecke v).coeff 1 = -χ (frob v))
    {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (t : c.Terms c') :
    c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)) := MainConjecturePropagation.ThetaPropagation.RankOneTheta.rank_one dp 𝔬 v h has e l t

variable {D : Setting p} {A : D.Cls} {𝔪 : Sh.Num D.K}

def OperatorMeasure.IsSheetEigenvalueAt (𝔷 : OperatorMeasure 𝔪) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (S : D.K.Lev) (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) (Θ : Sys D.K R) : Prop :=
  ∃ (𝔣 : Frame W n S) (θ : _), IsVal 𝔣 𝔪 (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S) s.toRingHom θ ∧ 𝔷.IsSys 𝔣 θ Θ

variable (A) in
def SimpleBase (𝔶 : Ideal (𝒰 (OO W) D.K n)) : Prop := IsBase A 𝔶 ∧ ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔪, Simple 𝔣 𝔪 (hecke (Cond.locus {} 𝔶 S))

end ArtinAllFields.EF.MC
