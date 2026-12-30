import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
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

def FieldChoices.blockCentres (z : B.PrimesAboveP F.K → (L.Loc.Z2 p)ˣ × (L.Loc.Z2 p)ˣ) : (ArtinAllFields.Cx.Af 𝔫.K)ˣ × (ArtinAllFields.Cx.Af 𝔫.K)ˣ := letI := 𝔬.alg; (𝔬.𝔰.cen (Prod.fst ∘ z), 𝔬.𝔰.cen (Prod.snd ∘ z))

variable (𝔫) in
def cenWt (a : ℕ) : (ArtinAllFields.Cx.Af 𝔫.K)ˣ →* ℤ_[p]ˣ := (𝔫.X.wt (ArtinAllFields.Cx.wild p 𝔫.K) 1).comp (Pi.constMonoidHom (Fin (a + 1)) _)

def FieldChoices.kapDist (a b : ℕ) {A : Type} [CommRing A] [Algebra (Witt p) A] (τ : 𝔬.Cyc A) : Set (B.PrimesAboveP F.K → (L.Loc.Z2 p)ˣ × (L.Loc.Z2 p)ˣ) → LaurentRing₃ A :=
  letI := 𝔬.alg; haveI := Fact.mk B.seven_le; EF.Op.kappaAll 𝔬.M (a + 1) (b + 1) τ.1.𝔟 τ.1.s

def FieldChoices.kapOn (a b : ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (τ : 𝔬.Cyc A) (s : Set ((wildLev F).H × (wildLev F).H)) : LaurentRing₃ A :=
  ArtinAllFields.Cx.integ (𝔬.kapDist a b τ) fun z =>
    if (𝔫.toH _ (𝔬.blockCentres z).1, 𝔫.toH _ (𝔬.blockCentres z).2)⁻¹ ∈ s then algebraMap ℤ_[p] _ (cenWt 𝔫 a (𝔬.blockCentres z).1 * cenWt 𝔫 b (𝔬.blockCentres z).2).1 else 0

def FieldChoices.kap (a b : ℕ) : 𝔸 (Witt p) ((wildLev F).H × (wildLev F).H) :=
  Classical.epsilon fun κ => ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∀ (τ : 𝔬.Cyc A) U g k,
    algebraMap _ A (co κ U g k) = LaurentRing₃.coeff k (𝔬.kapOn a b τ {x | QuotientGroup.mk (s := U.toSubgroup) x = QuotientGroup.mk g})

def FieldChoices.unit (f : Witt p →+* R) [IsLocalHom f] (a b : ℕ) (ω ω' : (wildLev F).H →* Rˣ) : 𝔸 R (wildLev F).H :=
  Iwasawa.push _ (ContinuousMonoidHom.fst _ _ ^ (a + 1) * ContinuousMonoidHom.snd _ _ ^ (b + 1)) (tw (ω.coprod ω') (measureRingMap f (𝔬.kap a b)))

def determinantAboveP (P : Par F n R) : (wildLev F).H →* Rˣ :=
  Classical.epsilon fun ω => ∀ (v : WildPrime F) (g : Gal.Dec v.1), (ω ((wildLev F).loc v.1.place g.1)).1 = ∏ i, P.δ v g i

variable (𝔣) in
def FieldChoices.Splits [Algebra (OO W) R] (κ : 𝔸 W (wildLev F).H) (𝔯 : Ideal R) (χ : Fin (n + 1) → F.G → R) (θ : 𝔣.Ops 𝔫 → R) : Prop :=
  ∀ (A : Type) [CommRing A] [IsCNL A] [IsArtinianRing A] [PComplete p A] (f : W →+* A) [IsLocalHom f] (z : R →+* OO A) (χ' : ℕ → Fin (n + 1) → F.G →* Aˣ) S',
    f.Finite → IsLocalHom z → 𝔯 ≤ RingHom.ker z → (∀ c, z (algebraMap _ _ (ultraLimitHom W c)) = ultraLimitHom A (f ∘ c)) → Stages S S' →
    (∀ᶠ m in NatHyperfilter, ∀ i, (S' m).Has (χ' m i) ∧ (∀ g, (χ' m i g).1 - 1 ∈ maximalIdeal A) ∧ ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → χ' m i g = 1) →
    (∀ i s h (h' : ∀ m, ofAbsGaloisRat p (s m) ∈ F.G), z (χ i ⟨ofSeq p s, h⟩) = ultraLimitHom A fun k => χ' k.2 i ⟨_, h' k.2⟩) →
    ∀ c, 𝔬.patchedTheta.IsSeq S c → z (θ (𝔬.patchedTheta.seq 𝔣 c)) = ultraLimitHom A fun k => (c k.2).of fun T =>
      glob (wildLev F) T (measureRingMap f κ) * ∏ i, tw (T.desc (χ' k.2 i)) (measureRingMap f (𝔬.one W T))

end ArtinAllFields.EF.MC
