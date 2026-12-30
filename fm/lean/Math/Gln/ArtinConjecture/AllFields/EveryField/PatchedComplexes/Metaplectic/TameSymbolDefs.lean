import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.DiagonalMatrices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta
open Ch _root_.ArtinAllFields.Cx
variable {n : ℕ} {K : Type} [Field K] [NumberField K] (q : ℕ) (σ : K) (S : Set (Pl K)) (v : Pl K)

def lg (x : Kˣ) : ZMod q := Classical.epsilon fun t => v.valuation K (x.val ^ ((Ideal.absNorm v.asIdeal - 1) / q) - σ ^ t.val) < 1

def ordAt (a : (Af K)ˣ) : ℤ := -WithZero.log (ArtinSoluble.Z.K.Ad.val v a.val)

def tame (x y : Kˣ) : ZMod q := lg q σ v (x ^ ordAt v (princ y) / y ^ ordAt v (princ x))

def sym (x y : Kˣ) : ZMod q := ∑ᶠ v ∈ Sᶜ, tame q σ v x y

structure Ok : Prop where
  odd : Odd q
  root : IsPrimitiveRoot σ q
  lev : IsLev q S

variable (K) in
def Recip : Prop := ∀ (q : ℕ) (σ : K) (S : Set (Pl K)), Ok q σ S → ∀ x y, (∀ v ∈ S, ∃ z, z ^ q = Lc.evU v (princ x)) → sym q σ S x y = 0

structure IsTame (φ : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q) : Prop where
  mul : ∀ γ γ' a, φ (γ * γ') a = φ γ (rat γ' * a) + φ γ' a - φ γ (rat γ')
  one : ∀ γ, φ γ 1 = 0
  right : ∀ γ a u, part Sᶜ u ∈ cong 1 K (n + 1) → φ γ (a * u) = φ γ a
  last : ∀ x y, φ (dg (Pi.mulSingle (.last n) x)) (rat (dg (Pi.mulSingle (.last n) y))) = 0
  comm : ∀ s t, φ (dg s) (rat (dg t)) - φ (dg t) (rat (dg s)) = sym q σ S (∏ i, s i) (∏ i, t i) - ∑ i, sym q σ S (s i) (t i)
  unit : ∀ u, IsSUnit S (princ u) → ∀ a : GA K n × GA K 1,
    φ (dg (Pi.mulSingle (.last n) u)) (levi a) = ∑ᶠ v ∈ Sᶜ, ordAt v a.1.det • lg q σ v u

end ArtinAllFields.EF.Sh.Meta
