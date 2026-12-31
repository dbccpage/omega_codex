import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
namespace ArtinAllFields.EF.Sh.Meta
open Ch _root_.ArtinAllFields.Cx
variable {p q n M : ℕ} {K : Type} [Field K] [NumberField K]

structure IsCocycle (X : Side p K) (S : Set (Pl K)) (B : Blk (n + 1) M K) (ζ : K) (k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q) : Prop where
  mul : ∀ γ γ' a, k (γ * γ') a = k γ (X.emb γ' * a) + k γ' a
  smooth : ∀ γ, IsLocallyConstant (k γ)
  off : ∀ u ∈ cong 1 K (n + 1), ∀ γ a, k γ (a * part Sᶜ u) = k γ a
  tri : ∀ b g t, B.IsTri X b g t → g ∈ cong (p * q ^ 2) K M → (∀ i : Fin n, ∃ s, part S (t i.castSucc) = s ^ q) → ∀ γ a, k γ (a * part S b) = k γ a
  unit : ∀ (u : GeneralLinearOver K 1) (ψ : (Af K)ˣ →* Multiplicative (ZMod p)), IsSUnit S (princ u.det) → IsClassFn S ψ →
    (∀ v ∉ S, v.valuation K ((u.det : K) ^ ((Ideal.absNorm v.asIdeal - 1) / p) - ζ ^ (ψ (unif v)).toAdd.val) < 1) →
    ∀ a : GA K n × GA K 1, (k (levi (1, u)) (levi a)).cast = (ψ (X.cls a.1)).toAdd

end ArtinAllFields.EF.Sh.Meta
