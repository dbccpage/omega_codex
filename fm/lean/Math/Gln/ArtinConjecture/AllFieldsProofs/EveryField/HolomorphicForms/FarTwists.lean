import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.FarTwistSpan
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem far_kill {ν σ : Type} [Fintype ν] [DecidableEq ν] {Fr : Blk.Frame K} {V : MatRep K.fixingSubgroup ν C} {w : ν → ℤ}
    {e : Chars 𝒯.G C → cmType K t × ν → K.fixingSubgroup → ν → C} (he : IsExps t m V Fr w e) (o : IsOrd V w) (hi : High t m w)
    (h : Chars 𝒯.G C → σ → Form K.fixingSubgroup ν C)
    (ke : ∀ χ ∈ 𝒯.hyp t C m, ∀ i a, (h χ i).val (e χ a) = 0) (kc : ∀ χ ∈ 𝒯.hyp t C m, ∀ i v, (h χ i).val (cob V χ v) = 0) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ i z, InPos t V y.2 z → (h y.2 i).val z = 0 := by
  filter_upwards [FarHelp.eventually_isFar 𝔈 𝒯 t C m] with y hy i z hz
  obtain ⟨a, v, hv⟩ := FarHelp.exists_comb he o hi hy.1 hy.2 hz
  rw [FarHelp.val_comb (h y.2 i) a (e y.2) (cob V y.2 v) z (fun g j => by simpa [cob, tw] using hv g j)]
  simp [ke y.2 hy.1 i, kc y.2 hy.1 i v]

end ArtinAllFieldsProofs.CochainLinearForms
