import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg Representation
open scoped Quaternion Classical DirectSum
noncomputable section
namespace ArchimedeanLanglandsParameter
open AutomorphicRepresentation
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n n' : ℕ}
abbrev Param (τ : F →+* ℂ) (n : ℕ) := Representation ℂ (W τ) (Fin n → ℂ)
def NormRep : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n) (τ : F →+* ℂ) (a : Param τ n),
  π.Cuspidal → π.RecAt τ a →
  (∀ b l u, IsOrderedWeightBasis (n := n) a b l u → (∀ x, π.HasCentralExponent₃ x → ∀ i, |(u i).re - x| < 1 / 2) ∧
    ∀ φ ∈ π.V, HasInfinitesimalCharacter τ φ (Finset.univ.val.map fun i => u i + l i / 2)) ∧
  (∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (x : W τ) (y : ℝˣ),
    y.val = x.1.val.re ^ 2 + x.1.val.imI ^ 2 - x.1.val.imJ ^ 2 - x.1.val.imK ^ 2 →
    ∀ φ ∈ π.V, rt (infinitePlaceEmbedding _ e (blockScalarDiagonal n y)) φ = LinearMap.det (a x) • φ) ∧
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) →
    ∀ (x : W τ) (y : ℂˣ), x.1.val = y.val → ∀ φ ∈ π.V, rt (infinitePlaceEmbedding _ e (blockScalarDiagonal n y)) φ = LinearMap.det (a x) • φ) ∧
  (π.Unitary → π.Tempered → HasExponentRealPart a 0)
variable (F) in
structure UnitaryCuspidalSum where
  r : ℕ
  m : Fin r → ℕ
  σ : ∀ i, Rep F (m i)
  cusp : ∀ i, (σ i).Cuspidal ∧ (σ i).Unitary
namespace UnitaryCuspidalSum
variable (S : UnitaryCuspidalSum F)
def HasSumSatakeParameters (v : Pl F) (c : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ, (∀ i, (S.σ i).HasSatakeParameters v (b i)) ∧ c = ∑ i, b i
def Rec (τ : F →+* ℂ) {V : Type} [AddCommMonoid V] [Module ℂ V] (R : Representation ℂ (W τ) V) : Prop :=
  ∃ a : ∀ i, Param τ (S.m i), (∀ i, (S.σ i).RecAt τ (a i)) ∧ Nonempty (R.Equiv (directSum a))
def IsWeakTensorTransfer (π : Rep F n) (π' : Rep F n') : Prop :=
  ∀ᶠ v in cofinite, ∃ c c', π.HasSatakeParameters v c ∧ π'.HasSatakeParameters v c' ∧ S.HasSumSatakeParameters v (c.bind fun z => c'.map (z * ·))
def IsWeakSymPowerOfRep (k : ℕ) (π : Rep F 2) : Prop := ∀ᶠ v in cofinite, ∃ α β, π.HasSatakeParameters v {α, β} ∧
  S.HasSumSatakeParameters v ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)
def IsWeakInductionOfRep (π : Rep K n) : Prop := ∃ b : Pl K → Multiset ℂ, (∀ᶠ w in cofinite, π.HasSatakeParameters w (b w)) ∧ ∀ᶠ v in cofinite,
  S.HasSumSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
def IsWeakBaseChangeOfRep (S : UnitaryCuspidalSum K) (π : Rep F n) : Prop := ∀ᶠ w : Pl K in cofinite, ∃ c, π.HasSatakeParameters (w.under (𝓞 F)) c ∧
  S.HasSumSatakeParameters w (c.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def IsWeakMatchOfGaloisRep (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) : Prop := ∀ᶠ v : Pl F in cofinite,
  ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) g, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
    (∀ x, g • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → S.HasSumSatakeParameters v (ρ g⁻¹).val.charpoly.roots
end UnitaryCuspidalSum
section
variable (F K)
def TensorExactAtInfinity : Prop := ∀ (S : UnitaryCuspidalSum F) n n' (π : Rep F n) (π' : Rep F n') τ a a', π.Cuspidal → π'.Cuspidal → π.Unitary →
  π'.Unitary → S.IsWeakTensorTransfer π π' → π.RecAt τ a → π'.RecAt τ a' → HasExponentRealPart a 0 ∨ HasExponentRealPart a' 0 → S.Rec τ (a.tprod a')
def ExactSym : Prop := ∀ (S : UnitaryCuspidalSum F) k (π : Rep F 2) τ a (R : Param τ (k + 1)), π.Cuspidal → π.Unitary →
  (∀ j < k, ∃ S' : UnitaryCuspidalSum F, S'.IsWeakSymPowerOfRep j π) → S.IsWeakSymPowerOfRep k π → π.RecAt τ a → HasExponentRealPart a 0 → IsSym k a R → S.Rec τ R
def ExactGal : Prop := ∀ (S : UnitaryCuspidalSum F) n (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ), Continuous ρ → S.IsWeakMatchOfGaloisRep ρ →
  ∀ (ι : AlgebraicClosure F →+* ℂ) (d : W (ι.comp (algebraMap F _)) →* Gal(AlgebraicClosure F/F)),
    (∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) → S.Rec _ ((ArtinSatoTate.rep ρ).comp d)
def ExactInd : Prop := ∀ (S : UnitaryCuspidalSum F) n (π : Rep K n), π.Cuspidal → π.Unitary → S.IsWeakInductionOfRep π → ∀ (τ : F →+* ℂ)
  (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ) (h : ∀ w, (t w).comp (algebraMap F K) = τ)
  (a : ∀ w, Param (t w) n), (∀ w, .mk (t w) = w.1 ∧ π.RecAt (t w) (a w)) →
    S.Rec τ (directSum fun w => coind (Subgroup.inclusion (W_le (h w))) (a w))
def ExactRes : Prop := (∀ χ : Rep K 1, χ.Cuspidal → χ.Unitary → ∃ M : UnitaryCuspidalSum F, M.IsWeakInductionOfRep χ) →
  ∀ (S : UnitaryCuspidalSum K) n (π : Rep F n), π.Cuspidal → π.Unitary → S.IsWeakBaseChangeOfRep π → ∀ (τ : K →+* ℂ) a,
    π.RecAt (τ.comp (algebraMap F K)) a → S.Rec τ (a.comp (Subgroup.inclusion (W_le rfl)))
end
def ExactRep : Prop := ∀ (F : Type) [Field F] [NumberField F], TensorExactAtInfinity F ∧ ExactSym F ∧ ExactGal F ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], ExactInd F K ∧ ExactRes F K
end ArchimedeanLanglandsParameter
end
