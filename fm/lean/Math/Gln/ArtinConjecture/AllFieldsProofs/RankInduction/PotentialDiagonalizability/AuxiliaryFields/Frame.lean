import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev SgK (𝒦 E : PadicCoeffField p) : Type := 𝒦 →ₐ[ℚ_[p]] E

instance (𝒦 E : PadicCoeffField p) [FiniteDimensional ℚ_[p] 𝒦] : Fintype (SgK 𝒦 E) := Fintype.ofFinite _

def Splits (𝒦 E : PadicCoeffField p) : Prop := ∀ s : 𝒦 →ₐ[ℚ_[p]] Qp p, ∀ b : 𝒦, s b ∈ E

def Lies {𝒦 E : PadicCoeffField p} (σ : Sg E) (τ : SgK 𝒦 E) : Prop := ∀ b : 𝒦, σ (τ b) = (b : Qp p)

def liftLam {𝒦 E : PadicCoeffField p} (lam : SgK 𝒦 E → Fin n → ℕ) : Sg E → Fin n → ℕ := fun σ l =>
  if h : ∃ τ : SgK 𝒦 E, Lies σ τ then lam h.choose l else 0

structure GalOnK {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] A} (𝒦 : PadicCoeffField p) (ϖ : OE E) (δ : Dat lam o) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A) : Prop where
  op : IsOpen (H : Set (Γ p))
  le : H ≤ 𝒦.fixingSubgroup
  hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
  one : ∀ g ∈ H, ∀ i j, o ϖ ∣ ((ρ g).val - 1) i j
  cont : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, (p : A) ^ k ∣ ((ρ g).val - 1) i j
  inv : ∀ g ∈ H, (ρ g).val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P
  fixγ : ∀ g ∈ H, δ.γ.val.map (gD A g) = δ.γ.val

def IsAttachedWithin {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] OE E'} (𝒦 M : PadicCoeffField p) (ϖ : OE E)
    (δ : Dat lam o) (ρ : LRep p n) : Prop :=
  ∀ κ m, ∃ (δ' : Dat lam o) (H : Subgroup (Γ p)) (ρ' : Γ p → GL (Fin n) (OE E')), δ'.A0 = δ.A0 ∧
    (∀ i j, IsSmallInDeRham p _ κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalOnK 𝒦 ϖ δ' H ρ' ∧ IsFiniteSubextensionGroup M H ∧ ConnectsWithin M ρ (toL ρ')

structure Rational {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] A} (𝒦 M : PadicCoeffField p) (ϖ : OE E) (δ : Dat lam o) (H : Subgroup (Γ p)) : Prop where
  geM : M.fixingSubgroup ≤ H
  le : H ≤ 𝒦.fixingSubgroup
  fixA0 : ∀ g ∈ 𝒦.fixingSubgroup, δ.A0.val.map (mσ A g).B = δ.A0.val
  fixγ : ∀ g ∈ H, δ.γ.val.map (gD A g) = δ.γ.val
  res : ∀ g ∈ H, ∃ r : GL (Fin n) A, (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧
    r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P

structure DistinguishedElementData (𝒦 E : PadicCoeffField p) [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] where
  ξ : SgK 𝒦 E → IntegersTensorAinf E
  j : SgK 𝒦 E → SpecialFibreComponents E
  u : Fl p
  nice : ∀ τ, Nice (ξ τ)
  ker : ∀ (σ : Sg E) (τ : SgK 𝒦 E) f, Lies σ τ → IsTh σ f → f (ξ τ) = 0 ∧
    ∀ r ∈ BreuilKisinCoeffSubmodule 𝒦 E u, f r = 0 → ∃ s ∈ BreuilKisinCoeffSubmodule 𝒦 E u, r = ξ τ * s
  prod : Associated (∏ τ, ξ τ) ((1 : OE E) ⊗ₜ xi p)
  u0 : u ≠ 0
  u1 : nF u < 1
  act : ∀ τ, Associated (red (j τ) (ξ τ)) u
  inact : ∀ τ ψ, ψ ≠ j τ → IsUnit (red ψ (ξ τ))
  fix : ∀ g ∈ 𝒦.fixingSubgroup, σF g u = u → ∀ τ, coeffTensorMap (OE E) (σA g) (ξ τ) = ξ τ
  S : Subring (Fl p)
  isDiscreteValuationRing₈ : IsDiscreteValuationRing S
  uS : u ∈ S
  unifS : Irreducible (⟨u, uS⟩ : S)
  frobS : ∀ y ∈ S, frobenius (Fl p) p y ∈ S
  piS : ∀ y ∈ S, pi0 p y ∈ S
  fixes_series_ring : ∀ g ∈ 𝒦.fixingSubgroup, σF g u = u → ∀ r ∈ BreuilKisinCoeffSubmodule 𝒦 E u, coeffTensorMap (OE E) (σA g) r = r
  fixS : ∀ g ∈ 𝒦.fixingSubgroup, σF g u = u → ∀ y ∈ S, σF g y = y
  cst : ∀ (ψ : SpecialFibreComponents E) (y : Fl p), y ∈ S → pi0 p y = y → (frobenius (Fl p) p)^[Function.minimalPeriod frobeniusInvComponent ψ] y = y
  ξS : ∀ τ, ξ τ ∈ BreuilKisinCoeffSubmodule 𝒦 E u
  redS : ∀ (ψ : SpecialFibreComponents E) (r : IntegersTensorAinf E), r ∈ BreuilKisinCoeffSubmodule 𝒦 E u → PadicHodge.red ψ r ∈ S
  liftS : ∀ b : SpecialFibreComponents E → Fl p, (∀ ψ, b ψ ∈ S) → ∃ r ∈ BreuilKisinCoeffSubmodule 𝒦 E u, ∀ ψ, PadicHodge.red ψ r = b ψ
  unitS : ∀ r ∈ BreuilKisinCoeffSubmodule 𝒦 E u, (∀ ψ, IsUnit (PadicHodge.red ψ r)) → ∃ r' ∈ BreuilKisinCoeffSubmodule 𝒦 E u, r * r' = 1

variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}
def lamOfK (n : ℕ) (st : Fin N → SgK 𝒦 E × ℕ) (τ : SgK 𝒦 E) (l : Fin n) : ℕ :=
  (Finset.univ.filter fun i => (st i).1 = τ ∧ l.val < (st i).2).card
def DistinguishedElementData.φS (X : DistinguishedElementData 𝒦 E) : X.S →+* X.S :=
  ((frobenius (Fl p) p).comp X.S.subtype).codRestrict X.S fun y => X.frobS y y.2
def DistinguishedElementData.sf (X : DistinguishedElementData 𝒦 E) (n : ℕ) (st : Fin N → SgK 𝒦 E × ℕ) : SpecialFibreDatum X.S n N :=
  ⟨SpecialFibreComponents E, frobeniusInvComponent, X.φS, fun a b hab => Subtype.ext ((frobeniusEquiv (Fl p) p).injective (congrArg Subtype.val hab)),
    fun ψ i => ⟨PadicHodge.red ψ (X.ξ (st i).1), X.redS ψ _ (X.ξS _)⟩, fun i => (st i).2⟩
def DistinguishedElementData.mat (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) :
    Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := tup (fun i => (h i).val) fun i => Dm n (X.ξ (st i).1) (st i).2
def DistinguishedElementData.red (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) :
    (X.sf n st).Tp X.S := fun ψ i => Classical.epsilon fun g : GL (Fin n) X.S =>
      g.val.map X.S.subtype = (h i).val.map (PadicHodge.red ψ)
def DistinguishedElementData.ExactPositionPoint (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) : Prop :=
  (∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) ∧ (X.sf n st).Sol (X.red st h) ∧
    Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) ((X.mat st h).map (algebraMap _ _))
def IsAttachedToBreuilKisinPoint (M : PadicCoeffField p) (ϖ : OE E) (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (ρ : LRep p n) : Prop :=
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hE : E ≤ E') (δ : Dat (liftLam (lamOfK n st)) (inc hE))
    (H : Subgroup (Γ p)), IsDatOf ((X.mat st h).map (toR (inc hE))) δ ∧ Rational 𝒦 M ϖ δ H ∧ IsAttachedWithin 𝒦 M ϖ δ ρ


def ResLiftQ (𝒦 : PadicCoeffField p) (V : LRep p n) : Prop :=
  Continuous (fun s : 𝒦.fixingSubgroup => ((V s : Matrix (Fin n) (Fin n) (Qp p)))) ∧
    ∀ g ∈ 𝒦.fixingSubgroup, ∀ i j, ‖((V g : Matrix (Fin n) (Fin n) (Qp p)) - 1) i j‖ < 1

structure Base (p : ℕ) [Fact p.Prime] where
  𝒦 : PadicCoeffField p
  M : PadicCoeffField p
  π : Qp p
  x : Fl p
  plain : ArtinAllFields.EF.EveryFieldAutomorphy.Plain 𝒦
  unif : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL 𝒦 π
  h5 : ArtinAllFieldsProofs.AuxiliaryFieldChoice.CompatibleRootsHypotheses 𝒦 π x
  hM : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsPlainTowerUnion 𝒦 π x M
  hD : ArtinAllFieldsProofs.AuxiliaryFieldChoice.Dense5 x M
  rootOfUnity_mem₂ : ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ ζ : Qp p, ζ ^ m = 1 → ζ ∈ M

instance (B : Base p) : FiniteDimensional ℚ_[p] B.𝒦 := B.plain.fd

structure IsSplittingCoefficientField (B : Base p) (E : PadicCoeffField p) (ϖ : OE E) : Prop where
  fd : FiniteDimensional ℚ_[p] E
  split : Splits B.𝒦 E
  unif : IsUnif E (ϖ : Qp p)
  res : ∀ a : OE E, ∃ b ∈ B.𝒦, ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1

end ArtinAllFieldsProofs.PotentialDiagonalisability
