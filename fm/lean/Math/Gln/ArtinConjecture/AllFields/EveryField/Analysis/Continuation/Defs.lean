import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.HolomorphicDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {G Λ C A : Type} [CommRing Λ] [Algebra (Z2 p) Λ]

instance [HasQuad K] : Algebra (Z2 p) (NormalClosureIntegers K) := RingHom.toAlgebra <| Subring.inclusion fun x h =>
  ⟨K.le_normalClosure (unramifiedQuadratic_le_iff_hasQuad.2 ‹_› h.1), (norm_algebraMap' ℂ_[p] x).trans_le h.2⟩

def cycPow (k : ℤ) (z : K) : Z2 p := Vec.toUnramifiedQuadraticIntegers (EF.Op.cyc (z ^ k))

variable (Λ) in
open Classical in
def ref (w : Fin N → ℤ) (x : GL (Fin N) K) : Λ := if x ∈ iwahoriSubgroup₈ K N then algebraMap (Z2 p) Λ <|
  ∏ i : Fin N, cycPow (w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0) (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det else 0

def Par.twistedWeights (P : Par N) (i : Fin N) : ℤ := cond P.o (-(P.𝒱.hw i.rev : ℤ)) (P.𝒱.hw i) - P.k - i

variable [IsLocalRing Λ] [NormedField C] [Algebra ℂ_[p] C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A]

variable (p) in
structure IsPt (ι : Λ →+* A) : Prop where
  point : IsPoint ι
  z2 : ∀ z : Z2 p, ι (algebraMap _ Λ z) = algebraMap ℂ_[p] A (z : PadicAlgCl p)

variable (K) in
structure IsPointWithWeightVariable [Algebra (NormalClosureIntegers K)[X] Λ] (ι : Λ →+* A) : Prop extends IsPt p ι where
  ok : ∀ a : NormalClosureIntegers K, ι (algebraMap _ Λ (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p)

variable [Fact (7 ≤ p)] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} [IsNoetherianRing Λ] [PComplete p Λ]
  (F : Model 𝔈 K) (S : Vec.Site K E) (s : Bool) (b : ℤ) (ι : Λ →+* A) (l : E.𝔸 Λ) (c : Vec.Pt K → A)

def tn (φ : GL (Fin N) K → A) (x : Vec.Pt K) : Pole p (F.Idx N) → A := dilate (x.n / 2 : ℕ) (tt F s fun g => (x.χ g.det : ℂ_[p])⁻¹ • φ g)

variable (C) in
structure IsScal (φ : GL (Fin N) K → Λ) : Prop where
  unit : IsUnit l
  isOver : ∃ r, ∀ α, (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α).Over r r
  value : ∀ᶠ y in farOn C 𝔈 S s b, IsUnit (c y.1) ∧ ∀ α, tn F s (ι ∘ φ) y.1 α = c y.1 * E.val ι (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α) y.2

variable (𝔈) in
structure Cont [Algebra (PadicAlgCl p) C] (ω : Iwasawa Λ G) (θ : E.𝔸 Λ) (f : Chars G C → A) : Prop where
  hol : ∀ m, (∀ σ ∈ cmType K s, b ≤ m σ) → HolOn (hyp C S.π (cmType K s) m) f
  bdd : ∀ m, (∀ σ ∈ cmType K s, b ≤ m σ) → ∀ r < 1, ∃ M : ℝ, ∀ χ ∈ hyp C S.π (cmType K s) m ∩ Chars.ball C E.D r, ‖f χ‖ ≤ M
  isOver : (l * θ).IsOver
  value : ∀ᶠ y in farOn C 𝔈 S s b, f y.2 = ev ι ω y.2 ^ (y.1.n / 2) * c y.1 * E.val ι (l * θ) y.2

end ArtinAllFields.EF.An
