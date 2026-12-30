import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Module Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.FourPuncturedLine.A
open ProPGrothendieck.AbsoluteGenusZero.N (ConstantPreservingAutomorphisms CarriesFunctionTo)
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (ψ : X.Q →* ℂ_[p])
abbrev CuspKillingMapsOnCovering := AbsoluteGenusZero.H1 p {y : ψ.ker | ∃ i s q, y.1 = q * X.A.N.S.c i s * q⁻¹}
variable {X ψ}
def CarriesClassTo (k : X.Q → X.Q → Prop) (l l' : CuspKillingMapsOnCovering X ψ) : Prop := ∀ y z : ψ.ker, k y z → l'.1 z = l.1 y
def ActsInCoordinatesAs {w : ℕ} (η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ) (k : X.Q → X.Q → Prop) (T : End ℚ_[p] (Fin w → ℚ_[p])) : Prop := ∀ v, CarriesClassTo k (η v) (η (T v))
end
def LiftsCommutingWithInvolution : Prop := ForallMovingPointData fun p _ _ _ _ χ X => ∀ β m ψ (U : Set X.E), X.IsCharacterOfSlopeAndLevel ψ β (m + 1) → ¬ p ^ (m + 1) ∣ β → (∃ o, ∀ q, X.io (X.io q) = o * q * o⁻¹) → U = {g | (p : ℤ_[p]) ^ (m + 1) ∣ χ (X.M.π g) ^ 2 - 1} →
  ∃ Δ : X.E → ℂ_[p], ∀ w (η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ) o δ ι, ActsInCoordinatesAs η (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) δ → ActsInCoordinatesAs η (fun y z => z = o * X.io y * o⁻¹) ι →
    ∃ (E : Subfield ℂ_[p]) (a : E →ₙ+* _) (θ : _) (φ : X.KernelEigenHomomorphismSpan ψ ≃ₗ[ℂ_[p]] pl a) (r : X.E → End ℚ_[p] (Fin w → ℚ_[p])), HasRankTwoOverNumberField a ∧ ActsThroughTraceOnNewPart a m θ δ ι ∧ (∀ (f : E →+* ℂ) e, (f e).im = 0) ∧
      (∀ e, ∃ n : ℕ, n ≠ 0 ∧ n • a e ∈ Subring.closure {δ, ι}) ∧ r 1 = a 1 ∧ (∀ v, ContinuousOn (r · v) U) ∧ ∀ g ∈ U, (∀ g' ∈ U, r (g * g') = r g * r g') ∧ (∀ c, Commute (r g) (a c)) ∧ (∀ A, ActsOnPlaneAs a (r g) A → A.det = Δ g) ∧
        (∀ d, X.A.N.π d = g → (∀ q, Commute d (X.A.N.j q)) → r g = a 1) ∧ (χ (X.M.π g) = 1 → ∀ A, X.LiftActsBy ψ g A → ∃ c : ℂ_[p]ˣ, ActsOnPlaneAs a (r g) (c • φ.conj A)) ∧
        ∀ d T, X.A.N.π d = g → ActsInCoordinatesAs η (fun y z => X.A.N.j z = d * X.A.N.j y * d⁻¹) T → Commute T ι → r g = ((χ (X.M.π g) : ℤ_[p]) : ℚ_[p]) • T * a 1
def FibreKummerCovering : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω F : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E) V e (u : F)
  (x : PadicAlgCl p) h β m ψ, p ≠ 2 → x ≠ 0 → x ≠ 1 → Cv (PadicAlgCl p)⟮u⟯ ∅ → IsFibreQuotientMap X j V e u (algebraMap _ F x) h → X.IsCharacterOfSlopeAndLevel ψ β (m + 1) → (∃ o, ∀ q, X.io (X.io q) = o * q * o⁻¹) ∧
    ∃ (ζ : PadicAlgCl p) (y : F) (c n : ℕ) (d : _) (i : ConstantPreservingAutomorphisms (PadicAlgCl p) F) (o : X.Q) (ω : AbsoluteGenusZero.N.PadicH1OfSubfield p (PadicAlgCl p)⟮u, y⟯ ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ), IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ Cv (PadicAlgCl p)⟮u, y⟯ ∅ ∧
      h d = X.A.N.S.c 3 (ofAdd 1) ∧ d.1 y = ζ • y ∧ i.1.2 = 1 ∧ i.1.1 u = x • u⁻¹ ∧ CarriesFunctionTo i.1.1 (fun s => o * X.io (h s) * o⁻¹) h ∧ x ^ c • y ^ p ^ (m + 1) * (u - 1) = u ^ β * (u - algebraMap _ F x) ∧ x ^ n • i.1.1 y * y = 1 ∧
      (∀ s, s.1 y = y ↔ ψ (h s) = 1) ∧ ∀ (a : ConstantPreservingAutomorphisms (PadicAlgCl p) F) (k : X.Q → X.Q), (∀ z, a.1.1 z ∈ (PadicAlgCl p)⟮u, y⟯ ↔ z ∈ (PadicAlgCl p)⟮u, y⟯) → (∀ z, a.1.1 z ∈ (PadicAlgCl p)⟮u⟯ ↔ z ∈ (PadicAlgCl p)⟮u⟯) →
        CarriesFunctionTo a.1.1 (k ∘ h) h → ∀ l l', CarriesFunctionTo a.1.1 l.1 l'.1 ↔ CarriesClassTo (fun y z => z = k y) (ω l) (ω l')
def KummerCoveringGroupStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : K ≃ₐ[ℚ] K) (m : ℕ), p ≠ 2 → ((p : ℤ_[p]) ^ m ∣ cy p ℚ K g ^ 2 - 1 ↔ ∀ z, z ^ p ^ m = 1 → g (z + z⁻¹) = z + z⁻¹)
def OfK : Prop := P0 → LiftsCommutingWithInvolution
end ProPGrothendieck.FourPuncturedLine.K
