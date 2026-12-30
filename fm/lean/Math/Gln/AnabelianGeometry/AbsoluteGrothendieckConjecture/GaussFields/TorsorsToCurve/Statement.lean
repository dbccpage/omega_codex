import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypothesesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.FullStatement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.TorsorsToCurve

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.OneFormCoordinates AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open scoped Classical in
def curveExistenceConclusion (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
    (∀ j, ∑ c, x c j = 0) ∧
    ∃ (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K), (∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) ∧
    ∃ (φ : GaussCompletion K d ≃+* GaussCompletion K d), Continuous φ ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l) ∧
      (∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionPderiv K d j f)) ∧
    ∃ (HH' : Type) (_ : Field HH') (_ : Algebra (GaussCompletion K d) HH')
      (_ : FiniteDimensional (GaussCompletion K d) HH') (_ : IsGalois (GaussCompletion K d) HH')
      (ψ : HH ≃+* HH'), (∀ f, ψ (algebraMap _ HH f) = algebraMap _ HH' (φ.symm f)) ∧
    ∃ D'' : Fin (d + 1) → Derivation ℤ HH' HH',
      (∀ j z, D'' j (ψ z) = ψ (∑ l, extensionConstHom K d HH (h j l) * D' l z)) ∧
    ∃ (Y : Type) (_ : Fintype Y) (u : Y → Fin (d + 1) → HH') (M : Y → HH'),
      isHyperplaneMomentData K d HH' D'' u M (fun c j => ∑ l, h j l * x c l) ∧
      (∀ y j k, ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) (u y)
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = M y * u y j * u y k) ∧
      (∀ v : Fin (d + 1) → HH', v ≠ 0 → (∀ y, ¬ areProportional v (u y)) → ∀ j k,
        ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) v
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = 0) ∧
      abAB_post K d HH' D'' u M (fun c j => ∑ l, h j l * x c l)

def hasTorsorData {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (d : ℕ) (hg : S.g = d + 1)
    {HH : Type} [Field HH] (j : HH →+* CC) (E : Fin (d + 1) → Fin (d + 1) → HH) : Prop :=
  ∃ (h : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC)
    (rf : Fin h → ℕ → ℕ → CC) (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p])
    (w : Fin S.g → Fin h → CC) (la : Fin h → Fin S.g → CC) (m' : ℕ),
    1 ≤ m' ∧ isKummerApproxData S ε P f rf ka w ∧ isLogDerivLimit D f la ∧ linearCombinationApproxCoboundary S P w ∧
    (∀ i0 l0 : Fin h, l0 < i0 → cupIsCoboundaryModPow S P m' (elementaryPadicMatrix i0 l0)) ∧
    ∀ a k, j (E a k) =
      (∑ l, w (Fin.cast hg.symm a) l * la l (Fin.cast hg.symm k)) / S.y (Fin.cast hg.symm k)

def curveOfTorsors : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (hg : S.g = d + 1)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (j : HH →+* CC),
    (∀ k f, D' k (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d k f)) →
    isKummerData S ε r κ → isLogDerivations S D →
    (∀ a, j a ∈ S.FF) →
    (∀ a, j (extensionVar K d HH a) = S.y (Fin.cast hg.symm a)) →
    (∀ k a, j (D' k a) = (S.y (Fin.cast hg.symm k))⁻¹ * D (Fin.cast hg.symm k) (j a)) →
    (∀ i, (∀ a k, E i a k = 0) ∨ hasTorsorData S ε D d hg j (E i)) →
    (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ a k, σ (E i a k) = E (π i) a k) →
    (∀ c, x c ≠ 0) →
    (∀ a k, ∑ i, extensionConstHom K d HH (m i) * E i a k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c a * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) →
    ∃ (yv : I → Fin (d + 1) → HH) (ρ : I → HH),
      rawFormCoeffData K d HH D' m E yv ρ x ∧ curveExistenceConclusion K d HH D' m E yv x

end AbsoluteGrothendieck.GaussFields.TorsorsToCurve

end
