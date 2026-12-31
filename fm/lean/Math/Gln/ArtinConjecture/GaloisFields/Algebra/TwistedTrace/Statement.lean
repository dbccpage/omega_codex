import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGalois.FA

section TT
variable (O : Type) [CommRing O] (m f : ℕ) [NeZero f]

abbrev B0 := MvPowerSeries (Fin m × ZMod f) O
def cyclicVariableShift : B0 O m f ≃ₐ[O] B0 O m f :=
  MvPowerSeries.renameEquiv O (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.addRight (1 : ZMod f)))
def diag : B0 O m f →ₐ[O] MvPowerSeries (Fin m) O := MvPowerSeries.rename (Prod.fst)
abbrev BB (q : Ideal (B0 O m f)) [q.IsPrime] :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
def toB (q : Ideal (B0 O m f)) [q.IsPrime] : B0 O m f →+* BB O m f q :=
  (algebraMap (Localization.AtPrime q) (BB O m f q)).comp (algebraMap _ (Localization.AtPrime q))
def LocalizedDiagonalIdeal₂ (q : Ideal (B0 O m f)) [q.IsPrime] : Ideal (BB O m f q) :=
  (RingHom.ker (diag O m f)).map (toB O m f q)
abbrev LocalizedBaseQuotient (q : Ideal (B0 O m f)) [q.IsPrime] := BB O m f q ⧸ LocalizedDiagonalIdeal₂ O m f q
end TT

def TwistedTraceLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime], RingHom.ker (diag O m f) ≤ q →
  ∀ (γB : BB O m f q ≃+* BB O m f q), (∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) →
  ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] [Algebra (LocalizedBaseQuotient O m f q) 𝕂] [FaithfulSMul (LocalizedBaseQuotient O m f q) 𝕂]
    [Algebra.IsAlgebraic (LocalizedBaseQuotient O m f q) 𝕂]
    (D : Fin m → Derivation ℤ 𝕂 𝕂),
    (∀ i (z : LocalizedBaseQuotient O m f q), D i (algebraMap _ 𝕂 z) ∈ (algebraMap (LocalizedBaseQuotient O m f q) 𝕂).range) →
    (∀ i (x x' : B0 O m f), diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D i (algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x))) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x'))) →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (BB O m f q) 𝒜] [Module.Finite (BB O m f q) 𝒜]
    (γ : 𝒜 ≃+* 𝒜), (∀ x, γ (algebraMap _ 𝒜 x) = algebraMap _ 𝒜 (γB x)) →
    (∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap (BB O m f q) 𝒜) = LocalizedDiagonalIdeal₂ O m f q →
      Algebra.IsEtaleAt (BB O m f q) Q) →
  ∀ (j : ℕ) (a : Fin j → 𝒜), (∀ k, γ (a k) = a k) → ∀ (c : 𝒜) (i : Fin j → Fin m),
    let Φ : Set (𝒜 →+* 𝕂) := {y | (∀ x, y (algebraMap _ 𝒜 x) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ x)) ∧ ∀ x, y (γ x) = y x}
    Φ.Finite ∧ ∃ z : LocalizedBaseQuotient O m f q,
      ∑ᶠ y ∈ Φ, y c * Matrix.det (Matrix.of fun k l => D (i l) (y (a k))) =
        (f : 𝕂) ^ j * algebraMap (LocalizedBaseQuotient O m f q) 𝕂 z

def TwistedTraceHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime], RingHom.ker (diag O m f) ≤ q →
    IsRegularLocalRing (BB O m f q) ∧ IsRegularLocalRing (LocalizedBaseQuotient O m f q) ∧ IsDomain (LocalizedBaseQuotient O m f q) ∧
    CharZero (LocalizedBaseQuotient O m f q) ∧
    (∃! γB : BB O m f q ≃+* BB O m f q, ∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) ∧
    ∀ i, ∃! D : Derivation ℤ (LocalizedBaseQuotient O m f q) (LocalizedBaseQuotient O m f q), ∀ (x x' : B0 O m f),
      diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D (Ideal.Quotient.mk _ (toB O m f q x)) = Ideal.Quotient.mk _ (toB O m f q x')

open Filter Topology

def valAt (p : ℕ) {Λ : Type} [CommRing Λ] (Q : Ideal Λ) [Q.IsPrime] (x : Λ) : ℝ :=
  ((Ring.ord (Localization.AtPrime Q) (algebraMap Λ _ x)).toNat : ℝ) /
    ((Ring.ord (Localization.AtPrime Q) (p : Localization.AtPrime Q)).toNat : ℝ)

def PointsOverMixedCharacteristicDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W], (p : W) ∈ IsLocalRing.maximalIdeal W →
  ∀ (C : Type) [Field C] [IsAlgClosed C] [Algebra W C] (v : Valuation C NNReal),
    v (p : C) = (p : NNReal)⁻¹ → (∀ w : W, v (algebraMap W C w) ≤ 1) →
  ∀ (e : ℕ) (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsIntegrallyClosed Λ]
    [Algebra (MvPowerSeries (Fin e) W) Λ] [Module.Finite (MvPowerSeries (Fin e) W) Λ]
    [FaithfulSMul (MvPowerSeries (Fin e) W) Λ]
    (Q : Ideal Λ) [Q.IsPrime], Q.height = 1 → (p : Λ) ∈ Q →
  ∃ x : ℕ → (Λ →+* C),
    (∀ j (w : W), x j (algebraMap _ Λ (MvPowerSeries.C w : MvPowerSeries (Fin e) W)) = algebraMap W C w) ∧
    (∀ j i, IsOfFinOrder (1 + x j (algebraMap _ Λ (MvPowerSeries.X i : MvPowerSeries (Fin e) W)))) ∧
    (∀ j i, v (x j (algebraMap _ Λ (MvPowerSeries.X i : MvPowerSeries (Fin e) W))) < 1) ∧
    ∀ g : Λ, g ≠ 0 → Tendsto (fun j => ((v (x j g) : NNReal) : ℝ)) atTop (𝓝 ((p : ℝ) ^ (-valAt p Q g)))

section step1
variable {R : Type} [CommRing R] {a b e : ℕ}
def act {m n : ℕ} (d : Matrix (Fin m) (Fin n) R) (M : Type) [AddCommGroup M] [Module R M] :
    (Fin n → M) →ₗ[R] (Fin m → M) := LinearMap.pi fun i => ∑ j, d i j • LinearMap.proj j
abbrev MiddleCohomologyWithCoeffs (d0 : Matrix (Fin b) (Fin a) R) (d1 : Matrix (Fin e) (Fin b) R) (M : Type) [AddCommGroup M] [Module R M] :
    Type := LinearMap.ker (act d1 M) ⧸ (LinearMap.range (act d0 M)).comap (LinearMap.ker (act d1 M)).subtype
structure NatEnd (d0 : Matrix (Fin b) (Fin a) R) (d1 : Matrix (Fin e) (Fin b) R) where
  Z : ∀ (M : Type) [AddCommGroup M] [Module R M], IsFiniteLength R M → (MiddleCohomologyWithCoeffs d0 d1 M →ₗ[R] MiddleCohomologyWithCoeffs d0 d1 M)
  nat : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (h : IsFiniteLength R M)
    (h' : IsFiniteLength R M') (φ : M →ₗ[R] M') (x y : LinearMap.ker (act d1 M)) (x' y' : LinearMap.ker (act d1 M')),
    x'.1 = φ ∘ x.1 → y'.1 = φ ∘ y.1 → Z M h (Submodule.Quotient.mk x) = Submodule.Quotient.mk y →
    Z M' h' (Submodule.Quotient.mk x') = Submodule.Quotient.mk y'
def IsMid (d0 : Matrix (Fin b) (Fin a) R) (d1 : Matrix (Fin e) (Fin b) R) (u : Matrix (Fin b) (Fin b) R) : Prop :=
  (∃ u0, u * d0 = d0 * u0) ∧ ∃ u2, d1 * u = u2 * d1
def NatEnd.IsInducedByMatrix {d0 : Matrix (Fin b) (Fin a) R} {d1 : Matrix (Fin e) (Fin b) R} (Z : NatEnd d0 d1)
    (u : Matrix (Fin b) (Fin b) R) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) (x y : LinearMap.ker (act d1 M)),
    y.1 = act u M x.1 → Z.Z M h (Submodule.Quotient.mk x) = Submodule.Quotient.mk y
end step1
def F8_step1 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (a b e : ℕ) (d0 : Matrix (Fin b) (Fin a) R)
  (d1 : Matrix (Fin e) (Fin b) R), d1 * d0 = 0 → ∀ Z : NatEnd d0 d1, ∃ u, IsMid d0 d1 u ∧ Z.IsInducedByMatrix u

open scoped TensorProduct in
def UnramifiedExtensionNormality : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [IsLocalRing T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T]
    [FaithfulSMul (MvPowerSeries (Fin d) O) T],
    (∀ t : T, ∃ o : O, ¬ IsUnit (t - algebraMap (MvPowerSeries (Fin d) O) T (MvPowerSeries.C o))) →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsDomain (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) ∧
    IsIntegrallyClosed (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) ∧
    IsLocalRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def F_degree : Prop := ∀ (S A' A L : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
  [CommRing A'] [IsDomain A'] [CommRing A] [IsDomain A] [Algebra S A'] [Algebra S A] [Module.Finite S A']
  [Module.Finite S A] [FaithfulSMul S A'] [FaithfulSMul S A] [Field L] [IsAlgClosed L] (f : A' →ₐ[S] A) (x : S →+* L),
  Function.Injective f →
  (∀ (Q : Ideal A) [Q.IsPrime], Q.comap (algebraMap S A) = RingHom.ker x → Algebra.IsEtaleAt S Q) →
  (∀ y y' : A →+* L, y.comp (algebraMap S A) = x → y'.comp (algebraMap S A) = x →
    y.comp f.toRingHom = y'.comp f.toRingHom → y = y') →
  ∀ a : A, ∃ u v : A', f v ≠ 0 ∧ f v * a = f u

def CharpolyRootsAtPoint : Prop := ∀ (B Z L : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
  [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z] [Field L] [IsAlgClosed L]
  (t : Z) (x : B →+* L),
  let P : Polynomial B := minpoly B t ^ (Module.finrank B Z / (minpoly B t).natDegree)
  (∀ r, (P.map x).IsRoot r ↔ ∃ y : Z →+* L, y.comp (algebraMap B Z) = x ∧ y t = r) ∧
  ∀ y : Z →+* L, y.comp (algebraMap B Z) = x →
    (∀ y' : Z →+* L, y'.comp (algebraMap B Z) = x → y' t = y t → y' = y) →
    (∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q) →
    (P.map x).rootMultiplicity (y t) = 1

end ArtinGalois.FA
