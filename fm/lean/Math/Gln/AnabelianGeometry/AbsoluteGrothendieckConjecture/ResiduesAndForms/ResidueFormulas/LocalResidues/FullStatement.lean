import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LocalResidueStatement

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def abAB_one (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (d + 1) → Ω), Q ≠ 0 →
    ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 →
    ∀ y, (∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
        eval₂ (extensionConstHom K d HH) (u y) P = 0 →
        eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) →
      ∃ (y' : Y) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y' j)

def abAB_two (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {Y : Type} (u : Y → Fin (d + 1) → HH) (M : Y → HH) : Prop :=
  ∀ [Algebra K HH], (∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) →
    ∃ ω : ∀ y : Y, (Fin (d + 1) → K) →ₗ[K] KaehlerDifferential K (pointFunctionField K HH (u y)),
      (∀ y w w', coordinatePairing K HH (u y) w' • ω y w = coordinatePairing K HH (u y) w • ω y w') ∧
      (∀ y w, ω y w = 0 ↔ coordinatePairing K HH (u y) w = 0) ∧
      (∀ y w i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ →
        ℓ (ω y w) = M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i) ∧
      (∀ y y' (e : pointFunctionField K HH (u y) ≃ₐ[K] pointFunctionField K HH (u y')),
        (∀ j, e (coordinateGenerator K HH (u y) j) = coordinateGenerator K HH (u y') j) →
        ∀ w g v, ω y w = g • KaehlerDifferential.D K (pointFunctionField K HH (u y)) v →
          ω y' w = e g • KaehlerDifferential.D K (pointFunctionField K HH (u y')) (e v)) ∧
      (∀ y w (ν : KaehlerDifferential K (pointFunctionField K HH (u y))),
        (∀ i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ →
          ℓ ν = M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i) → ν = ω y w)

open scoped Classical in
def abAB_three (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {Y : Type} (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  ∀ [Algebra K HH], (∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω],
    (∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c)) →
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω],
    Algebra.IsAlgebraic K k →
  ∀ (N : ℕ) (yr : Fin N → Y),
    (∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j))) →
  ∀ (b i : Fin N → Fin (d + 1)), (∀ r, D' (i r) (u (yr r) (b r)) ≠ 0) →
  ∀ (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω),
    (∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) →
  ∀ (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)), q a ≠ 0 →
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k), A.IsHomogeneous n → B.IsHomogeneous n →
    eval q B ≠ 0 → ∀ (φ : ∀ r, G r),
    (∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r)))) →
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0)

def abAB_uniq (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) : Prop :=
  ∀ (Z : Finset (Ideal (MvPolynomial (Fin (d + 1)) K))),
    (∀ p ∈ Z, p.IsPrime ∧ isHomogeneousMvIdeal p ∧ ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ p) = 2) →
    (∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (d + 1) → Ω), Q ≠ 0 →
      ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 →
      ((∃ p ∈ Z, ∀ P ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) ↔
        ∃ (y : Y) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y j))) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K), P.IsHomogeneous n →
      ((∀ p ∈ Z, P ∈ p) ↔ ∀ y, eval₂ (extensionConstHom K d HH) (u y) P = 0)

def abAB_post (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {Y : Type} (u : Y → Fin (d + 1) → HH) (M : Y → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  abAB_one K d HH u ∧
  (∀ y, ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸
      RingHom.ker (eval₂Hom (extensionConstHom K d HH) (u y))) = 1) ∧
  abAB_two K d HH D' u M ∧
  abAB_three K d HH D' u M x ∧
  abAB_uniq K d HH u

open scoped Classical in
def abAB_whole : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K],
    isDiscretelyValuedNorm K → ∀ (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
    rawFormCoeffData K d HH D' m E yv ρ x →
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

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
