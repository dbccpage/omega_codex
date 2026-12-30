import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.SmallOperatorLemmas
open NumberField Filter ArtinGalois.SmallHeckeOperators

def MulIndep (a b : ℕ) : Prop := ∀ k l : ℤ, (a : ℝ) ^ k = (b : ℝ) ^ l → k = 0 ∧ l = 0

def Curve {d : ℕ} (q : Fin d → ℕ) (R : ℝ) : Set (Fin d → ℂ) :=
  {y | ∃ s : ℂ, ‖s‖ ≤ R ∧ y = fun i => (q i : ℂ) ^ s}

def L2 : Prop :=
  ∀ (d : ℕ) (q : Fin d → ℕ) (x : Fin d → ℂ), (∀ i, 1 < q i) → (∃ i j, MulIndep (q i) (q j)) → (∀ i, x i ≠ 0) →
    (∀ s : ℂ, x ≠ fun i => (q i : ℂ) ^ s) → ∀ R : ℝ, Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev (Curve q R) x

def FarUnionLaurent : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℂ) (Z : Set (Fin d → ℂ)) (Zs : ℕ → Set (Fin d → ℂ)),
    IsCompact Z → (∀ z ∈ Z, ∀ i, z i ≠ 0) → Z ⊆ ⋃ j, Zs j → (∀ j, Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev (Zs j) x) →
    Far MvLaurentPolynomial₂.cost MvLaurentPolynomial₂.ev Z x

abbrev HeckeAlgebraAt (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) : Type := {h : SphericalHeckeElement K N // h.IsSupportedAt₂ V}

@[instance_reducible] def heckeWeakTopology (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) : TopologicalSpace (Pt K) :=
  TopologicalSpace.induced (fun (y : Pt K) (h : HeckeAlgebraAt K N V) => h.1.ev y) inferInstance

def IsHeckePointAt {K : Type} [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (x : Pt K) : Prop :=
  ∀ w ∈ V, (x w).card = N ∧ (0 : ℂ) ∉ x w

def FarUnionH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (Zs : ℕ → Set (Pt K)) (x : Pt K),
    @IsCompact (Pt K) (heckeWeakTopology K N V) Z → (∀ z ∈ Z, ∀ h : HeckeAlgebraAt K N V, ‖h.1.ev z‖ ≤ h.1.l1) →
    Z ⊆ ⋃ j, Zs j → (∀ j, Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) (Zs j) x) →
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) Z x

def CountForms : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : Set (RamanujanSelberg.Form K), C.Countable ∧ ∀ ρ : RamanujanSelberg.Form K, ∃ ρ' ∈ C, ∃ t : ℝ,
    ρ'.n = ρ.n ∧ ∀ᶠ w in cofinite, ∀ a b : Multiset ℂ, RamanujanSelberg.Sat w ρ.φ a → RamanujanSelberg.Sat w ρ'.φ b →
      a = b.map (· * (RamanujanSelberg.q w : ℂ) ^ (-(t * Complex.I)))

def L3 : Prop :=
  L2 → FarUnionLaurent → FarUnionH → CountForms →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (x : Pt K),
    Large V → @IsCompact (Pt K) (heckeWeakTopology K N V) Z → (∀ z ∈ Z, IsHeckePointAt N V z ∧ Eis z) →
    (∀ z ∈ Z, ∀ h : HeckeAlgebraAt K N V, ‖h.1.ev z‖ ≤ h.1.l1) → IsHeckePointAt N V x → ¬ Eis x →
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) Z x

end ArtinGalois.SmallOperatorLemmas

end
