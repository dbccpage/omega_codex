import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius
def IsUnramifiedWithFrobenius (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O) : Prop := IsDomain O ∧ Module.Finite ℤ_[l] O ∧ Module.Free ℤ_[l] O ∧
  (Ideal.span {(l : O)}).IsMaximal ∧ (∀ a : ℤ_[l], si (algebraMap _ O a) = algebraMap _ O a) ∧ ∀ a, (l : O) ∣ si a - a ^ l
section
variable {G : Type} [Group G] [TopologicalSpace G]
def Fre (l : ℕ) [Fact l.Prime] (De : Subgroup G) (F : G) : Prop := De.Normal ∧ IsClosed (De : Set G) ∧ Dense ((De ⊔ Subgroup.zpowers F : Subgroup G) : Set G) ∧
  (∀ N : OpenNormalSubgroup G, IsPGroup l (De.map (QuotientGroup.mk' N.toSubgroup))) ∧
  (∃ (r : ℕ) (x : Fin r → De), ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ y : Fin r → P, ∃! f : De →* P, IsOpen (f.ker : Set De) ∧ ∀ i, f (x i) = y i) ∧
  ∀ χ : De →* Multiplicative ℤ_[l], Continuous χ → (∀ g g' : De, g'.1 = F * g.1 * F⁻¹ → χ g' = χ g) → χ = 1
end
def ev {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {d : ℕ} (ρ : G →* GL (Fin d) R) (u : MonoidAlgebra O G) : Matrix (Fin d) (Fin d) R :=
  u.coeff.sum fun g c => c • (ρ g).val
def GroupRingUnitsOnProduct : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (G : Fin 2 → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)] (De : ∀ i, Subgroup (G i)) (F : ∀ i, G i), (∀ i, Fre l (De i) (F i)) →
  ∀ (R : Type) [CommRing R] [Algebra O R] (d : ℕ) (ρ : (∀ i, G i) →* GL (Fin d) R), IsNilpotent (l : R) → IsOpen (ρ.ker : Set (∀ i, G i)) →
  ∃ N : OpenNormalSubgroup (∀ i, G i), N.toSubgroup ≤ ρ.ker ∧ ∀ u u' : MonoidAlgebra O (∀ i, G i), (∀ g ∈ u.coeff.support ∪ u'.coeff.support, ∀ i, g i ∈ De i) →
    IsUnit (u.coeff.sum fun _ c => c) → (∀ d' (τ : (∀ i, G i) →* GL (Fin d') (PadicAlgCl l)), N.toSubgroup ≤ τ.ker →
      (ev τ u).det = (ev τ u').det) → (ev ρ u).det = (ev ρ u').det
section T
variable (O : Type) [CommRing O] {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
variable (T) in
def CommutatorSubmodule : Submodule O T := Submodule.span O {z | ∃ a b, z = a * b - b * a}
def MonoidAlgebraFrobeniusPower (si : O ≃+* O) (N : ℕ) (u : MonoidAlgebra O Γ) : MonoidAlgebra O Γ := u.coeff.sum fun g c => MonoidAlgebra.single (g ^ N) (si c)
def AugmentationPower (m : Γ →* Tˣ) (k : ℕ) : Submodule O T := Submodule.span O (Set.range fun g => (m g : T) - 1) ^ k
def mp (m : Γ →* Tˣ) (u : MonoidAlgebra O Γ) : T := u.coeff.sum fun g c => c • (m g : T)
def IsTruncatedGroupRing (m : Γ →* Tˣ) (n : ℕ) : Prop := 2 ≤ n ∧ Module.Finite O T ∧ Function.Surjective (mp O m) ∧
  (∀ u, mp O m u = 0 ↔ u ∈ AugmentationPower O (MonoidAlgebra.of O Γ).toHomUnits n) ∧ (∀ k (a : O) z, a ≠ 0 → a • z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T → z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T) ∧
  (∀ k (a : O) z, a ≠ 0 → a • z ∈ AugmentationPower O m k → z ∈ AugmentationPower O m k) ∧ (∀ k, AugmentationPower O m (k + 1) ⊓ (AugmentationPower O m (k + 2) ⊔ CommutatorSubmodule O T) ≤ AugmentationPower O m (k + 2) ⊔ Submodule.span O {z | ∃ g, ∃ y ∈ AugmentationPower O m k, z = m g * y - y * m g}) ∧
  ∃ D : T →ₗ[O] T, (∀ a b, D (a * b) = D a * b + a * D b) ∧ ∀ k, ∀ z ∈ AugmentationPower O m k, D z - (k : O) • z ∈ AugmentationPower O m (k + 1)
def IsFrobeniusPowerQuotient (si : O ≃+* O) (l j : ℕ) (u a : MonoidAlgebra O Γ) : Prop := u ^ l ^ (j + 1) - MonoidAlgebraFrobeniusPower O si l (u ^ l ^ j) - (l : O) ^ (j + 1) • a ∈ CommutatorSubmodule O (MonoidAlgebra O Γ)
def Gam (si : O ≃+* O) (l : ℕ) (m : Γ →* Tˣ) (γ : T → T ⧸ CommutatorSubmodule O T) : Prop := ∀ c : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ u a, mp O m u - 1 ∈ AugmentationPower O m 1 → IsFrobeniusPowerQuotient O si l j u a →
  ∃ z, γ (mp O m u) - (CommutatorSubmodule O T).mkQ (mp O m a) = (l : O) ^ c • z
end T
def UnramifiedGroupAlgebraFact : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ (Γ : Type) [Group Γ] (j : ℕ) (u : MonoidAlgebra O Γ), ∃ a, IsFrobeniusPowerQuotient O si l j u a
def ColouringsInRing : Prop := ∀ (O T Γ : Type) [CommRing O] [Ring T] [Algebra O T] [Group Γ] (m : Γ →* Tˣ) (k : ℕ) (g : Fin (k + 1) → Γ), ∃ w : ℕ → T, (∀ i, w i ∈ AugmentationPower O m (k + 1)) ∧ (k ≠ 0 → w 0 = 0) ∧
  (k = 0 → w 0 = (m (g 0) : T) - 1) ∧ ∀ N : ℕ, let z := ∑ A : Finset (Fin (k + 1)), (-1 : T) ^ (k + 1 - A.card) * (m (((List.finRange (k + 1)).filter (· ∈ A)).map g).prod ^ N : Tˣ)
    z ∈ AugmentationPower O m (k + 1) ∧ z - N • ∑ i ∈ Finset.range (k + 1), N.choose i • w i ∈ AugmentationPower O m (k + 2) ⊔ CommutatorSubmodule O T
def MagnusExpansionExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ (r : Fin 2 → ℕ) (n : ℕ), 2 ≤ n → ∃ (T : Type) (_ : Ring T) (_ : Algebra O T) (m : (∀ i, FreeGroup (Fin (r i))) →* Tˣ), IsTruncatedGroupRing O m n
def G1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ (Γ T : Type) [Group Γ] [Ring T] [Algebra O T] (m : Γ →* Tˣ) (n : ℕ), IsTruncatedGroupRing O m n → ∃ γ, Gam O si l m γ ∧ ∀ u v : T, u - 1 ∈ AugmentationPower O m 1 → v - 1 ∈ AugmentationPower O m 1 → γ (u * v) = γ u + γ v ∧ γ u ∈ (AugmentationPower O m 1).map (CommutatorSubmodule O T).mkQ
def G2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ (Γ T : Type) [Group Γ] [Ring T] [Algebra O T] (m : Γ →* Tˣ) (n : ℕ), IsTruncatedGroupRing O m n → ∀ γ, Gam O si l m γ → (∀ (a : Γ →₀ O) (u : T), u - 1 - (a.sum fun g c => c • ((m g : T) - 1)) ∈ AugmentationPower O m 2 →
    γ u - (CommutatorSubmodule O T).mkQ (a.sum fun g c => (c - si c) • ((m g : T) - 1)) ∈ (AugmentationPower O m 2).map (CommutatorSubmodule O T).mkQ) ∧ ∀ k ≥ 2, (∀ y ∈ AugmentationPower O m k, ∃ x ∈ AugmentationPower O m k,
    γ (1 + x) - (CommutatorSubmodule O T).mkQ y ∈ (AugmentationPower O m (k + 1)).map (CommutatorSubmodule O T).mkQ) ∧ ∀ (c : ℕ), ∀ x ∈ AugmentationPower O m k, (∃ z, γ (1 + x) - (l : O) ^ c • z ∈ (AugmentationPower O m (k + 1)).map (CommutatorSubmodule O T).mkQ) →
    ∃ x' ∈ AugmentationPower O m k, x - (l : O) ^ c • x' ∈ AugmentationPower O m (k + 1) ⊔ CommutatorSubmodule O T
def G3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ (Γ T : Type) [Group Γ] [Ring T] [Algebra O T] (m : Γ →* Tˣ) (n : ℕ), IsTruncatedGroupRing O m n → ∀ γ, Gam O si l m γ → (∀ (a : Γ →₀ O) (y : T), (∀ g, Algebra.trace ℤ_[l] O (a g) = 0) → y - (a.sum fun g c => c • ((m g : T) - 1)) ∈ AugmentationPower O m 2 →
    ∃ v, v - 1 ∈ AugmentationPower O m 1 ∧ γ v = (CommutatorSubmodule O T).mkQ y) ∧ ∀ c : ℕ, ∃ c', ∀ u : Tˣ, u.1 - 1 ∈ AugmentationPower O m 1 → (∃ z, γ u = (l : O) ^ c' • z) →
    ∃ (g : Γ) (w : Tˣ) (x : T), w ∈ commutator Tˣ ∧ w.1 - 1 ∈ AugmentationPower O m 2 ∧ u.1 = m g * w * (1 + (l : O) ^ c • x)
def G4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (si : O ≃+* O), IsUnramifiedWithFrobenius l O si → ∀ [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (G : Type) [Group G] [Finite G] (P : Subgroup G) (u u' : MonoidAlgebra O G), IsPGroup l P →
  (∀ g ∈ u.coeff.support ∪ u'.coeff.support, g ∈ P) → (u.coeff.sum fun _ c => c) = 1 → (∀ d (τ : G →* GL (Fin d) (PadicAlgCl l)),
    (ev τ u).det = (ev τ u').det) →
  ∀ c : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ a a', IsFrobeniusPowerQuotient O si l j u a → IsFrobeniusPowerQuotient O si l j u' a' → ∃ z, a - a' - (l : O) ^ c • z ∈ CommutatorSubmodule O (MonoidAlgebra O G)
def GroupRingUnitsImplication : Prop := UnramifiedGroupAlgebraFact → MagnusExpansionExists → G1 → G3 → G4 → GroupRingUnitsOnProduct
end PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius
