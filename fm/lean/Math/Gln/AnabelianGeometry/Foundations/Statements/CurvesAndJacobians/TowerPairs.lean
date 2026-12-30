import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

structure T2 (K k : Type) [Field K] [Field k] [Algebra K k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  Pg : Type
  [gP : Group Pg]
  d : Pg →* (k ≃ₐ[K] k)
  ρ : Pg →* RingAut T
  ρ' : Pg →* RingAut T'

attribute [instance] T2.fT T2.fT' T2.iT T2.iT' T2.gP

section S

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def Fxd (ρ : G →* RingAut X) (N : Subgroup G) : Set X := {x | ∀ g ∈ N, ρ g x = x}

def Sab (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (J : Set X) : Subgroup G :=
  d.ker ⊓ ⨅ x ∈ J, (MulAction.stabilizer (RingAut X) x).comap ρ

variable (k) in
def fx (ρ : G →* RingAut X) (N : Subgroup G) : IntermediateField k X :=
  IntermediateField.adjoin k (Fxd ρ N)

def IsUnramifiedCurveTower (l : ℕ) (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) : Prop :=
  (∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c)) ∧
  ∀ J : Finset X,
    B.IsFunField k (fx k ρ (Sab d ρ (J : Set X))) ∧
    (∃ a : ℕ, (Sab d ρ (J : Set X)).relIndex d.ker = l ^ a) ∧
    (∀ (hle : fx k ρ (Sab d ρ ∅) ≤ fx k ρ (Sab d ρ (J : Set X)))
      (W : B.HPlace k (fx k ρ (Sab d ρ (J : Set X)))) (V : B.HPlace k (fx k ρ (Sab d ρ ∅)))
      (t : fx k ρ (Sab d ρ ∅)),
      W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → B.IsUnif V t →
        B.IsUnif W (IntermediateField.inclusion hle t)) ∧
    (∀ (f : fx k ρ (Sab d ρ (J : Set X))) (D : B.HDiv k (fx k ρ (Sab d ρ (J : Set X)))),
      f ≠ 0 → B.IsDivOf k (fx k ρ (Sab d ρ (J : Set X))) f (l • D) → ∃ y : X, y ^ l = (f : X)) ∧
    ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x

end S

namespace T2

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def IsValidTowerPair (𝒯 : T2 K k) (l : ℕ) : Prop :=
  IsUnramifiedCurveTower l 𝒯.d 𝒯.ρ ∧ IsUnramifiedCurveTower l 𝒯.d 𝒯.ρ' ∧
    (∀ y : 𝒯.T', ∃ J : Finset 𝒯.T, ∀ g : 𝒯.Pg, (∀ x ∈ J, 𝒯.ρ g x = x) → 𝒯.ρ' g y = y) ∧
    (∃ g' ≥ 2, B.IsGenus k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) g') ∧ IsNonIsotrivial k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))

def IsTowerPairLevel (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) : Prop := ∃ J' : Finset 𝒯.T', N = Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')

end T2

section P

variable {k F E G : Type} [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G]

def kaA (γ : E ≃ₐ[k] E) : B.ConstantPreservingAut₃ k E :=
  ⟨γ.toRingEquiv, fun c => ⟨c, γ.commutes c⟩, fun c => ⟨c, γ.symm.commutes c⟩⟩

def pu (a : F →ₐ[k] E) : B.Pic k F →+ B.Pic k E :=
  if h : ∃ u : B.Pic k F →+ B.Pic k E, ∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      u (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' then Classical.choose h else 0

def ph (a : F →ₐ[k] E) : B.Pic k E →+ B.Pic k F :=
  if h : ∃ u : B.Pic k E →+ B.Pic k F, ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      u (QuotientAddGroup.mk D') = QuotientAddGroup.mk D then Classical.choose h else 0

end P

def PuP : Prop :=
  ∀ (k F E G : Type) [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G],
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E → B.IsFunField k G →
  ∀ (a : F →ₐ[k] E) (b : E →ₐ[k] G),
    (∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      pu a (QuotientAddGroup.mk D) = QuotientAddGroup.mk D') ∧
    (∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      ph a (QuotientAddGroup.mk D') = QuotientAddGroup.mk D) ∧
    pu (b.comp a) = (pu b).comp (pu a) ∧ ph (b.comp a) = (ph a).comp (ph b) ∧
    (∀ x : B.Pic k F, ph a (pu a x) = (@Module.finrank F E _ _ a.toRingHom.toAlgebra.toModule) • x) ∧
    (∀ (H : Subgroup (E ≃ₐ[k] E)) [Fintype H], IntermediateField.fixedField H = a.fieldRange →
      ∀ y : B.Pic k E, pu a (ph a y) = ∑ γ : H, B.Pic.push (kaA (γ : E ≃ₐ[k] E)) y) ∧
    ∀ (s : B.ConstantPreservingAut₃ k F) (s' : B.ConstantPreservingAut₃ k E), (∀ x : F, s'.σ (a x) = a (s.σ x)) →
      ∀ (x : B.Pic k F) (y : B.Pic k E),
        pu a (B.Pic.push s x) = B.Pic.push s' (pu a x) ∧ ph a (B.Pic.push s' y) = B.Pic.push s (ph a y)

section K

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def IsKummerClass₂ (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N)) : Prop :=
  ∃ (n : ℕ) (y : X) (f : fx k ρ N) (D : B.HDiv k (fx k ρ N)), y ^ l ^ n = (f : X) ∧ f ≠ 0 ∧
    B.IsDivOf k (fx k ρ N) f (l ^ n • D) ∧ x = QuotientAddGroup.mk D ∧
    ∀ g : N, ρ g y = ((χ g : kˣ) : k) • y

def IsRestrictedAction (ρ : G →* RingAut X) (g : G) (Z : IntermediateField k X) (s : B.ConstantPreservingAut₃ k Z) : Prop :=
  ∀ z : Z, ((s.σ z : Z) : X) = ρ g z

end K

def T2.IsKummerRelated {K k : Type} [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (l : ℕ) (N : Subgroup 𝒯.Pg)
    (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)) : Prop :=
  ∃ χ : N →* kˣ, IsKummerClass₂ l 𝒯.ρ' N χ x' ∧ IsKummerClass₂ l 𝒯.ρ N χ x

def TowerPairProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∃ (e : ℕ) (ψ : 𝒯.T' →+* 𝒯.T), (∀ c : k, ψ (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T c ^ p ^ e) ∧
    ∀ (g : 𝒯.Pg) (y : 𝒯.T'), 𝒯.ρ g (ψ y) = ψ (𝒯.ρ' g y)

def TowerLevelProperty : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N →
    (∃ J : Finset 𝒯.T, N = Sab 𝒯.d 𝒯.ρ (J : Set 𝒯.T)) ∧
    ((fx k 𝒯.ρ N : Set 𝒯.T) = Fxd 𝒯.ρ N) ∧ ((fx k 𝒯.ρ' N : Set 𝒯.T') = Fxd 𝒯.ρ' N) ∧
    (∀ x' ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l, ∃! χ : N →* kˣ, IsKummerClass₂ l 𝒯.ρ' N χ x') ∧
    ∀ χ : N →* kˣ, (∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : N, (g : 𝒯.Pg) ∈ N₁ → χ g = 1) →
      (∃! x' : B.Pic k (fx k 𝒯.ρ' N), IsKummerClass₂ l 𝒯.ρ' N χ x') ∧ ∃! x : B.Pic k (fx k 𝒯.ρ N), IsKummerClass₂ l 𝒯.ρ N χ x

def TowerPairFirstStep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N →
    ∃ φ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l →+ B.Pic k (fx k 𝒯.ρ N), Function.Injective φ ∧
      ∀ (x' : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x'.1 x ↔ φ x' = x

def TowerPairSecondStep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → ∀ g ∈ Subgroup.normalizer (N : Set 𝒯.Pg), ∀ (s : B.ConstantPreservingAut₃ k (fx k 𝒯.ρ N))
    (s' : B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' N)), IsRestrictedAction 𝒯.ρ g (fx k 𝒯.ρ N) s → IsRestrictedAction 𝒯.ρ' g (fx k 𝒯.ρ' N) s' →
    ∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      𝒯.IsKummerRelated l N (B.Pic.push s' x') (B.Pic.push s x)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
def TowerPairThirdStep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsTowerPairLevel N₁ → N₁ ≤ N →
  ∀ (hle : fx k 𝒯.ρ N ≤ fx k 𝒯.ρ N₁) (hle' : fx k 𝒯.ρ' N ≤ fx k 𝒯.ρ' N₁),
    (∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      𝒯.IsKummerRelated l N₁ (pu (IntermediateField.inclusion hle') x') (pu (IntermediateField.inclusion hle) x)) ∧
    (N ≤ Subgroup.normalizer (N₁ : Set 𝒯.Pg) → ∀ (y' : B.Pic k (fx k 𝒯.ρ' N₁)) (y : B.Pic k (fx k 𝒯.ρ N₁)),
      𝒯.IsKummerRelated l N₁ y' y →
      𝒯.IsKummerRelated l N (ph (IntermediateField.inclusion hle') y') (ph (IntermediateField.inclusion hle) y))

def TowerPairFourthStep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Z : IntermediateField k 𝒯.T) (Z' : IntermediateField k 𝒯.T'), B.IsFunField k Z →
    B.IsFunField k Z' → ∀ (J : Finset 𝒯.T) (J' : Finset 𝒯.T'),
  ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧ ∃ (F₀ : Subfield Z) (F₀' : Subfield Z'),
    ZarhinThetaJacobians.Kf (k := k) K₁ F₀ ∧ ZarhinThetaJacobians.Kf (k := k) K₁ F₀' ∧
    ∀ (σ : k ≃ₐ[K₁] k) (s : B.ConstantPreservingAut₃ k Z) (s' : B.ConstantPreservingAut₃ k Z'), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ σ s → ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀' σ s' →
      ∃ g : 𝒯.Pg, IsRestrictedAction 𝒯.ρ g Z s ∧ IsRestrictedAction 𝒯.ρ' g Z' s' ∧ (∀ x ∈ J, 𝒯.ρ g x = x) ∧ ∀ y ∈ J', 𝒯.ρ' g y = y

def NHk (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ g : ℕ, B.IsGenus k F g → 3 ≤ g ∧
    ∀ D : B.HDiv k F, B.HDiv.deg D = 2 → Module.finrank k (B.LSp D) ≤ 1

def TowerPairAuxiliary : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k F F' : Type) [Field k] [CharP k p] [Field F] [Field F']
    [Algebra k F] [Algebra k F'], IsAlgClosed k → l ≠ p → B.IsFunField k F → B.IsFunField k F' →
    NHk k F' → ∀ (e : ℕ) (ψ ψ' : F' →+* F),
    (∀ c : k, ψ (algebraMap k F' c) = algebraMap k F c ^ p ^ e) →
    (∀ c : k, ψ' (algebraMap k F' c) = algebraMap k F c ^ p ^ e) → ∀ ε : ℤˣ,
    (∀ (n : ℕ) (f : F') (D : B.HDiv k F') (D₁ D₂ : B.HDiv k F), B.IsDivOf k F' f (l ^ n • D) →
      B.IsDivOf k F (ψ f) (l ^ n • D₁) → B.IsDivOf k F (ψ' f) (l ^ n • D₂) →
      (QuotientAddGroup.mk D₁ : B.Pic k F) = (ε : ℤ) • (QuotientAddGroup.mk D₂ : B.Pic k F)) →
    ψ = ψ'

end PadicSections.G.Mv
