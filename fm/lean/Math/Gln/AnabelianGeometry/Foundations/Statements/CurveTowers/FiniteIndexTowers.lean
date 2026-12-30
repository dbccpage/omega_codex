import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.TowerUniqueness
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.SemilinearIntertwiner
noncomputable section
open Classical
namespace PadicSections.G.MvA3
open PadicSections.G.Mv
section S
variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]
def IsFiniteIndexCurveTower (l : ℕ) (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) : Prop :=
  (∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c)) ∧
  ∀ J : Finset X, B.IsFunField k (fx k ρ (Sab d ρ (J : Set X))) ∧
    (Sab d ρ (J : Set X)).relIndex d.ker ≠ 0 ∧
    (∀ (f : fx k ρ (Sab d ρ (J : Set X))) (D : B.HDiv k (fx k ρ (Sab d ρ (J : Set X)))),
      f ≠ 0 → B.IsDivOf k (fx k ρ (Sab d ρ (J : Set X))) f (l • D) → ∃ y : X, y ^ l = (f : X)) ∧
    ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x
variable (k) in
def KSt (l : ℕ) (ρ : G →* RingAut X) (N₁ N₂ : Subgroup G) : Prop :=
  ∃ (y : X) (f : fx k ρ N₁) (D : B.HDiv k (fx k ρ N₁)), f ≠ 0 ∧ B.IsDivOf k (fx k ρ N₁) f (l • D) ∧
    y ^ l = (f : X) ∧ N₂ = N₁ ⊓ (MulAction.stabilizer (RingAut X) y).comap ρ
variable (k) in
def Rch (l : ℕ) (ρ : G →* RingAut X) : Subgroup G → Subgroup G → Prop :=
  Relation.ReflTransGen (KSt k l ρ)
variable (k) in
def Urm (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) : IntermediateField k X :=
  ⨆ (N₁ : Subgroup G) (_ : Rch k l ρ N N₁), fx k ρ N₁
end S
section T
variable {K k : Type} [Field K] [Field k] [Algebra K k]
def FiniteIndexTowerPair.IsFiniteIndexTowerPair (𝒯 : T2 K k) (l : ℕ) : Prop := IsFiniteIndexCurveTower l 𝒯.d 𝒯.ρ ∧ IsFiniteIndexCurveTower l 𝒯.d 𝒯.ρ' ∧
  ∀ y : 𝒯.T', ∃ J : Finset 𝒯.T, ∀ g : 𝒯.Pg, (∀ x ∈ J, 𝒯.ρ g x = x) → 𝒯.ρ' g y = y
def FiniteIndexTowerPair.Gdl (𝒯 : T2 K k) (N : Subgroup 𝒯.Pg) : Prop :=
  (∃ g' ≥ 2, B.IsGenus k (fx k 𝒯.ρ' N) g') ∧ IsNonIsotrivial k (fx k 𝒯.ρ' N)
def FiniteIndexTowerPair.Srv (𝒯 : T2 K k) (p l : ℕ) (N : Subgroup 𝒯.Pg) (e : ℕ) (ψ : Urm k l 𝒯.ρ' N →+* 𝒯.T) : Prop :=
  (∀ c : k, ψ (algebraMap k _ c) = algebraMap k 𝒯.T c ^ p ^ e) ∧
  ∀ g ∈ N, ∀ y y₁ : Urm k l 𝒯.ρ' N, (y₁ : 𝒯.T') = 𝒯.ρ' g y → 𝒯.ρ g (ψ y) = ψ y₁
end T
def FiniteIndexTowerProperty₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (K k X G : Type) [Field K] [Field k] [Field X] [Algebra K k] [Algebra k X]
    [Group G], IsAlgClosed k → (l : k) ≠ 0 → ∀ (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X), IsFiniteIndexCurveTower l d ρ →
  ∀ (J₀ : Finset X) (N : Subgroup G), N = Sab d ρ (J₀ : Set X) →
  (∀ N₁, Rch k l ρ N N₁ → N₁ ≤ N ∧ (∃ a : ℕ, N₁.relIndex N = l ^ a) ∧
    ∃ J : Finset X, N₁ = Sab d ρ (J : Set X)) ∧
  (∀ (N₁ : Subgroup G) (J : Finset X), Rch k l ρ N N₁ → Sab d ρ (J : Set X) ≤ N →
    Rch k l ρ (Sab d ρ (J : Set X)) (N₁ ⊓ Sab d ρ (J : Set X))) ∧
  (∀ J : Finset X, (∀ x ∈ J, x ∈ Urm k l ρ N) → ∃ N₁, Rch k l ρ N N₁ ∧ ∀ x ∈ J, x ∈ Fxd ρ N₁) ∧
  ∀ g ∈ Subgroup.normalizer (N : Set G), ∀ x ∈ Urm k l ρ N, ρ g x ∈ Urm k l ρ N
def ARu : Prop := ∀ (l : ℕ) [Fact l.Prime] (K k X G : Type) [Field K] [Field k] [Field X] [Algebra K k] [Algebra k X]
    [Group G], IsAlgClosed k → (l : k) ≠ 0 → ∀ (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X), IsFiniteIndexCurveTower l d ρ →
  ∀ (J₀ : Finset X) (N N₁ : Subgroup G), N = Sab d ρ (J₀ : Set X) → Rch k l ρ N N₁ →
  ∀ (hle : fx k ρ N ≤ fx k ρ N₁) (W : B.HPlace k (fx k ρ N₁)) (V : B.HPlace k (fx k ρ N)) (t : fx k ρ N),
    W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → B.IsUnif V t →
      B.IsUnif W (IntermediateField.inclusion hle t)
def ASub : Prop := ∀ (l : ℕ) [Fact l.Prime] (K k X G : Type) [Field K] [Field k] [Field X] [Algebra K k] [Algebra k X]
    [Group G], IsAlgClosed k → (l : k) ≠ 0 → ∀ (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X), IsFiniteIndexCurveTower l d ρ →
  ∀ (J₀ JP : Finset X) (N P : Subgroup G), N = Sab d ρ (J₀ : Set X) → P ⊓ d.ker = N →
  (∀ g : G, (∀ x ∈ JP, ρ g x = x) → g ∈ P) →
  ∃ ρU : P →* RingAut (Urm k l ρ N), (∀ (g : P) (x : Urm k l ρ N), (ρU g x : X) = ρ g x) ∧
    IsUnramifiedCurveTower l (d.comp P.subtype) ρU ∧
    Nonempty (fx k ρU (Sab (d.comp P.subtype) ρU ∅) ≃ₐ[k] fx k ρ N)
def ALv : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, (FiniteIndexTowerPair.IsFiniteIndexTowerPair 𝒯) l → (∀ N, 𝒯.IsTowerPairLevel N → ∃ J : Finset 𝒯.T, N = Sab 𝒯.d 𝒯.ρ (J : Set 𝒯.T)) ∧
  (∀ J' : Finset 𝒯.T', ∃ N, 𝒯.IsTowerPairLevel N ∧ N.Normal ∧ N ≤ Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) ∧
  ∀ N N₁, 𝒯.IsTowerPairLevel N → 𝒯.IsTowerPairLevel N₁ → N₁.Normal → N₁ ≤ N → (FiniteIndexTowerPair.Gdl 𝒯) N → (FiniteIndexTowerPair.Gdl 𝒯) N₁
def AFx : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (F : Type) [Field F] [Algebra k F] (F₀ : Subfield F), B.IsFunField k F → ZarhinThetaJacobians.Kf (k := k) K F₀ →
  ∀ (M : Type) [AddCommGroup M] (r : AddCommGroup.primaryComponent (B.Pic k F) l →+ M),
  (∀ (d : k ≃ₐ[K] k) (s : B.ConstantPreservingAut₃ k F), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s →
    ∀ x y : AddCommGroup.primaryComponent (B.Pic k F) l, y.1 = B.Pic.push s x.1 → r y = r x) → r = 0
def AIn : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, (FiniteIndexTowerPair.IsFiniteIndexTowerPair 𝒯) l → ∀ N₁ N₂, 𝒯.IsTowerPairLevel N₁ → KSt k l 𝒯.ρ' N₁ N₂ → KSt k l 𝒯.ρ N₁ N₂
def ALe : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, (FiniteIndexTowerPair.IsFiniteIndexTowerPair 𝒯) l → ∀ N, 𝒯.IsTowerPairLevel N → (FiniteIndexTowerPair.Gdl 𝒯) N → (∃ e ψ, (FiniteIndexTowerPair.Srv 𝒯) p l N e ψ) ∧
    ∀ e ψ ψ', (FiniteIndexTowerPair.Srv 𝒯) p l N e ψ → (FiniteIndexTowerPair.Srv 𝒯) p l N e ψ' → ψ = ψ'
def FiniteIndexTowerProperty : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, (FiniteIndexTowerPair.IsFiniteIndexTowerPair 𝒯) l → (∃ N, 𝒯.IsTowerPairLevel N ∧ (FiniteIndexTowerPair.Gdl 𝒯) N) →
  ∃ (e : ℕ) (ψ : 𝒯.T' →+* 𝒯.T), (∀ c : k, ψ (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T c ^ p ^ e) ∧
    ∀ (g : 𝒯.Pg) (y : 𝒯.T'), 𝒯.ρ g (ψ y) = ψ (𝒯.ρ' g y)
def Tow (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X] [Algebra k X]
    [IsScalarTower k F X] (l : ℕ) (S : Set (B.HPlace k F)) : Prop :=
  IsGalois F X ∧ ∀ E : IntermediateField F X, FiniteDimensional F E →
    ∀ (f : E) (D : B.HDiv k E), f ≠ 0 → B.IsDivOf k E f D →
      (∀ W : B.HPlace k E, ¬ PadicSections.G.twOverSet k F S E W.1 → (l : ℤ) ∣ D W) → ∃ y : X, y ^ l = (f : X)
def ATow : Prop := ∀ (k F A : Type) [Field k] [Field F] [Field A] [Algebra k F] [Algebra F A] (l : ℕ)
    (S : Set (B.HPlace k F)), PadicSections.G.twBase k F A l →
  ∀ [Algebra k (FunctionFieldTower₃ k A F l S)] [IsScalarTower k F (FunctionFieldTower₃ k A F l S)], Tow k F (FunctionFieldTower₃ k A F l S) l S
def ACr : Prop := ∀ (l : ℕ) [Fact l.Prime] (K k F X G : Type) [Field K] [Field k] [Field F] [Field X]
    [Algebra K k] [Algebra k F] [Algebra F X] [Algebra k X] [IsScalarTower k F X] [Group G]
    (S : Set (B.HPlace k F)), IsAlgClosed k → B.IsFunField k F → Tow k F X l S →
  ∀ (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (J₀ : Finset X),
  (∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c)) →
  (∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F X x) = algebraMap F X x) →
  (∀ σ : RingAut X, (∀ x : F, σ (algebraMap F X x) = algebraMap F X x) → (∀ y ∈ J₀, σ y = y) →
    ∃ g : G, d g = 1 ∧ ρ g = σ) →
  (∀ J : Finset X, ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
    ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x) →
  IsFiniteIndexCurveTower l d ρ ∧ ∀ E : IntermediateField F X, FiniteDimensional F E → (∀ y ∈ J₀, y ∈ E) →
    ∃ J : Finset X, Nonempty (fx k ρ (Sab d ρ (J : Set X)) ≃ₐ[k] E)
def PiX {F : Type} [Field F] (X : Type) [Field X] [Algebra F X] (F₀ : Subfield F) : Subgroup (RingAut X) :=
  ⨅ x ∈ F₀, MulAction.stabilizer (RingAut X) (algebraMap F X x)
def LfX (K k : Type) {F : Type} (X : Type) [Field K] [Field k] [Field F] [Field X] [Algebra K k] [Algebra F X]
    [Algebra k X] (F₀ : Subfield F) : Prop :=
  ∀ d : k ≃ₐ[K] k, ∃ g ∈ PiX X F₀, ∀ c : k, g (algebraMap k X c) = algebraMap k X (d c)
def GaloisTowerPairTheorem : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' X X' : Type) [Field F] [Field F'] [Field X] [Field X']
    [Algebra k F] [Algebra k F'] [Algebra F X] [Algebra F' X'] [Algebra k X] [Algebra k X']
    [IsScalarTower k F X] [IsScalarTower k F' X'] (F₀ : Subfield F) (F₀' : Subfield F')
    (S' : Set (B.HPlace k F')), l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    B.IsFunField k F → B.IsFunField k F' → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
    LfX K k X F₀ → Tow k F X l ∅ → Tow k F' X' l S' → PadicSections.G.twHypS S' → MoS k F' S' →
  ∀ φ : PiX X F₀ →* PiX X' F₀',
    (∀ (g : PiX X F₀) (c c' : k), (g : RingAut X) (algebraMap k X c) = algebraMap k X c' →
      (φ g : RingAut X') (algebraMap k X' c) = algebraMap k X' c') →
    (∀ y : X', ∃ J : Finset X, ∀ g : PiX X F₀, (∀ x ∈ J, (g : RingAut X) x = x) → (φ g : RingAut X') y = y) →
    (∃ J : Finset X', ∀ σ : PiX X' F₀', (∀ x : F', (σ : RingAut X') (algebraMap F' X' x) = algebraMap F' X' x) →
      (∀ y ∈ J, (σ : RingAut X') y = y) →
      ∃ g : PiX X F₀, (∀ x : F, (g : RingAut X) (algebraMap F X x) = algebraMap F X x) ∧ φ g = σ) →
  ∃ (e : ℕ) (ψ : X' →+* X), (∀ c : k, ψ (algebraMap k X' c) = algebraMap k X c ^ p ^ e) ∧
    ∀ (g : PiX X F₀) (y : X'), (g : RingAut X) (ψ y) = ψ ((φ g : RingAut X') y)
def ALf : Prop := ∀ (K k F X : Type) [Field K] [Field k] [Algebra K k] [IsAlgClosure K k] [Field F]
    [Algebra k F] [Field X] [Algebra F X] [Algebra k X] [IsScalarTower k F X] [IsGalois F X]
    (F₀ : Subfield F), B.IsFunField k F → ZarhinThetaJacobians.Kf (k := k) K F₀ → LfX K k X F₀ →
  ∃ d : PiX X F₀ →* (k ≃ₐ[K] k),
    (∀ (g : PiX X F₀) (c : k), (g : RingAut X) (algebraMap k X c) = algebraMap k X (d g c)) ∧
    ∀ J : Finset X, ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : PiX X F₀, d g = σ ∧ ∀ x ∈ J, (g : RingAut X) x = x
def ALs : Prop := ∀ (l : ℕ) (K k F A : Type) [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F]
    [Field A] [Algebra F A] (F₀ : Subfield F) (S : Set (B.HPlace k F)), PadicSections.G.twBase k F A l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → KpS K F₀ S →
  ∀ [Algebra k (FunctionFieldTower₃ k A F l S)] [IsScalarTower k F (FunctionFieldTower₃ k A F l S)], LfX K k (FunctionFieldTower₃ k A F l S) F₀
def RmS (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
    (S : Set (B.HPlace k F)) : Prop :=
  ∀ V ∈ S, ∃ (W : B.HPlace k E) (γ : E ≃ₐ[F] E), W.1.comap (algebraMap F E) = V.1 ∧ γ ≠ 1 ∧
    ∀ a : E, γ a ∈ W.1 ↔ a ∈ W.1
def APd : Prop := ∀ (p l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime → l.Prime →
    l ≠ p → IsAlgClosed k → B.IsFunField k F → ∀ D : B.HDiv k F, B.HDiv.deg D = 0 →
  ∃ (D' : B.HDiv k F) (f : F), f ≠ 0 ∧ B.IsDivOf k F f (D - l • D')
def ARm : Prop := ∀ (p l : ℕ) (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X]
    [Algebra k X] [IsScalarTower k F X] [CharP k p] (S S'' : Set (B.HPlace k F)), p.Prime → l.Prime →
    l ≠ p → IsAlgClosed k → B.IsFunField k F → Tow k F X l S → S'' ⊆ S → PadicSections.G.twHypS S'' →
  ∀ J : Finset X, ∃ E : IntermediateField F X, FiniteDimensional F E ∧ IsGalois F E ∧ (∀ y ∈ J, y ∈ E) ∧
    B.IsFunField k E ∧ (∃ g : ℕ, B.IsGenus k E g ∧ 2 ≤ g) ∧ RmS k F E S''
def AMo : Prop := ∀ (p : ℕ) (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [IsGalois F E] [CharP k p] (S : Set (B.HPlace k F)), p.Prime →
    IsAlgClosed k → B.IsFunField k F → B.IsFunField k E → ∀ g : ℕ, B.IsGenus k E g → 2 ≤ g →
    S.Finite → RmS k F E S → MoS k F S → IsNonIsotrivial k E
end PadicSections.G.MvA3
