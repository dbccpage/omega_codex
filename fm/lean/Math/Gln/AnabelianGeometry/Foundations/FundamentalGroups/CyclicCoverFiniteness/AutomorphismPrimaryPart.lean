import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FinH FrattiniFrame

def PrimaryPartFiniteOrbitAut : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (T : Type) [Field T] (φ : RingAut T), (∀ x, ∃ r, 1 ≤ r ∧ (φ ^ r) x = x) →
    ∃ ψ : RingAut T, (∀ x, ∃ a : ℕ, (ψ ^ l ^ a) x = x) ∧
      ∀ (X : Finset T) (c : ℕ), ∃ j : ℕ, ∀ x ∈ X, ψ x = (φ ^ (1 + l ^ c * j)) x

def FrobeniusCommutingFiniteOrbits : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Q : ℕ) (ph : RingAut (twT C.k C.L C.A l S)), twHypS S → twFrob Q ph →
  ∀ (Th : RingAut (twT C.k C.L C.A l S)) (th : C.L ≃+* C.L) (si : C.k ≃+* C.k), (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) →
    (∀ a, th (algebraMap _ _ a) = algebraMap _ _ (si a)) → (∀ y : C.L, Th (ph (algebraMap _ _ y)) = ph (Th (algebraMap _ _ y))) →
    ∀ x, ∃ r, 1 ≤ r ∧ (Th ^ r) x = x

def InnerOnFiniteQuotient : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ m : ℕ, ∃ X : Finset C.L,
  ∀ (ω : RingAut (twT C.k C.L C.A l S)) (w : C.L ≃+* C.L), (∀ y, ω (algebraMap _ _ y) = algebraMap _ _ (w y)) → (∀ y ∈ X, w y = y) →
    ∃ d, ∀ s s', twIsConj ω s s' → (d * s * d⁻¹)⁻¹ * s' ∈ frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m

def InnerFrobeniusPowersDivisible : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Q : ℕ) (ph : RingAut (twT C.k C.L C.A l S)), twHypS S → twFrob Q ph →
    (∀ s s', twIsConj ph s s' → s⁻¹ * s' ∈ frattiniSeries₂ _ l 1) → ∀ e : ℕ, ∃ m : ℕ, ∀ j : ℕ,
    (∃ d, ∀ s s', twIsConj (ph ^ j) s s' → (d * s * d⁻¹)⁻¹ * s' ∈ frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) → l ^ e ∣ j

def ConstantsAutFrobeniusLimit : Prop :=
  ∀ (l p : ℕ), l.Prime → p.Prime → ∀ (k : Type) [Field k], Fin1.IsAlgClosureOfPrimeField p k → ∀ si : RingAut k, (∀ x, ∃ a : ℕ, (si ^ l ^ a) x = x) →
  ∀ M : ℕ, 1 ≤ M → (∀ (e : ℕ) (x : k), ∃ j : ℕ, l ^ e ∣ j ∧ (si ^ M) x = x ^ p ^ j) → si = 1

def TorsionClassFromCurveOf : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → FrattiniRigidityAnyCusps → TowerBasicProperties → PrimaryPartFiniteOrbitAut → FrobeniusCommutingFiniteOrbits → InnerOnFiniteQuotient → InnerFrobeniusPowersDivisible → ConstantsAutFrobeniusLimit → TorsionClassFromCurve

def RestrictToClosedSubgroup : Prop :=
  ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* G), Continuous π → ∀ W : Subgroup G, IsClosed (W : Set G) → W ≤ π.range →
  ∃ (E₁ : Type) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : IsTopologicalGroup E₁) (_ : CompactSpace E₁) (_ : T2Space E₁)
    (_ : TotallyDisconnectedSpace E₁) (π₁ : E₁ →* W) (ι : E₁ →* E) (b : π.ker ≃ₜ* π₁.ker),
    Continuous π₁ ∧ Function.Surjective π₁ ∧ Continuous ι ∧ Function.Injective ι ∧ (∀ e, π (ι e) = π₁ e) ∧
    (∀ e, π e ∈ W → e ∈ ι.range) ∧ (∀ x, ι (b x : E₁) = x) ∧ ∀ e x, b (MulAut.conjNormal (ι e) x) = MulAut.conjNormal e (b x)
def FinH.IsFixedPointFreeOrderDividingAut (l r : ℕ) {F : Type} [Group F] [TopologicalSpace F] (ta : F ≃ₜ* F) : Prop :=
  (∀ x, (⇑ta)^[l] x = x) ∧ (∀ x, ta x = x → x = 1) ∧ ∃ T : Finset F, T.card ≤ r ∧
    ∀ f : F, (∀ x, (fun y => f * ta y * f⁻¹)^[l] x = x) → ∃ t ∈ T, ∃ d, f = d * t * (ta d)⁻¹
def CentraliserIsSection : Prop :=
  ∀ (l r : ℕ) (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* G), Continuous π → (∀ z : π.ker, (∀ y, z * y = y * z) → z = 1) →
  ∀ ta : π.ker ≃ₜ* π.ker, FinH.IsFixedPointFreeOrderDividingAut l r ta → ∀ W : Subgroup G, IsOpen (W : Set G) → W ≤ π.range → (∀ g ∈ W, MatchesOuterAction π π ta g) →
  ∃ (W' : Subgroup G) (s : W' →* E), W' ≤ W ∧ IsOpen (W' : Set G) ∧ W'.relIndex W ≤ r ∧ Continuous s ∧ (∀ g, π (s g) = g) ∧
    ∀ e, π e ∈ W → ((∀ x, ta (MulAut.conjNormal e x) = MulAut.conjNormal e (ta x)) ↔ ∃ g, s g = e)
def FinH.IsLiftAdjoinedExtension (l : ℕ) {G E E' : Type} [Group G] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] (π : E →* G)
    (W : Subgroup G) (ga : π.ker ≃ₜ* π.ker) (π' : E' →* G) (j : π.ker →* π'.ker) (t : π'.ker) : Prop :=
  Continuous j ∧ Function.Injective j ∧ j.range.Normal ∧ j.range.index = l ∧ t ∉ j.range ∧ (∀ x, t * j x * t⁻¹ = j (ga x)) ∧
  (∀ z : π'.ker, ∃ (x : π.ker) (a : ℕ), z = j x * t ^ a) ∧ (∀ z : π'.ker, (∀ x, z * j x = j x * z) → z = 1) ∧
  (∀ e', π' e' ∈ W) ∧ ∀ e, π e ∈ W → ∃ e', π' e' = π e ∧ ∀ x, j (MulAut.conjNormal e x) = MulAut.conjNormal e' (j x)
def LiftAdjoinedExtensionStatement : Prop :=
  ∀ l : ℕ, l.Prime → ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* G), Continuous π →
    (∀ z : π.ker, (∀ y, z * y = y * z) → z = 1) → ∀ W : Subgroup G, IsClosed (W : Set G) → W ≤ π.range →
  ∀ ga : π.ker ≃ₜ* π.ker, (∀ g ∈ W, MatchesOuterAction π π ga g) → (∃ f, ∀ x, (⇑ga)^[l] x = f * x * f⁻¹) → (¬ ∃ f, ∀ x, ga x = f * x * f⁻¹) →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (π' : E' →* G) (j : π.ker →* π'.ker) (t : π'.ker), Continuous π' ∧ FinH.IsLiftAdjoinedExtension l π W ga π' j t
def LevelModKernelCentraliser : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (V₀ : FramedCuspidalLevel C n Qm G), (∀ z : V₀.π.ker, (∀ y, z * y = y * z) → z = 1) →
  ∃ (G' : Type) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G') (_ : T2Space G') (V : FramedCuspidalLevel C n Qm G')
    (q : V₀.E →* V.E) (b : V₀.π.ker ≃ₜ* V.π.ker), Continuous q ∧ (∀ x, (b x : V.E) = q x) ∧ (∀ i, V.c i = b (V₀.c i)) ∧
    (∀ x, V.nu (b x) = V₀.nu x) ∧ ∀ e, (∀ x ∈ V₀.π.ker, e * x = x * e) → q e = 1
def PullbackFromClosedSubgroup : Prop :=
  ∀ (G E D : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group D] [TopologicalSpace D] [T2Space D] (p : E →* D), Continuous p → Function.Surjective p →
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ σ : H →* D, Continuous σ →
  ∃ (E₁ : Type) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : IsTopologicalGroup E₁) (_ : CompactSpace E₁) (_ : T2Space E₁)
    (_ : TotallyDisconnectedSpace E₁) (π₁ : E₁ →* G) (κ : E₁ →* E) (b : p.ker ≃ₜ* π₁.ker), Continuous π₁ ∧ π₁.range = H ∧
    (∀ x, κ (b x : E₁) = x) ∧ (∀ e x, b (MulAut.conjNormal (κ e) x) = MulAut.conjNormal e (b x)) ∧
    (∀ e (h : H), π₁ e = h → p (κ e) = σ h) ∧ ∀ (h : H) e, p e = σ h → ∃ e₁, π₁ e₁ = h ∧ κ e₁ = e
def FinH.InnerPowerNormVanishes (l : ℕ) {n : ℕ} {F : Type} [Group F] [TopologicalSpace F] (c : Fin n → F) (be : F ≃ₜ* F) : Prop :=
  (∃ f, ∀ x, (⇑be)^[l] x = f * x * f⁻¹) ∧ ∀ χ : F →* Multiplicative (ZMod (l ^ 2)), IsOpen (χ.ker : Set F) →
    (∀ i, χ (c i) = 1) → ∀ x, ∏ i ∈ Finset.range l, χ ((⇑be)^[i] x) = 1
def AutomorphismPrimaryPartStatement : Prop :=
  ∀ (l n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] (c : Fin n → F),
    (⨅ m, frattiniSeries₂ F l m) = ⊥ → ∀ ga : F ≃ₜ* F, (∀ m, ∃ be, FinH.InnerPowerNormVanishes l c be ∧ ∀ x, (ga x)⁻¹ * be x ∈ frattiniSeries₂ F l m) → FinH.InnerPowerNormVanishes l c ga

end PadicSections.G
