import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FiniteGraphSystems

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

def CommutatorWithElement {Q : Type} [Group Q] (K : Subgroup Q) (y : Q) : Subgroup Q :=
  Subgroup.closure {c : Q | ∃ k ∈ K, c = k * y * k⁻¹ * y⁻¹}

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def HasPrimePowerIndex (l : ℕ) (U N : OpenSubgroup F) : Prop := ∃ a : ℕ, (U : Subgroup F).relIndex N = l ^ a
def Lam (l : ℕ) (N A M : OpenSubgroup F) : Prop := Nle M N ∧ M ≤ A ∧ HasPrimePowerIndex l M A
def Abq (N A : OpenSubgroup F) : Prop := ∀ s ∈ N, ∀ t ∈ N, s * t * s⁻¹ * t⁻¹ ∈ A
def Cyq (N N1 : OpenSubgroup F) : Prop := ∃ c : F, Subgroup.zpowers c ⊔ (N1 : Subgroup F) = (N : Subgroup F)
def Out (N0 N N1 : OpenSubgroup F) (T : Finset F) : Prop :=
  ∀ t ∈ T, ∀ m ∈ N0, ∃ i : ℕ, (m * t * m⁻¹) ^ i ∈ N ∧ (m * t * m⁻¹) ^ i ∉ N1
def Fpf (l : ℕ) (N N1 N' : OpenSubgroup F) : Prop := Lam l N N1 N' ∧ Abq N1 N' ∧
  ∀ y ∈ N, y ∉ N1 → ∀ s ∈ N1, y * s * y⁻¹ * s⁻¹ ∈ N' → s ∈ N'
def Tight (r : ℕ) (N N1 N' : OpenSubgroup F) : Prop := ∀ (W : Type) [Fintype W] (D : W → Subgroup F) (d : W → ℕ),
  (∀ w : W, D w ≤ N ∧ ¬ D w ≤ N1 ∧ 0 < d w ∧
    ∃ s : Fin (d w + 1) → F, Subgroup.closure (Set.range s) ⊔ (N' : Subgroup F) = D w) → ∑ w : W, d w ≤ r →
  (∀ B : Subgroup F, (N' : Subgroup F) ≤ B → (N : Subgroup F) ≤ SubgroupNormaliser B → (∀ w : W, D w ⊓ N1 ≤ B) →
    (N1 : Subgroup F) ≤ B) → ∀ w : W, ¬ D w ⊓ N1 ≤ N'
variable {n : ℕ} (S : Sys F n)
def DartsAndLegsFixed (x : Fin n → F) (N A N1 : OpenSubgroup F) : Prop :=
  (∀ a : (S.X A).Dt, ∃ s ∈ N, s ∉ N1 ∧ (S.X A).ad s a = a) ∧ ∀ (j : Fin n) (f : F), ∃ s ∈ N, s ∉ N1 ∧ InC (x j) f s
def Cen (N M : OpenSubgroup F) (v : (S.X M).V) (y : F) : Prop :=
  (S.X M).av y v = v ∧ ∀ k ∈ (S.X M).K v, k ∈ N → k * y * k⁻¹ * y⁻¹ ∈ M
def CenAll (l : ℕ) (N A : OpenSubgroup F) (w : (S.X A).V) : Prop := ∀ M : OpenSubgroup F, Lam l N A M →
  ∃ v : (S.X M).V, S.ov M A v w ∧ ∃ y ∈ N, y ∉ A ∧ Cen S N M v y
def Triv (l : ℕ) (N A : OpenSubgroup F) (w : (S.X A).V) : Prop := ∀ M : OpenSubgroup F, Lam l N A M →
  ∀ v : (S.X M).V, S.ov M A v w → ∀ k ∈ (S.X M).K v, k ∈ N → k ∈ M
end

variable (p : ℕ) [Fact p.Prime]

def CoprimeAction : Prop := ∀ (Q : Type) [Group Q] [Finite Q] (R K1 K2 : Subgroup Q) (y : Q) (a : ℕ), y ^ p ^ a = 1 →
  y ∈ R → K1 ≤ R → K2 ≤ R → (∀ s ∈ R, ∀ t ∈ R, s * t * s⁻¹ * t⁻¹ ∈ K1 ⊓ K2) → Nat.Coprime p (Nat.card K1) →
  Nat.Coprime p (Nat.card K2) → CommutatorWithElement K1 y = CommutatorWithElement K2 y
def Lift_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F) (N2 N1 H : OpenSubgroup F)
    (X : LevelGraphWithLegs (N2 : Subgroup F) n) (y : F) (a : ℕ), X.IsAdmissibleLevelGraph p x g → Nle N2 H → Nle N1 H → N2 ≤ N1 →
    Nat.Coprime p ((N2 : Subgroup F).relIndex N1) → y ∈ H → y ^ p ^ a ∈ N2 →
    (∀ v : X.V, (∃ m ∈ N1, X.av y v = X.av m v) → ∃ m ∈ N1, X.av y (X.av m v) = X.av m v) ∧
    ∀ (A : F → Prop) (v v' : X.V), A y → X.JoinedByStableDarts N1 A v v' ∨ X.JoinedByStableDarts N1 A v' v → ∀ m ∈ N1,
      X.av y (X.av m v) = X.av m v → ∃ m' ∈ N1, X.av y (X.av m' v') = X.av m' v' ∧
        CommutatorWithElement (X.K (X.av m v) ⊓ H) y ⊔ (N2 : Subgroup F) = CommutatorWithElement (X.K (X.av m' v') ⊓ H) y ⊔ (N2 : Subgroup F)
def Leg_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (N0 : OpenSubgroup F),
    1 ≤ n → 3 ≤ 2 * g + n → ProfiniteSurfaceGroupLocal.PreAll α β x → ∃ T : Finset F, (∀ t ∈ T, t ∈ N0 ∧ ¬ MemProPResidual p (N0 : Subgroup F) t) ∧
      ∀ (j : Fin n) (f : F), ∃ t ∈ T, ∃ m ∈ N0, InC (x j) f (m * t * m⁻¹)
def CharacterKernelSetup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) (e : Fin (r + 1) → F) (N0 : OpenSubgroup F) (T : Finset F),
    ProfiniteSurfaceGroupLocal.FreeAll e → (∀ t ∈ T, t ∈ N0 ∧ ¬ MemProPResidual p (N0 : Subgroup F) t) → ∃ N A : OpenSubgroup F, Nle N N0 ∧ Nle A N0 ∧
      A ≤ N ∧ HasPrimePowerIndex p A N0 ∧ Abq N A ∧ Out N0 N A T ∧ ∀ y ∈ N, y ∉ A → ∃ N1 : OpenSubgroup F, A ≤ N1 ∧ N1 ≤ N ∧
        y ∉ N1 ∧ Cyq N N1 ∧ Out N0 N N1 T
def Z_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) (e : Fin (r + 1) → F)
    (N N1 : OpenSubgroup F), l ≠ p → ProfiniteSurfaceGroupLocal.FreeAll e → Nle N1 N → HasPrimePowerIndex p N1 N → Cyq N N1 →
    ∃ N' : OpenSubgroup F, Fpf l N N1 N' ∧ Tight ((N : Subgroup F).index * r) N N1 N'
omit [Fact p.Prime] in
def CentraliserTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) (e : Fin (r + 1) → F)
    (N A M0 : OpenSubgroup F), ProfiniteSurfaceGroupLocal.FreeAll e → Nle A N → Lam l N A M0 → ∃ M : OpenSubgroup F, Lam l N A M ∧ M ≤ M0 ∧
      ∀ y ∈ N, ∀ k ∈ A, ∀ z ∈ A, k ∉ M0 → k * y * k⁻¹ * y⁻¹ ∈ M → k * z * k⁻¹ * z⁻¹ ∈ M → z * y * z⁻¹ * y⁻¹ ∈ M0
omit [Fact p.Prime] in
def Chr_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) (e : Fin (r + 1) → F)
    (N0 N A : OpenSubgroup F) (s : F) (i : ℕ), ProfiniteSurfaceGroupLocal.FreeAll e → N ≤ N0 → Nle A N → s ∈ SubgroupNormaliser (N0 : Subgroup F) →
    s ∉ N0 → s ^ l ∈ N0 → 0 < i → ∃ M : OpenSubgroup F, Lam l N A M ∧ ∀ u ∈ N0, (u * s) ^ i ∉ M
def CommonVertexKernelTrivial : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F) (S : Sys F n)
    (N A N1 N' M : OpenSubgroup F) (w : (S.X A).V) (v : (S.X M).V) (y : F), l ≠ p → S.Cmp p x g → Nle A N →
    Nle N1 N → A ≤ N1 → HasPrimePowerIndex p A N → Cyq N N1 → DartsAndLegsFixed S x N A N1 → Fpf l N N1 N' → Lam l N A M → M ≤ N' →
    S.ov M A v w → y ∈ N → y ∉ N1 → Cen S N M v y →
    ∀ (v' : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 v' u → ∀ k ∈ (S.X N').K v', k ∈ N → k ∈ N'
def VertexGroupsMeetQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F) (S : Sys F n)
    (N A N1 N' : OpenSubgroup F), l ≠ p → 1 ≤ n → S.Cmp p x g → Nle A N →
    Nle N1 N → A ≤ N1 → HasPrimePowerIndex p A N → Cyq N N1 → DartsAndLegsFixed S x N A N1 → Fpf l N N1 N' →
    Tight ((N : Subgroup F).index * (2 * g + n - 2)) N N1 N' →
    (∀ (v' : (S.X N').V) (u : (S.X N1).V), S.ov N' N1 v' u → ∀ k ∈ (S.X N').K v', k ∈ N → k ∈ N') →
    ∀ v' : (S.X N').V, ∃ d ∈ (S.X N').VertexStabiliser v', d ∈ N1 ∧ d ∉ N'
def VertexKernelSecondStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (S : Sys F n) (N A : OpenSubgroup F), l ≠ p → 1 ≤ n → 3 ≤ 2 * g + n → ProfiniteSurfaceGroupLocal.PreAll α β x → S.Cmp p x g →
    Nle A N → HasPrimePowerIndex p A N → Abq N A → (∀ y ∈ N, y ∉ A → ∃ N1 : OpenSubgroup F, A ≤ N1 ∧ N1 ≤ N ∧ y ∉ N1 ∧
      Cyq N N1 ∧ DartsAndLegsFixed S x N A N1) → ∀ w : (S.X A).V, CenAll S l N A w → Triv S l N A w
def VertexKernelThirdStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F)
    (S : Sys F n) (N A : OpenSubgroup F), l ≠ p → 1 ≤ n → S.Cmp p x g → Nle A N → HasPrimePowerIndex p A N → DartsAndLegsFixed S x N A A →
    (∀ w : (S.X A).V, CenAll S l N A w → Triv S l N A w) → ∀ w : (S.X A).V, Triv S l N A w

end
end AbsoluteGrothendieck.VertexKernelTriviality
