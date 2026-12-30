import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.GraphSystems

namespace AbsoluteGrothendieck.LeglessGraphSystems
open AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def IsInvariantNormalWithLGroupQuotient (l : ℕ) (φ : MulAut F) (B A M : OpenSubgroup F) : Prop := Lam l B A M ∧ PreservesSubgroup φ M
def Big (p b : ℕ) (φ : MulAut F) (B N A : OpenSubgroup F) (T : Finset F) : Prop := ∀ t ∈ T, ∀ m ∈ B, ∃ i : ℕ,
  (m * t * m⁻¹) ^ i ∈ N ∧ ((m * t * m⁻¹) ^ i) ^ p ^ b ∉ A ∧
    (φ ^ p ^ b) ((m * t * m⁻¹) ^ i) * ((m * t * m⁻¹) ^ i)⁻¹ ∉ A
structure InvariantOpenTriple (p : ℕ) (φ : MulAut F) (B N A : OpenSubgroup F) : Prop where
  nB : Nle N B
  aB : Nle A B
  aN : A ≤ N
  pp : HasPrimePowerIndex p A B
  ab : Abq N A
  kB : PreservesSubgroup φ B
  kN : PreservesSubgroup φ N
  kA : PreservesSubgroup φ A
variable {S : Sys F 0} (a : Act S)
def Large (p c e : ℕ) (σ : a.E) (N A : OpenSubgroup F) (γ : a.E) : Prop :=
  ∃ y ∈ N, (γ = a.ι y ∧ y ^ p ^ e ∉ A) ∨ γ = a.ι y * σ ^ p ^ c
def Cv (A M : OpenSubgroup F) (γ : a.E) (v : (S.X M).V) : Subgroup F :=
  CmA ((S.X M).K v ⊓ A) (a.κ γ) ⊔ (M : Subgroup F)
end

variable (p : ℕ) [Fact p.Prime]

def InvariantOpenTripleExists : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F) (φ : MulAut F) (B : OpenSubgroup F)
    (T : Finset F), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → IsTopologicallyUnipotentAut p φ → (∀ t ∈ T, t ∈ B ∧ ¬ MemProPResidual p (B : Subgroup F) t) →
    (∀ U : OpenSubgroup F, Nle U B → HasPrimePowerIndex p U B → ∀ t ∈ T, ∀ m ∈ B, ∀ i : ℕ, (m * t * m⁻¹) ^ i ∈ U →
      Sig p φ U ((m * t * m⁻¹) ^ i)) →
    ∃ (j : ℕ) (N : OpenSubgroup F), ∀ b : ℕ, ∃ A : OpenSubgroup F, InvariantOpenTriple p (φ ^ p ^ j) B N A ∧
      Big p b (φ ^ p ^ j) B N A T ∧ ∀ y ∈ N, y ∉ A → ∃ N1 : OpenSubgroup F, A ≤ N1 ∧ N1 ≤ N ∧
        y ∉ N1 ∧ Cyq N N1 ∧ Out B N N1 T
def Z_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (N N1 : OpenSubgroup F), l ≠ p → 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → Nle N1 N → HasPrimePowerIndex p N1 N → Cyq N N1 →
    ∃ N' : OpenSubgroup F, Fpf l N N1 N' ∧ Tight ((N : Subgroup F).index * (2 * g - 2)) N N1 N'
omit [Fact p.Prime] in
def Comm_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (N A M : OpenSubgroup F), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → Nle A N → Lam l N A M →
    ∃ M' : OpenSubgroup F, Lam l N A M' ∧ M' ≤ M ∧ ∀ c ∈ A, ∀ d ∈ A, c * d * c⁻¹ * d⁻¹ ∈ M' →
      (∃ i : ℤ, (d ^ i)⁻¹ * c ∈ M) ∨ ∃ i : ℤ, (c ^ i)⁻¹ * d ∈ M
omit [Fact p.Prime] in
def CentraliserTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (N A M0 : OpenSubgroup F), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → Nle A N → Lam l N A M0 →
    ∃ M : OpenSubgroup F, Lam l N A M ∧ M ≤ M0 ∧
      ∀ y ∈ N, ∀ k ∈ A, ∀ z ∈ A, k ∉ M0 → k * y * k⁻¹ * y⁻¹ ∈ M → k * z * k⁻¹ * z⁻¹ ∈ M → z * y * z⁻¹ * y⁻¹ ∈ M0
omit [Fact p.Prime] in
def Chr_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (N0 N A : OpenSubgroup F) (s : F) (i : ℕ), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → N ≤ N0 → Nle A N →
    s ∈ SubgroupNormaliser (N0 : Subgroup F) → s ∉ N0 → s ^ l ∈ N0 → 0 < i →
    ∃ M : OpenSubgroup F, Lam l N A M ∧ ∀ u ∈ N0, (u * s) ^ i ∉ M
def FormStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (A : OpenSubgroup F) (Φ : Subgroup (MulAut F)), l ≠ p → 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) →
    (∀ φ ∈ Φ, Continuous φ ∧ PreservesSubgroup φ A) → (∀ φ ∈ Φ, ∀ M : OpenSubgroup F, M ≤ A → ∃ j : ℕ, ∃ y ∈ A, ∀ f ∈ A,
      (φ ^ p ^ j) f * (y * f * y⁻¹)⁻¹ ∈ M) →
    ∀ (s : ℕ) (C : Fin s → Subgroup F) (M0 : OpenSubgroup F), (∀ i : Fin s, C i ≤ A ∧ IsClosed (C i : Set F)) →
      Nle M0 A → HasPrimePowerIndex l M0 A → (∀ i : Fin s, ¬ ∃ z ∈ A, C i ≤ Subgroup.zpowers z ⊔ (M0 : Subgroup F)) →
      ∃ (M : OpenSubgroup F) (c : F), Nle M A ∧ HasPrimePowerIndex l M A ∧ M ≤ M0 ∧ (∀ φ ∈ Φ, PreservesSubgroup φ M) ∧ c ∈ A ∧ c ∉ M ∧
        c ^ l ∈ M ∧ (∀ f ∈ A, f * c * f⁻¹ * c⁻¹ ∈ M) ∧ (∀ φ ∈ Φ, φ c * c⁻¹ ∈ M) ∧
        ∀ i : Fin s, c ∈ C i ⊔ (M : Subgroup F)
def Core_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (φ : MulAut F) (N B A M : OpenSubgroup F),
    IsTopologicallyUnipotentAut p φ → PreservesSubgroup φ B → PreservesSubgroup φ A → Nle A B → Lam l N A M → A ≤ N → ∃ M' : OpenSubgroup F, IsInvariantNormalWithLGroupQuotient l φ B A M' ∧ M' ≤ M
def Ult_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (φ : MulAut F) (B A M0 : OpenSubgroup F) (I : Type) [Finite I] (C : I → OpenSubgroup F → Subgroup F), l ≠ p →
    2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → IsTopologicallyUnipotentAut p φ → PreservesSubgroup φ B → PreservesSubgroup φ A → Nle A B → HasPrimePowerIndex p A B → IsInvariantNormalWithLGroupQuotient l φ B A M0 →
    (∀ (i : I) (M : OpenSubgroup F), IsInvariantNormalWithLGroupQuotient l φ B A M → M ≤ M0 → C i M ≤ A ∧
      ¬ ∃ z ∈ A, C i M ≤ Subgroup.zpowers z ⊔ (M0 : Subgroup F)) →
    ∃ (M1 : OpenSubgroup F) (c : F), IsInvariantNormalWithLGroupQuotient l φ B A M1 ∧ M1 ≤ M0 ∧ c ∈ A ∧ c ∉ M1 ∧ c ^ l ∈ M1 ∧
      (∀ f ∈ B, f * c * f⁻¹ * c⁻¹ ∈ M1) ∧ φ c * c⁻¹ ∈ M1 ∧
      ∀ i : I, ∃ M : OpenSubgroup F, IsInvariantNormalWithLGroupQuotient l φ B A M ∧ M ≤ M1 ∧ c ∈ C i M ⊔ (M1 : Subgroup F)
def Cnt_Cut : Prop := ∀ (H : Type) [Group H] (V : Type) [Fintype V] [MulAction H V] (N A : Subgroup H) [N.Normal]
    (σ : H) (c j : ℕ) (φ : V → ℤ), A ≤ N → Subgroup.zpowers σ ⊔ N = ⊤ → (∀ v : V, σ ^ p ^ j • v = v) →
    (∀ (h : H) (v : V), φ (h • v) = φ v) → (∀ v : V, ∀ y ∈ N, y • v = v → y ∈ A) →
    (∀ v : V, ∀ y ∈ N, (y * σ ^ p ^ c) • v ≠ v) → ((A.relIndex N * p ^ (c + 1) : ℕ) : ℤ) ∣ ∑ v : V, φ v
def PrimeToLPowerHasPPowerOrder : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (S : Sys F 0) (a : Act S) (σ : a.E)
    (B A M : OpenSubgroup F) (y : F) (i b : ℕ), a.Ok → a.Small p σ → PreservesSubgroup (a.κ σ) B → PreservesSubgroup (a.κ σ) A → Nle A B →
    HasPrimePowerIndex p A B → IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M → y ∈ B → (M : Subgroup F).relIndex A ∣ l ^ b →
    (∃ j : ℕ, ∃ m ∈ A, a.Tr B M ((a.ι m)⁻¹ * (a.ι y * σ ^ i) ^ p ^ j)) ∧
    ∃ j : ℕ, a.Tr B M (((a.ι y * σ ^ i) ^ l ^ b) ^ p ^ j)
def Lift_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (S : Sys F 0) (a : Act S)
    (A M : OpenSubgroup F) (γ0 : a.E) (n j e : ℕ), l ≠ p → (S.X M).IsAdmissibleLevelGraph p (nil F) g → a.Ok → DartStabiliserCyclic S → Nle M A →
    HasPrimePowerIndex l M A → PreservesSubgroup (a.κ γ0) A → PreservesSubgroup (a.κ γ0) M → a.Tr A M ((γ0 ^ n) ^ p ^ j) → ¬ p ^ (e + 1) ∣ l - 1 →
    (∀ v : (S.X M).V, (∃ m ∈ A, a.ev M γ0 v = (S.X M).av m v) →
      ∃ m ∈ A, a.ev M (γ0 ^ n) ((S.X M).av m v) = (S.X M).av m v) ∧
    ∀ v v' : (S.X M).V, a.JoinedByInvariantDarts M A γ0 v' v → ∀ m ∈ A, a.ev M (γ0 ^ n) ((S.X M).av m v) = (S.X M).av m v →
      ∃ m' ∈ A, a.ev M (γ0 ^ n) ((S.X M).av m' v') = (S.X M).av m' v' ∧
        Cv a A M ((γ0 ^ n) ^ p ^ e) ((S.X M).av m v) = Cv a A M ((γ0 ^ n) ^ p ^ e) ((S.X M).av m' v')
def CommutatorGroupsNotCyclic : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (S : Sys F 0) (a : Act S) (σ : a.E)
    (B N A : OpenSubgroup F) (T : Finset F) (c e : ℕ) (w : (S.X A).V) (γ0 : a.E), l ≠ p → S.Cmp p (nil F) g →
    a.Ok → a.Small p σ → Nonempty (S.X A).Dt → InvariantOpenTriple p (a.κ σ) B N A → (∀ t ∈ T, t ∈ B) → ConjugatesFixDarts S B A T →
    Big p (c + e) (a.κ σ) B N A T → ¬ p ^ (e + 1) ∣ l - 1 → ¬ CenAll S l N A w → Large a p c e σ N A γ0 →
    ∃ M0 : OpenSubgroup F, IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M0 ∧ ∀ M : OpenSubgroup F, IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M → M ≤ M0 →
      ∀ (b : ℕ) (v : (S.X M).V), (M : Subgroup F).relIndex A ∣ l ^ b → S.ov M A v w → a.ev M (γ0 ^ l ^ b) v = v →
        ¬ ∃ z ∈ A, Cv a A M ((γ0 ^ l ^ b) ^ p ^ e) v ≤ Subgroup.zpowers z ⊔ (M0 : Subgroup F)
def VertexKernelFourthProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F) (S : Sys F 0)
    (a : Act S) (σ : a.E) (B N A : OpenSubgroup F) (T : Finset F) (c e : ℕ), l ≠ p → 2 ≤ g →
    ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → S.Cmp p (nil F) g → a.Ok → a.Small p σ → Nonempty (S.X A).Dt → DartStabiliserCyclic S → a.Ret p →
    a.PrimeOrderElementCount p g → InvariantOpenTriple p (a.κ σ) B N A → (∀ t ∈ T, t ∈ B) → ConjugatesFixDarts S B A T → Stab S B A T →
    Big p (c + e) (a.κ σ) B N A T → ¬ p ^ (e + 1) ∣ l - 1 →
    ¬ p ^ (c + 1) ∣ (l - 1) * ((N : Subgroup F).index * (2 * g - 2)) → ∃ w : (S.X A).V, CenAll S l N A w
def VertexKernelSecondStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F)
    (S : Sys F 0) (N A : OpenSubgroup F), l ≠ p → 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → S.Cmp p (nil F) g →
    (∀ U : OpenSubgroup F, Nonempty (S.X U).Dt) →
    Nle A N → HasPrimePowerIndex p A N → Abq N A → (∀ y ∈ N, y ∉ A → ∃ N1 : OpenSubgroup F, A ≤ N1 ∧ N1 ≤ N ∧ y ∉ N1 ∧
      Cyq N N1 ∧ DartsAndLegsFixed S (nil F) N A N1) → ∀ w : (S.X A).V, CenAll S l N A w → Triv S l N A w
def VertexKernelThirdStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ)
    (S : Sys F 0) (N A : OpenSubgroup F), l ≠ p → S.Cmp p (nil F) g → Nle A N → HasPrimePowerIndex p A N →
    DartsAndLegsFixed S (nil F) N A A → (∀ w : (S.X A).V, CenAll S l N A w → Triv S l N A w) →
    (∃ w : (S.X A).V, CenAll S l N A w) → ∀ w : (S.X A).V, Triv S l N A w

end
end AbsoluteGrothendieck.LeglessGraphSystems
