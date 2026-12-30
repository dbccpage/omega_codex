import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.LeglessGraphSystems
open AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def PreservesSubgroup (φ : MulAut F) (N : Subgroup F) : Prop := ∀ f : F, φ f ∈ N ↔ f ∈ N
def CmA (K : Subgroup F) (φ : MulAut F) : Subgroup F := Subgroup.closure {c : F | ∃ k ∈ K, c = k * (φ k)⁻¹}
def IsTopologicallyUnipotentAut (p : ℕ) (φ : MulAut F) : Prop :=
  Continuous φ ∧ ∀ N : OpenSubgroup F, ∃ j : ℕ, ∀ f : F, (φ ^ p ^ j) f * f⁻¹ ∈ N
def Sig (p : ℕ) [Fact p.Prime] (φ : MulAut F) (U : Subgroup F) (s : F) : Prop :=
  ∃ (i : ℕ) (u : ℤ_[p]), 0 < i ∧ (∀ j : ℕ, 0 < j → u ^ j ≠ 1) ∧ PreservesSubgroup (φ ^ i) U ∧
    ∀ (k : ℕ) (ψ : U →* Multiplicative (ZMod (p ^ k))), IsLocallyConstant ψ → ∀ c c' : U, (c : F) = s →
      (c' : F) = (φ ^ i) s → ψ c' = ψ c ^ (PadicInt.toZModPow k u).val

structure Act (S : Sys F 0) where
  E : Type
  [gE : Group E]
  κ : E →* MulAut F
  ι : F →* E
  ev : ∀ N : OpenSubgroup F, E → (S.X N).V → (S.X N).V
  ed : ∀ N : OpenSubgroup F, E → (S.X N).Dt → (S.X N).Dt
attribute [instance] Act.gE

namespace Act
variable {S : Sys F 0} (a : Act S)
def Tr (B M : OpenSubgroup F) (e : a.E) : Prop := PreservesSubgroup (a.κ e) M ∧ (∀ v : (S.X M).V, a.ev M e v = v) ∧
  (∀ d : (S.X M).Dt, a.ed M e d = d) ∧ ∀ f ∈ B, a.κ e f * f⁻¹ ∈ M
def JoinedByInvariantDarts (M A : OpenSubgroup F) (e : a.E) (v v' : (S.X M).V) : Prop := Relation.ReflTransGen
  (fun u u' : (S.X M).V => ∃ d : (S.X M).Dt, (S.X M).src d = u ∧ (S.X M).tgt d = u' ∧
    ∃ m ∈ A, a.ed M e d = (S.X M).ad m d) v v'
structure Ok : Prop where
  cont : ∀ e : a.E, Continuous (a.κ e)
  inn : ∀ f y : F, a.κ (a.ι f) y = f * y * f⁻¹
  eqv : ∀ (e : a.E) (f : F), a.ι (a.κ e f) = e * a.ι f * e⁻¹
  ev_mul : ∀ (N : OpenSubgroup F) (e e' : a.E), PreservesSubgroup (a.κ e) N → PreservesSubgroup (a.κ e') N → ∀ v : (S.X N).V,
    a.ev N (e * e') v = a.ev N e (a.ev N e' v)
  dartAction_mul : ∀ (N : OpenSubgroup F) (e e' : a.E), PreservesSubgroup (a.κ e) N → PreservesSubgroup (a.κ e') N → ∀ d : (S.X N).Dt,
    a.ed N (e * e') d = a.ed N e (a.ed N e' d)
  ev_ι : ∀ (N : OpenSubgroup F), ∀ f ∈ SubgroupNormaliser (N : Subgroup F), ∀ v : (S.X N).V, a.ev N (a.ι f) v = (S.X N).av f v
  dartAction_inner : ∀ (N : OpenSubgroup F), ∀ f ∈ SubgroupNormaliser (N : Subgroup F), ∀ d : (S.X N).Dt, a.ed N (a.ι f) d = (S.X N).ad f d
  gr : ∀ (N : OpenSubgroup F) (e : a.E), PreservesSubgroup (a.κ e) N → ∀ d : (S.X N).Dt,
    a.ed N e ((S.X N).rev d) = (S.X N).rev (a.ed N e d) ∧ a.ev N e ((S.X N).tgt d) = (S.X N).tgt (a.ed N e d)
  kk : ∀ (N : OpenSubgroup F) (e : a.E), PreservesSubgroup (a.κ e) N → ∀ v : (S.X N).V, ∀ k ∈ (S.X N).K v,
    a.κ e k ∈ (S.X N).K (a.ev N e v)
  ov : ∀ (N2 N1 : OpenSubgroup F) (e : a.E), Nle N2 N1 → PreservesSubgroup (a.κ e) N2 → PreservesSubgroup (a.κ e) N1 →
    ∀ (v : (S.X N2).V) (w : (S.X N1).V), S.ov N2 N1 v w → S.ov N2 N1 (a.ev N2 e v) (a.ev N1 e w)
def Small (p : ℕ) (σ : a.E) : Prop := ∀ N : OpenSubgroup F, ∃ j : ℕ, a.Tr ⊤ N (σ ^ p ^ j)
def Ret (p : ℕ) : Prop := ∀ (M A : OpenSubgroup F) (e : a.E) (v : (S.X M).V), Nle M A → PreservesSubgroup (a.κ e) M →
  PreservesSubgroup (a.κ e) A → (∃ j : ℕ, ∀ d : (S.X M).Dt, ∃ m ∈ A, a.ed M (e ^ p ^ j) d = (S.X M).ad m d) →
  (∃ m ∈ A, a.ev M e v = (S.X M).av m v) → ∃ (v0 : (S.X M).V) (w : (S.X A).V), S.ov M A v0 w ∧ a.JoinedByInvariantDarts M A e v v0
open Classical in
def PrimeOrderElementCount (p g : ℕ) : Prop := ∀ (l : ℕ) (M : OpenSubgroup F) (c : F), l.Prime → l ≠ p → c ∈ SubgroupNormaliser (M : Subgroup F) →
  c ∉ M → c ^ l ∈ M → ∃ φ : (S.X M).V → ℤ,
    (∀ e : a.E, PreservesSubgroup (a.κ e) M → a.κ e c * c⁻¹ ∈ M → ∀ v : (S.X M).V, φ (a.ev M e v) = φ v) ∧
    ∑ v ∈ Finset.univ.filter (fun v : (S.X M).V => c ∉ (S.X M).K v), φ v =
      ((l : ℤ) - 1) * (((M : Subgroup F).index * (2 * g - 2) : ℕ) : ℤ)
end Act

variable (S : Sys F 0)
def DartStabiliserCyclic : Prop := ∀ (M A : OpenSubgroup F) (d : (S.X M).Dt), Nle M A → ∃ ν ∈ A, (S.X M).ad ν d = d ∧
  ∀ s ∈ A, (S.X M).ad s d = d → ∃ i : ℤ, s * (ν ^ i)⁻¹ ∈ (S.X M).K ((S.X M).tgt d)
def ConjugatesFixDarts (B U : OpenSubgroup F) (T : Finset F) : Prop :=
  ∀ d : (S.X U).Dt, ∃ t ∈ T, ∃ m ∈ B, (S.X U).ad (m * t * m⁻¹) d = d
def Stab (B U : OpenSubgroup F) (T : Finset F) : Prop := ∀ (M : OpenSubgroup F) (v : (S.X M).V), Nle M B → M ≤ U →
  (S.X M).VertexStabiliser v ⊓ B ≤ U ∨ ∃ t ∈ T, ∃ m ∈ B, ∃ h ∈ (S.X M).VertexStabiliser v ⊓ B, h⁻¹ * (m * t * m⁻¹) ∈ U
def Edge (p : ℕ) [Fact p.Prime] (φ : MulAut F) (B : OpenSubgroup F) (T : Finset F) : Prop :=
  (∀ t ∈ T, t ∈ B ∧ ¬ MemProPResidual p (B : Subgroup F) t) ∧ ∀ U : OpenSubgroup F, Nle U B → HasPrimePowerIndex p U B → ConjugatesFixDarts S B U T ∧
    Stab S B U T ∧ ∀ t ∈ T, ∀ m ∈ B, ∀ i : ℕ, (m * t * m⁻¹) ^ i ∈ U → Sig p φ U ((m * t * m⁻¹) ^ i)
variable {S} in
structure Act.Ext (a : Act S) (p : ℕ) [Fact p.Prime] (g : ℕ) (σ : a.E) : Prop where
  ok : a.Ok
  small : a.Small p σ
  dart : ∀ N : OpenSubgroup F, Nonempty (S.X N).Dt
  cy : DartStabiliserCyclic S
  edge : ∀ B : OpenSubgroup F, ∃ T : Finset F, Edge S p (a.κ σ) B T
  ret : a.Ret p
  primeOrderCount₂ : a.PrimeOrderElementCount p g

def GraphSystemTheoremWithoutLegs (p : ℕ) [Fact p.Prime] : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F) (S : Sys F 0)
    (a : Act S) (σ : a.E), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (nil F) → S.Cmp p (nil F) g → a.Ext p g σ →
    ∀ (N : OpenSubgroup F) (v : (S.X N).V), (S.X N).K v = (N : Subgroup F)

end
end AbsoluteGrothendieck.LeglessGraphSystems
