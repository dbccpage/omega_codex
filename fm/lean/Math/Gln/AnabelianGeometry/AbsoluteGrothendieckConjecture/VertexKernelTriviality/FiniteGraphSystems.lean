import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

abbrev SubgroupNormaliser (N : Subgroup F) : Subgroup F := Subgroup.normalizer (N : Set F)
def MemProPResidual (p : ℕ) (N : Subgroup F) (t : F) : Prop := ∀ U : Subgroup F, IsOpen (U : Set F) → U ≤ N → N ≤ SubgroupNormaliser U →
  (∃ a : ℕ, U.relIndex N = p ^ a) → t ∈ U
def InC (z f h : F) : Prop := f⁻¹ * h * f ∈ Cyc z

structure LevelGraphWithLegs (N : Subgroup F) (n : ℕ) where
  V : Type
  Dt : Type
  [fV : Fintype V]
  [fD : Fintype Dt]
  rev : Dt → Dt
  tgt : Dt → V
  leg : Fin n → F → V
  av : F → V → V
  ad : F → Dt → Dt
  K : V → Subgroup F
  de : V → ℕ
  vertexActionMul : ∀ g ∈ SubgroupNormaliser N, ∀ h ∈ SubgroupNormaliser N, ∀ v : V, av (g * h) v = av g (av h v)
  ad_mul : ∀ g ∈ SubgroupNormaliser N, ∀ h ∈ SubgroupNormaliser N, ∀ a : Dt, ad (g * h) a = ad g (ad h a)
  vertexAction_trivial : ∀ u ∈ N, ∀ v : V, av u v = v
  ad_N : ∀ u ∈ N, ∀ a : Dt, ad u a = a
attribute [instance] LevelGraphWithLegs.fV LevelGraphWithLegs.fD

namespace LevelGraphWithLegs
variable {N : Subgroup F} {n : ℕ} (X : LevelGraphWithLegs N n)
def src (a : X.Dt) : X.V := X.tgt (X.rev a)
def VertexStabiliser (v : X.V) : Subgroup F where
  carrier := {h : F | h ∈ SubgroupNormaliser N ∧ X.av h v = v}
  one_mem' := ⟨(SubgroupNormaliser N).one_mem, X.vertexAction_trivial 1 N.one_mem v⟩
  mul_mem' := fun {g h : F} hg hh => ⟨(SubgroupNormaliser N).mul_mem hg.1 hh.1, by rw [X.vertexActionMul g hg.1 h hh.1, hh.2, hg.2]⟩
  inv_mem' := fun {g : F} hg => ⟨(SubgroupNormaliser N).inv_mem hg.1, by
    have h := X.vertexActionMul g⁻¹ ((SubgroupNormaliser N).inv_mem hg.1) g hg.1 v
    rw [inv_mul_cancel, X.vertexAction_trivial 1 N.one_mem, hg.2] at h
    exact h.symm⟩
def JoinedByStableDarts (N' : Subgroup F) (A : F → Prop) (v v' : X.V) : Prop := Relation.ReflTransGen
  (fun u u' : X.V => ∃ a : X.Dt, X.src a = u ∧ X.tgt a = u' ∧ ∀ h : F, A h → ∃ m ∈ N', X.ad h a = X.ad m a) v v'
def IsAdmissibleLevelGraph (p : ℕ) (x : Fin n → F) (g : ℕ) : Prop :=
  (∀ a : X.Dt, X.rev (X.rev a) = a) ∧
  (∀ h ∈ SubgroupNormaliser N, ∀ a : X.Dt, X.ad h (X.rev a) = X.rev (X.ad h a) ∧ X.av h (X.tgt a) = X.tgt (X.ad h a)) ∧
  (∀ h ∈ SubgroupNormaliser N, ∀ (j : Fin n) (f : F), X.av h (X.leg j f) = X.leg j (h * f)) ∧
  (∀ (j : Fin n) (f : F), ∀ z ∈ Cyc (x j), X.leg j (f * z) = X.leg j f) ∧
  (∀ v v' : X.V, X.JoinedByStableDarts N (fun _ : F => False) v v') ∧
  (∀ v : X.V, N ≤ X.K v ∧ X.K v ≤ X.VertexStabiliser v ∧ Nat.Coprime p (N.relIndex (X.K v)) ∧
    ∀ h ∈ SubgroupNormaliser N, ∀ k ∈ X.K v, h * k * h⁻¹ ∈ X.K (X.av h v)) ∧
  (∀ a : X.Dt, (∀ k ∈ X.K (X.tgt a), X.ad k a = a) ∧ ∀ s ∈ SubgroupNormaliser N, ∀ t ∈ SubgroupNormaliser N, X.ad s a = a → X.ad t a = a →
    s * t * s⁻¹ * t⁻¹ ∈ X.K (X.tgt a)) ∧
  (∀ (j : Fin n) (f : F), ∀ k ∈ X.K (X.leg j f), ∃ u ∈ N, InC (x j) f (u * k)) ∧
  (∀ v : X.V, 0 < X.de v) ∧ ∑ v : X.V, X.de v = N.index * (2 * g + n - 2)
end LevelGraphWithLegs

section
variable {n : ℕ} {N2 N1 : Subgroup F} (X2 : LevelGraphWithLegs N2 n) (X1 : LevelGraphWithLegs N1 n) (ov : X2.V → X1.V → Prop)
def Pair (x : Fin n → F) : Prop :=
  (∀ (v : X2.V) (w w' : X1.V), ov v w → ov v w' → w = w') ∧ (∀ w : X1.V, ∃ v : X2.V, ov v w) ∧
  (∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, ∀ (v : X2.V) (w : X1.V), ov v w → ov (X2.av h v) (X1.av h w)) ∧
  (∀ (v v' : X2.V) (w : X1.V), ov v w → ov v' w → ∃ u ∈ N1, X2.av u v = v') ∧
  (∀ (v : X2.V) (w : X1.V), ov v w → ∀ k ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, k ∈ X1.K w ↔ ∃ u ∈ N1, u * k ∈ X2.K v) ∧
  ((∀ (v : X2.V) (w : X1.V), ov v w → ∀ k ∈ X2.K v, k ∈ N1 → k ∈ N2) →
    (∀ v : X2.V, ∃ w : X1.V, ov v w) ∧ (∀ (v : X2.V) (w : X1.V), ov v w →
      ∃ s : Fin (X1.de w + 1) → F, Subgroup.closure (Set.range s) ⊔ N2 = X2.VertexStabiliser v ⊓ N1) ∧
    ∀ a : X2.Dt, ∃ e : X1.Dt, ∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, X1.ad h e = e → ∃ u ∈ N1, X2.ad h a = X2.ad u a) ∧
  (∀ e : X1.Dt, (∃ a : X2.Dt, ∀ h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1, X2.ad h a = a → X1.ad h e = e) ∧
    ∃ v v' : X2.V, ov v (X1.src e) ∧ ov v' (X1.tgt e) ∧
      X2.JoinedByStableDarts N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ X1.ad h e = e) v v') ∧
  ∀ (j : Fin n) (f : F), ∃ v : X2.V, ov v (X1.leg j f) ∧
    X2.JoinedByStableDarts N1 (fun h : F => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ InC (x j) f h) v (X2.leg j f)
end

structure Sys (F : Type) [Group F] [TopologicalSpace F] (n : ℕ) where
  X : ∀ N : OpenSubgroup F, LevelGraphWithLegs (N : Subgroup F) n
  ov : ∀ N2 N1 : OpenSubgroup F, (X N2).V → (X N1).V → Prop

def Nle (N2 N1 : OpenSubgroup F) : Prop := (N2 : Subgroup F) ≤ N1 ∧ (N1 : Subgroup F) ≤ SubgroupNormaliser (N2 : Subgroup F)

def Sys.Cmp {n : ℕ} (S : Sys F n) (p : ℕ) (x : Fin n → F) (g : ℕ) : Prop :=
  (∀ N : OpenSubgroup F, (S.X N).IsAdmissibleLevelGraph p x g) ∧
  (∀ N2 N1 : OpenSubgroup F, Nle N2 N1 → Pair (S.X N2) (S.X N1) (S.ov N2 N1) x) ∧
  (∀ N3 N2 N1 : OpenSubgroup F, Nle N3 N2 → Nle N2 N1 → Nle N3 N1 → ∀ (v : (S.X N3).V) (w : (S.X N1).V),
    S.ov N3 N1 v w ↔ ∃ u : (S.X N2).V, S.ov N3 N2 v u ∧ S.ov N2 N1 u w) ∧
  ∀ N : OpenSubgroup F, ∃ T : Finset F, (∀ t ∈ T, t ∈ N ∧ ¬ MemProPResidual p (N : Subgroup F) t) ∧
    ∀ U : OpenSubgroup F, Nle U N → (∃ a : ℕ, (U : Subgroup F).relIndex N = p ^ a) →
      ∀ a : (S.X U).Dt, ∃ t ∈ T, ∃ m ∈ N, (S.X U).ad (m * t * m⁻¹) a = a

def VertexKernelsTrivial (p : ℕ) : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (S : Sys F n),
    1 ≤ n → 3 ≤ 2 * g + n → ProfiniteSurfaceGroupLocal.PreAll α β x → S.Cmp p x g →
    ∀ (N : OpenSubgroup F) (v : (S.X N).V), (S.X N).K v = (N : Subgroup F)

end
end AbsoluteGrothendieck.VertexKernelTriviality
