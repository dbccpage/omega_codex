import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Statement

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def Root (j0 : Fin n) (b0 : Fin (G.r + 1) → GraphFlag k n) (ht : Fin (G.r + 1) → ℕ) : Prop :=
  (∀ v : Fin (G.r + 1), G.vx (b0 v) = v) ∧ b0 (G.vx (Sum.inr j0)) = Sum.inr j0 ∧
  ∀ v : Fin (G.r + 1), v ≠ G.vx (Sum.inr j0) → ht (G.vx (flip (b0 v))) < ht v
def IsTreeEdge (b0 : Fin (G.r + 1) → GraphFlag k n) (e : Fin k) : Prop := ∃ (v : Fin (G.r + 1)) (s : Bool), b0 v = Sum.inl (e, s)
def Free (j0 : Fin n) (b0 : Fin (G.r + 1) → GraphFlag k n) (b : GraphFlag k n) : Prop :=
  (∃ j : Fin n, j ≠ j0 ∧ b = Sum.inr j) ∨ ∃ e : Fin k, ¬ IsTreeEdge G b0 e ∧ b = Sum.inl (e, false)
def HasCompatibleGeneratingSystems (x : Fin n → F) : Prop :=
  (∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F) ∧ 3 ≤ 2 * G.gv v + G.nv v ∧ Gens (G.α v) (G.β v) (G.z v) ∧
    Cyc (yG G v : Fin (G.nv v) → G.D v) = Cyc (G.z v : Fin (G.nv v) → G.D v)) ∧
  (∀ e : Fin k, Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) = Cyc (G.y (Sum.inl (e, true)))) ∧
  ∀ j : Fin n, ConjCyc (x j) (G.y (Sum.inr j))
def EdgeRelation (e : Fin k) : Prop := G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1
def zb (b : GraphFlag k n) : F := G.z (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
variable {P : Type} [Group P]
def EdgeExponentCondition (P : Type) [Group P] (c : Fin k → ℕ) : Prop := ∀ ψ : F →* P, IsLocallyConstant ψ → ∀ e : Fin k,
  ψ (G.t e * zb G (Sum.inl (e, false)) ^ c e * (G.t e)⁻¹ * zb G (Sum.inl (e, true))) = 1
def SatisfiesGraphRelations (c : Fin k → ℕ) (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P) : Prop :=
  (∀ v : Fin (G.r + 1), rel (a v) (a' v) (fun j : Fin (G.nv v) => ξ (G.ev v j).1) = 1) ∧
  ∀ e : Fin k, s e * ξ (Sum.inl (e, false)) ^ c e * (s e)⁻¹ * ξ (Sum.inl (e, true)) = 1
def Ind (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P) (ψ : F →* P)
    (q : Fin (G.r + 1) → P) : Prop :=
  (∀ (v : Fin (G.r + 1)) (i : Fin (G.gv v)), ψ (G.α v i) = q v * a v i * (q v)⁻¹ ∧ ψ (G.β v i) = q v * a' v i * (q v)⁻¹) ∧
  (∀ b : GraphFlag k n, ψ (zb G b) = q (G.vx b) * ξ b * (q (G.vx b))⁻¹) ∧
  ∀ e : Fin k, ψ (G.t e) = q (G.vt e) * s e * (q (G.vo e))⁻¹
def Uni (P : Type) [Group P] (c : Fin k → ℕ) : Prop :=
  ∀ (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P), SatisfiesGraphRelations G c a a' ξ s →
    ∃! u : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant u.1 ∧ u.2 0 = 1 ∧ Ind G a a' ξ s u.1 u.2
end Gp

def Lift_Cut : Prop := ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] (B : Type) [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    [TotallyDisconnectedSpace B]
    (ρ : A →* B) (ν : A) (w : B), Continuous ρ → Cyc w = Cyc (ρ ν) → ∃ γ : A, Cyc γ = Cyc ν ∧ ρ γ = w
def Exp_Cut : Prop := ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] (z w : A) (m : ℕ), 0 < m → Cyc w = Cyc z →
    ∃ c : ℕ, c.Coprime m ∧ w * (z ^ c)⁻¹ ∈ Cyc (z ^ m)
def Ord_Cut : Prop := ∀ (g n m : ℕ), 0 < m → 1 ≤ n → 3 ≤ 2 * g + n → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
    (a a' : Fin g → Q) (ξ : Fin n → Q), rel a a' ξ = 1 ∧ ∀ c : Fin n, orderOf (ξ c) = m
variable (p : ℕ) [Fact p.Prime]
def Tree_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (j0 : Fin n), G.Conn p →
    ∃ (b0 : Fin (G.r + 1) → GraphFlag k n) (ht : Fin (G.r + 1) → ℕ), Root G j0 b0 ht
def Count_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n g : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F)
    (e : Fin (2 * g + n - 1) → F) (j0 : Fin n) (b0 : Fin (G.r + 1) → GraphFlag k n) (ht : Fin (G.r + 1) → ℕ)
    (P : Type) [Group P] [Finite P] (c : Fin k → ℕ), FreeAll e → HasCompatibleGeneratingSystems G x → G.Conn p → G.Cnt g → Root G j0 b0 ht →
    (∀ i : Fin k, (c i).Coprime (Nat.card P)) → EdgeExponentCondition G P c → Uni G P c ∧
    ∀ (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P) (ξ0 : GraphFlag k n → P) (s : Fin k → P),
      ∃ ξ : GraphFlag k n → P, SatisfiesGraphRelations G c a a' ξ s ∧ ∀ b : GraphFlag k n, Free G j0 b0 b → ξ b = ξ0 b
def Exact_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n g : ℕ) (G : CuspidalGraphOfGroups F k n) (α β : Fin g → F) (x : Fin n → F)
    (j0 : Fin n) (b0 : Fin (G.r + 1) → GraphFlag k n) (ht : Fin (G.r + 1) → ℕ), PreAll α β x → HasCompatibleGeneratingSystems G x → G.Conn p → G.Cnt g →
    Root G j0 b0 ht → (∀ e : Fin k, IsTreeEdge G b0 e → EdgeRelation G e) → IsConj (G.y (Sum.inr j0)) (x j0) →
    (∀ e : Fin k, EdgeRelation G e) ∧ ∀ j : Fin n, IsConj (G.y (Sum.inr j)) (x j)
def Pre_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), HasCompatibleGeneratingSystems G x →
    (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) → (∀ e : Fin k, EdgeRelation G e) →
    (∀ (P : Type) [Group P] [Finite P] (c : Fin k → ℕ), (∀ i : Fin k, (c i).Coprime (Nat.card P)) → EdgeExponentCondition G P c →
      Uni G P c) →
    (∀ v : Fin (G.r + 1), PreAll (G.α v) (G.β v) (G.z v)) ∧ PresAll G
def Match_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (S : Sk k n) (x : Fin n → F)
    (D : Fin (S.r + 1) → Subgroup F) (y : GraphFlag k n → F) (hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b)) (t : Fin k → F)
    (j0 : Fin n), (∀ v : Fin (S.r + 1), IsClosed (D v : Set F) ∧ 3 ≤ 2 * S.gv v + S.nv v ∧
      Sys (S.gv v) (S.yv D y hy v)) →
    (∀ e : Fin k, Onto 1 (t e) (Cyc (y (Sum.inl (e, true)))) (Cyc (y (Sum.inl (e, false))))) →
    (∀ j : Fin n, ∃ f : F, Onto 1 f (Cyc (y (Sum.inr j))) (Cyc (x j))) → IsTreeConnected p S.vx D t →
    ∃ (y' : GraphFlag k n → F) (hy' : ∀ b : GraphFlag k n, y' b ∈ D (S.vx b)) (t' : Fin k → F)
      (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v)
      (b0 : Fin (S.r + 1) → GraphFlag k n) (ht : Fin (S.r + 1) → ℕ),
      HasCompatibleGeneratingSystems (S.gr D y' hy' t' α β z) x ∧ (S.gr D y' hy' t' α β z).Conn p ∧ Root (S.gr D y' hy' t' α β z) j0 b0 ht ∧
      (∀ e : Fin k, IsTreeEdge (S.gr D y' hy' t' α β z) b0 e → EdgeRelation (S.gr D y' hy' t' α β z) e) ∧
      IsConj (y' (Sum.inr j0)) (x j0) ∧ ∀ b : GraphFlag k n, ∃ d ∈ D (S.vx b), Onto 1 d (Cyc (y' b)) (Cyc (y b))
def Lim_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (k n : ℕ) (S : Sk k n)
    (x : Fin n → π.ker) (L : ℕ → Lev π S), Continuous π → (∀ i : ℕ, (L i).IsGroupData x ∧ (L i).IsFieldData ∧ (L i).IsQuotientLevel (L (i + 1))) →
    (∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1) → ∃ L1 : Lev π S, L1.R = ⊥ ∧ L1.IsGroupData x ∧ L1.IsFieldData
def Sys_Cut : Prop := TypeTheorem p → ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (g m : ℕ) (y : Fin m → D)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : D →* RingAut KK), IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g → Mal ⊥ y → Sys g y
def E1_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (k n : ℕ) (G : CuspidalGraphOfGroups π.ker k n), Continuous π →
    (∀ v : Fin (G.r + 1), IsClosed (G.D v : Set π.ker) ∧ 1 ≤ G.nv v) → NoInclusionsBetweenVertexGroups G.D →
    Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b)) → IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    ∀ (b : GraphFlag k n) (e : E), e ∈ VertexStabiliser₂ G (G.vx b) → ∃ d ∈ G.D (G.vx b), Onto (MulAut.conjNormal e) d (Cyc (G.y b)) (Cyc (G.y b))
def Vtx_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (k n : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (x : Fin n → π.ker)
    (v : Fin (G.r + 1)) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : ExtensionNormaliser π (G.D v) →* RingAut KK)
    (y : Fin (G.nv v) → G.D v), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → HasHyperbolicVertexGroups G x →
    (∀ w : Fin (G.r + 1), 1 ≤ G.nv w) → NoInclusionsBetweenVertexGroups G.D → Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b)) →
    (∀ e : ExtensionNormaliser π (G.D v), ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) →
    (∀ z : KK, IsOpen {e : ExtensionNormaliser π (G.D v) | ac e z = z}) → IsGaloisTowerRamifiedAtCusps (Qb p) (ac.comp (inclusionToNormalizer π (G.D v))) ⊥ y (G.gv v) →
    Mal ⊥ y → (∀ j : Fin (G.nv v), ConjCyc (y j) (G.z v j)) → IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem
