import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Statement

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

structure Sk (k n : ℕ) where
  r : ℕ
  vx : GraphFlag k n → Fin (r + 1)
  gv : Fin (r + 1) → ℕ
  nv : Fin (r + 1) → ℕ
  ev : ∀ v : Fin (r + 1), Fin (nv v) ≃ {b : GraphFlag k n // vx b = v}
def Sk.IsHyperbolicOfGenus {k n : ℕ} (S : Sk k n) (g : ℕ) : Prop :=
  (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r ∧ ∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ}
abbrev Sk.gr (S : Sk k n) (D : Fin (S.r + 1) → Subgroup F) (y : GraphFlag k n → F) (hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b))
    (t : Fin k → F) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v) :
    CuspidalGraphOfGroups F k n := ⟨S.r, D, S.vx, y, hy, t, S.gv, S.nv, α, β, z, S.ev⟩
def Sk.yv (S : Sk k n) (D : Fin (S.r + 1) → Subgroup F) (y : GraphFlag k n → F) (hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b))
    (v : Fin (S.r + 1)) (j : Fin (S.nv v)) : D v :=
  ⟨y (S.ev v j).1, by have h := hy (S.ev v j).1; rwa [(S.ev v j).2] at h⟩
def Gens {g m : ℕ} (α β : Fin g → F) (z : Fin m → F) : Prop := rel α β z = 1 ∧
  (Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range z)).topologicalClosure = ⊤
def Sys (g : ℕ) {m : ℕ} (y : Fin m → F) : Prop :=
  ∃ (α β : Fin g → F) (z : Fin m → F), Gens α β z ∧ ∀ i : Fin m, ConjCyc (y i) (z i)
def IsTreeConnected (p : ℕ) {r : ℕ} (vx : GraphFlag k n → Fin (r + 1)) (D : Fin (r + 1) → Subgroup F) (t : Fin k → F) : Prop :=
  ∀ b : Fin (r + 1) → F → ZMod p, (∀ v : Fin (r + 1), IsLocallyConstant (b v)) →
  (∀ (v : Fin (r + 1)) (f : F), ∀ d ∈ D v, b v (f * d) = b v f) →
  (∀ (e : Fin k) (f : F), b (vx (Sum.inl (e, false))) (f * t e) = b (vx (Sum.inl (e, true))) f) →
  ∀ (v v' : Fin (r + 1)) (f f' : F), b v f = b v' f'
def NoInclusionsBetweenVertexGroups {r : ℕ} (D : Fin (r + 1) → Subgroup F) : Prop :=
  ∀ (v w : Fin (r + 1)) (f : F), (∀ d ∈ D v, f⁻¹ * d * f ∈ D w) → v = w ∧ f ∈ D w
def Onto (ψ : MulAut F) (f : F) (A B : Subgroup F) : Prop := ∀ d : F, d ∈ A ↔ f⁻¹ * ψ d * f ∈ B
variable (G : CuspidalGraphOfGroups F k n)
def yG (v : Fin (G.r + 1)) (j : Fin (G.nv v)) : G.D v :=
  ⟨G.y (G.ev v j).1, by have h := G.hy (G.ev v j).1; rwa [(G.ev v j).2] at h⟩
def HasHyperbolicVertexGroups (x : Fin n → F) : Prop :=
  (∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F) ∧ 3 ≤ 2 * G.gv v + G.nv v ∧ PreAll (G.α v) (G.β v) (G.z v) ∧
    Cyc (yG G v : Fin (G.nv v) → G.D v) = Cyc (G.z v : Fin (G.nv v) → G.D v)) ∧
  (∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1) ∧
  ∀ j : Fin n, IsConj (G.y (Sum.inr j)) (x j)
def PresAll : Prop := ∀ (P : Type) [Group P] [Finite P]
    (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v : Fin (G.r + 1), IsLocallyConstant (φ v)) →
    G.Cmp φ s → ∃! a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2
end Gp

variable (p : ℕ) [Fact p.Prime]
section Ar
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def MarkedSurfaceExtensionHypotheses (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ 1 ≤ n ∧ 3 ≤ 2 * g + n ∧ PreAll α β x ∧
  MkAll p π x ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
variable {p}
def Perm (π : E →* Γ) {k n r : ℕ} (vx : GraphFlag k n → Fin (r + 1)) (D : Fin (r + 1) → Subgroup π.ker)
    (J : GraphFlag k n → Subgroup π.ker) : Prop := ∀ (e : E) (b : GraphFlag k n), ∃ (b' : GraphFlag k n) (f : π.ker),
  Onto (MulAut.conjNormal e) f (D (vx b)) (D (vx b')) ∧ Onto (MulAut.conjNormal e) f (J b) (J b')
def inclusionToNormalizer (π : E →* Γ) (D : Subgroup π.ker) : D →* ExtensionNormaliser π D :=
  (π.ker.subtype.comp D.subtype).codRestrict (ExtensionNormaliser π D) fun d => Subgroup.le_normalizer ⟨d.1, d.2, rfl⟩
def prV {π : E →* Γ} {k n : ℕ} (G : CuspidalGraphOfGroups π.ker k n) (v : Fin (G.r + 1)) : VertexStabiliser₂ G v →* (prj π (VertexStabiliser₂ G v)).range :=
  (prj π (VertexStabiliser₂ G v)).rangeRestrict

structure Lev (π : E →* Γ) {k n : ℕ} (S : Sk k n) where
  R : Subgroup π.ker
  D : Fin (S.r + 1) → Subgroup π.ker
  y : GraphFlag k n → π.ker
  hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b)
  t : Fin k → π.ker
  KK : Fin (S.r + 1) → Type
  [i1 : ∀ v : Fin (S.r + 1), Field (KK v)]
  [i2 : ∀ v : Fin (S.r + 1), Algebra (Qb p) (KK v)]
  ac : ∀ v : Fin (S.r + 1), ExtensionNormaliser π (D v) →* RingAut (KK v)
attribute [instance] Lev.i1 Lev.i2
variable {π : E →* Γ} {k n : ℕ} {S : Sk k n}
def Lev.J (L : Lev π S) (b : GraphFlag k n) : Subgroup π.ker := Cyc (L.y b) ⊔ L.R
def Lev.IsGroupData (L : Lev π S) (x : Fin n → π.ker) : Prop :=
  IsClosed (L.R : Set π.ker) ∧ (∀ (e : E), ∀ u ∈ L.R, MulAut.conjNormal e u ∈ L.R) ∧
  (∀ v : Fin (S.r + 1), IsClosed (L.D v : Set π.ker) ∧ L.R ≤ L.D v) ∧
  (∀ e : Fin k, Onto 1 (L.t e) (L.J (Sum.inl (e, true))) (L.J (Sum.inl (e, false)))) ∧
  (∀ j : Fin n, ∃ f : π.ker, Onto 1 f (L.J (Sum.inr j)) (Cyc (x j) ⊔ L.R)) ∧
  IsTreeConnected p S.vx L.D L.t ∧ NoInclusionsBetweenVertexGroups L.D ∧ Perm π S.vx L.D L.J
def Lev.IsFieldData (L : Lev π S) : Prop := ∀ v : Fin (S.r + 1),
  (∀ e : ExtensionNormaliser π (L.D v), ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (L.ac v e : L.KK v ≃+* L.KK v)) ∧
  (∀ z : L.KK v, IsOpen {e : ExtensionNormaliser π (L.D v) | L.ac v e z = z}) ∧
  IsGaloisTowerRamifiedAtCusps (Qb p) ((L.ac v).comp (inclusionToNormalizer π (L.D v))) (L.R.subgroupOf (L.D v)) (S.yv L.D L.y L.hy v) (S.gv v) ∧
  Mal (L.R.subgroupOf (L.D v)) (S.yv L.D L.y L.hy v)
def Lev.IsQuotientLevel (L L' : Lev π S) : Prop := L'.R ≤ L.R ∧ (∀ v : Fin (S.r + 1), L'.D v ⊔ L.R = L.D v) ∧
  (∀ b : GraphFlag k n, L'.J b ⊔ L.R = L.J b) ∧ (∀ e : Fin k, L'.t e * (L.t e)⁻¹ ∈ L.J (Sum.inl (e, true))) ∧
  ∀ v : Fin (S.r + 1), ∃ j : L.KK v →ₐ[Qb p] L'.KK v,
    (∀ (e : ExtensionNormaliser π (L.D v)) (e' : ExtensionNormaliser π (L'.D v)) (z : L.KK v), (e : E) = e' → j (L.ac v e z) = L'.ac v e' (j z)) ∧
    ∀ z : L'.KK v, (∀ d : L'.D v, (d : π.ker) ∈ L.R → L'.ac v (inclusionToNormalizer π (L'.D v) d) z = z) → ∃ w : L.KK v, j w = z
end Ar

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem
