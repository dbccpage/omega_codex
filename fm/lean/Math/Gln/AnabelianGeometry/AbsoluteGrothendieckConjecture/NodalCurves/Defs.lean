import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev GraphFlag (k n : ℕ) : Type := (Fin k × Bool) ⊕ Fin n
def flip {k n : ℕ} : GraphFlag k n → GraphFlag k n
  | Sum.inl (e, s) => Sum.inl (e, !s)
  | Sum.inr j => Sum.inr j

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
def IsPadicPower₄ (y : F) (u : ℤ_[p]) (w : F) : Prop := ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧
  e (Multiplicative.ofAdd 1) = y ∧ e (Multiplicative.ofAdd u) = w

structure CuspidalGraphOfGroups (F : Type) [Group F] (k n : ℕ) where
  r : ℕ
  D : Fin (r + 1) → Subgroup F
  vx : GraphFlag k n → Fin (r + 1)
  y : GraphFlag k n → F
  hy : ∀ b : GraphFlag k n, y b ∈ D (vx b)
  t : Fin k → F
  gv : Fin (r + 1) → ℕ
  nv : Fin (r + 1) → ℕ
  α : ∀ v : Fin (r + 1), Fin (gv v) → D v
  β : ∀ v : Fin (r + 1), Fin (gv v) → D v
  z : ∀ v : Fin (r + 1), Fin (nv v) → D v
  ev : ∀ v : Fin (r + 1), Fin (nv v) ≃ {b : GraphFlag k n // vx b = v}

namespace CuspidalGraphOfGroups
variable {k n k' n' : ℕ} (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n')
def vo (e : Fin k) : Fin (G.r + 1) := G.vx (Sum.inl (e, false))
def vt (e : Fin k) : Fin (G.r + 1) := G.vx (Sum.inl (e, true))
def c (e : Fin k) : F := G.y (Sum.inl (e, true))
def yD (b : GraphFlag k n) : G.D (G.vx b) := ⟨G.y b, G.hy b⟩
def Str (x : Fin n → F) : Prop :=
  (∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F) ∧ MarkSys p (G.α v) (G.β v) (G.z v) ∧
    ∀ j : Fin (G.nv v), ∃ d ∈ G.D v, Cyc (G.z v j : F) = Cyc (d * G.y (G.ev v j).1 * d⁻¹)) ∧
  (∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1) ∧
  ∀ j : Fin n, ConjCyc (x j) (G.y (Sum.inr j))
def Cls (x : Fin n → F) : Prop := (∀ e : Fin k, MaxCyc (G.c e) ∧ G.c e ∉ Cusp x) ∧
  ∀ e e' : Fin k, e ≠ e' → ¬ ConjCyc (G.c e) (G.c e')
def Conn : Prop := ∀ b : Fin (G.r + 1) → F → ZMod p, (∀ v : Fin (G.r + 1), IsLocallyConstant (b v)) →
  (∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, b v (f * d) = b v f) →
  (∀ (e : Fin k) (f : F), b (G.vo e) (f * G.t e) = b (G.vt e) f) →
  ∀ (v v' : Fin (G.r + 1)) (f f' : F), b v f = b v' f'
def Cnt (g : ℕ) : Prop := (∑ v : Fin (G.r + 1), G.gv v) + k = g + G.r
def Cmp {P : Type} [Group P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P) : Prop := ∀ e : Fin k,
  s e * φ _ (G.yD (Sum.inl (e, false))) * (s e)⁻¹ * φ _ (G.yD (Sum.inl (e, true))) = 1
def Over {P : Type} [Group P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P) (ψ : F →* P)
    (q : Fin (G.r + 1) → P) : Prop :=
  (∀ (v : Fin (G.r + 1)) (d : G.D v), ψ d = q v * φ v d * (q v)⁻¹) ∧
  ∀ e : Fin k, ψ (G.t e) = q (G.vt e) * s e * (q (G.vo e))⁻¹
def Pres : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
  ∀ (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v : Fin (G.r + 1), IsLocallyConstant (φ v)) →
    G.Cmp φ s → ∃! a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2
def IsProPPresentation : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P], ProP p P →
  ∀ (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v : Fin (G.r + 1), Continuous (φ v)) →
    G.Cmp φ s → ∃! a : (F →* P) × (Fin (G.r + 1) → P), Continuous a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2
def IsMarkedGraph (x : Fin n → F) : Prop := (∃ u : Fin (G.r + 1) → ℤ_[p]ˣ, ∀ (v : Fin (G.r + 1)) (j : Fin (G.nv v)),
    ∃ d ∈ G.D v, IsPadicPower₄ p (G.y (G.ev v j).1) (u v) (d⁻¹ * G.z v j * d)) ∧ ∀ j : Fin n, IsConj (G.y (Sum.inr j)) (x j)
def Rig : Prop :=
  (∀ (v w : Fin (G.r + 1)) (f : F), (∀ d ∈ G.D v, f⁻¹ * d * f ∈ G.D w) → v = w ∧ f ∈ G.D w) ∧
  (∀ (e : Fin k) (v : Fin (G.r + 1)) (f d : F), d ≠ 1 → d ∈ Cyc (G.c e) → f⁻¹ * d * f ∈ G.D v →
    (v = G.vt e ∧ f ∈ G.D v) ∨ (v = G.vo e ∧ (G.t e)⁻¹ * f ∈ G.D v)) ∧
  (∀ e : Fin k, G.vo e = G.vt e → G.t e ∉ G.D (G.vt e)) ∧
  ∀ (j : Fin n) (v : Fin (G.r + 1)) (f d : F), d ≠ 1 → d ∈ Cyc (G.y (Sum.inr j)) → f⁻¹ * d * f ∈ G.D v →
    v = G.vx (Sum.inr j) ∧ f ∈ G.D v
def Good (x : Fin n → F) (g : ℕ) : Prop :=
  G.Str p x ∧ G.Cls x ∧ G.Conn p ∧ G.Cnt g ∧ G.Pres p ∧ G.IsMarkedGraph p x
structure Iso where
  σ : Fin (G.r + 1) ≃ Fin (G'.r + 1)
  τ : GraphFlag k n ≃ GraphFlag k' n'
  hvx : ∀ b : GraphFlag k n, G'.vx (τ b) = σ (G.vx b)
  hfl : ∀ b : GraphFlag k n, τ (flip b) = flip (τ b)
def NatBy (φ : F ≃* F') (u : ℤ_[p]) (I : Iso G G') : Prop := ∃ f : Fin (G.r + 1) → F',
  (∀ (v : Fin (G.r + 1)) (d : F), d ∈ G.D v ↔ (f v)⁻¹ * φ d * f v ∈ G'.D (I.σ v)) ∧
  ∀ b : GraphFlag k n, ∃ d ∈ G'.D (I.σ (G.vx b)),
    IsPadicPower₄ p (G'.y (I.τ b)) u ((f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d))
end CuspidalGraphOfGroups
def Legs {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} (I : CuspidalGraphOfGroups.Iso G G') : Prop :=
  ∀ j : Fin n, I.τ (Sum.inr j) = Sum.inr j
def MkBy {n : ℕ} (x : Fin n → F) (x' : Fin n → F') (φ : F ≃* F') (u : ℤ_[p]) : Prop :=
  ∀ j : Fin n, ∃ f : F', IsPadicPower₄ p (x' j) u (f⁻¹ * φ (x j) * f)
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Hyp (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ MarkSys p α β x ∧
    CrossedProductExtension.IsMarkedExtension p π x ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
variable {p}
def HasFiniteConjClassOrbit (π : E →* Γ) (c : π.ker) : Prop := ∃ S : Finset π.ker, ∀ (γ : E) (c' : π.ker),
  (c' : E) = γ * c * γ⁻¹ → ∃ z ∈ S, ConjCyc z c'
def Nodes (π : E →* Γ) {n k : ℕ} (x : Fin n → π.ker) (c : Fin k → π.ker) : Prop :=
  ∀ z : π.ker, MaxCyc z → z ∉ Cusp x → (HasFiniteConjClassOrbit π z ↔ ∃ e : Fin k, ConjCyc (c e) z)
def chE (π : E →* Γ) (e : E) : ℤ_[p] := ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
variable {π : E →* Γ} {k n : ℕ} (G : CuspidalGraphOfGroups π.ker k n)
def ExtensionNormaliser (π : E →* Γ) (D : Subgroup π.ker) : Subgroup E := Subgroup.normalizer (D.map π.ker.subtype : Set E)
def E1 : Subgroup E := ⨅ b : GraphFlag k n, ((ExtensionNormaliser π (G.D (G.vx b)) ⊓ ExtensionNormaliser π (Cyc (G.y b))) ⊔ π.ker)
def VertexStabiliser₂ (v : Fin (G.r + 1)) : Subgroup E := E1 G ⊓ ExtensionNormaliser π (G.D v)
def St (b : GraphFlag k n) : Subgroup E := E1 G ⊓ ExtensionNormaliser π (Cyc (G.y b))
def inc (v : Fin (G.r + 1)) : G.D v →* VertexStabiliser₂ G v :=
  (π.ker.subtype.comp (G.D v).subtype).codRestrict (VertexStabiliser₂ G v) fun d =>
    ⟨Subgroup.mem_iInf.2 fun _ => Subgroup.mem_sup_right d.1.2, Subgroup.le_normalizer ⟨d.1, d.2, rfl⟩⟩
def prj (π : E →* Γ) (A : Subgroup E) : A →* padicAbsGaloisGroup p := Γ.subtype.comp (π.comp A.subtype)
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
