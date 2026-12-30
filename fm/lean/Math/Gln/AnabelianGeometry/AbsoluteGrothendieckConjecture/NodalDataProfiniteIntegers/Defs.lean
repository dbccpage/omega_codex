import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.ExistenceStatement
import Mathlib.Topology.Instances.ZMod

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

def ZhS : Subring (∀ m : ℕ+, ZMod (m : ℕ)) where
  carrier := {a | ∀ (m m' : ℕ+) (h : (m : ℕ) ∣ (m' : ℕ)), ZMod.castHom h (ZMod (m : ℕ)) (a m') = a m}
  mul_mem' ha hb m m' h := by rw [Pi.mul_apply, map_mul, ha m m' h, hb m m' h, Pi.mul_apply]
  one_mem' m m' h := by rw [Pi.one_apply, map_one, Pi.one_apply]
  add_mem' ha hb m m' h := by rw [Pi.add_apply, map_add, ha m m' h, hb m m' h, Pi.add_apply]
  zero_mem' m m' h := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  neg_mem' ha m m' h := by rw [Pi.neg_apply, map_neg, ha m m' h, Pi.neg_apply]
abbrev ProfiniteInt₂ : Type := ZhS
def ex (a : ProfiniteInt₂) (m : ℕ+) : ℕ := (a.1 m).val

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
def PwA (y : F) (u : ProfiniteInt₂) (w : F) : Prop := ∃ e : Multiplicative ProfiniteInt₂ →* F, Continuous e ∧
  e (Multiplicative.ofAdd 1) = y ∧ e (Multiplicative.ofAdd u) = w
def ProfinitePowInjective (y : F) : Prop := ∀ (u u' : ProfiniteInt₂) (w : F), PwA y u w → PwA y u' w → u = u'
variable {k n k' n' : ℕ}
def PreservesVertexGroupsAndFlagPowers (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n') (φ : F ≃* F') (u : ProfiniteInt₂) (I : CuspidalGraphOfGroups.Iso G G') : Prop := ∃ f : Fin (G.r + 1) → F',
  (∀ (v : Fin (G.r + 1)) (d : F), d ∈ G.D v ↔ (f v)⁻¹ * φ d * f v ∈ G'.D (I.σ v)) ∧
  ∀ b : GraphFlag k n, ∃ d ∈ G'.D (I.σ (G.vx b)),
    PwA (G'.y (I.τ b)) u ((f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d))
def MkA (x : Fin n → F) (x' : Fin n → F') (φ : F ≃* F') (u : ProfiniteInt₂) : Prop :=
  ∀ j : Fin n, ∃ f : F', PwA (x' j) u (f⁻¹ * φ (x j) * f)
def IsRigidProfiniteGraph (G : CuspidalGraphOfGroups F k n) : Prop := NoInclusionsBetweenVertexGroups G.D ∧
  (∀ (e : Fin k) (v : Fin (G.r + 1)) (f : F) (m : ℕ), 0 < m → f⁻¹ * G.c e ^ m * f ∈ G.D v →
    (v = G.vt e ∧ f ∈ G.D v) ∨ (v = G.vo e ∧ (G.t e)⁻¹ * f ∈ G.D v)) ∧
  (∀ e : Fin k, G.vo e = G.vt e → G.t e ∉ G.D (G.vt e)) ∧
  (∀ (j : Fin n) (v : Fin (G.r + 1)) (f : F) (m : ℕ), 0 < m → f⁻¹ * G.y (Sum.inr j) ^ m * f ∈ G.D v →
    v = G.vx (Sum.inr j) ∧ f ∈ G.D v) ∧
  (∀ (b b' : GraphFlag k n) (m : ℕ), G.vx b' = G.vx b → 0 < m → ∀ d ∈ G.D (G.vx b), d⁻¹ * G.y b ^ m * d ∈ Cyc (G.y b') →
    b' = b ∧ d ∈ Cyc (G.y b)) ∧
  ∀ b : GraphFlag k n, ProfinitePowInjective (G.y b)
end

variable (p : ℕ) [Fact p.Prime]
def IsChi (σ : padicAbsGaloisGroup p) (a : ProfiniteInt₂) : Prop := ∀ (m : ℕ+) (ζ : Qb p), ζ ^ (m : ℕ) = 1 → σ ζ = ζ ^ ex a m
def chA (σ : padicAbsGaloisGroup p) : ProfiniteInt₂ := Classical.epsilon (IsChi p σ)

section
variable {p} {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] (C : Cv p F E J)
def IsMaximalUnramifiedTower (ε : ℕ+ → Qb p) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ProfiniteInt₂) (g : ℕ) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) C.M = g ∧ Function.Injective C.b ∧ (∀ V : Place (Qb p) C.M, V ∈ C.S ↔ ∃ c : J, C.b c = V) ∧
  (Continuous C.π ∧ Function.Surjective C.π ∧ ∀ γ : GaM C.M, C.π γ = 1 ↔ InAll C.S γ) ∧
  (∀ e : E, ProPCurveIsomorphisms.Semi p (pr e) (C.a e : C.M ≃+* C.M) ∧ ∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ C.a e z ∈ (C.b c).1) ∧
  Function.Injective C.Φ ∧ (∀ z : Fx C.π, IsOpen {e : E | C.Φ e z = z}) ∧
  (∀ (γ : GaM C.M) (z : Fx C.π), ((C.Φ (ι (C.π γ)) z : Fx C.π) : AlgebraicClosure C.M) = γ z) ∧
  (∀ (e : E) (z : C.M), C.Φ e (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) (C.a e z)) ∧
  (∀ T : RingAut (Fx C.π), (∀ z : C.M, (∀ e : E, C.a e z = z) →
    T (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) z) → ∃ e : E, C.Φ e = T) ∧
  ∀ c : J, ∃ (γ : GaM C.M) (w : F), NuA ε (C.b c) γ ∧ PwA (y c) h w ∧ IsConj (C.π γ) w
def IsKummerCocycleAt (ε : ℕ+ → Qb p) (O : ValuationSubring (Fx C.π)) (s : C.M) (κ : E → ProfiniteInt₂) : Prop :=
  ∃ r : ℕ+ → Fx C.π, (∀ m : ℕ+, r m ≠ 0 ∧ O.valuation (r m ^ (m : ℕ) / algebraMap C.M (Fx C.π) s - 1) < 1 ∧
    ∀ m' : ℕ+, O.valuation (r (m * m') ^ (m' : ℕ) / r m - 1) < 1) ∧ ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+,
      O.valuation (C.Φ e (r m) / r m - C.cs (ε m ^ ex (κ e) m)) < 1
def IsAffineHyperbolicExtension (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (g : ℕ) : Prop :=
  Continuous ι ∧ Function.Injective ι ∧ Continuous pr ∧ IsOpen (pr.range : Set (padicAbsGaloisGroup p)) ∧ ι.range = pr.ker ∧
    ∃ (m : ℕ) (α β : Fin g → F) (z : Fin m → F) (ev : Fin m ≃ J), 1 ≤ m ∧ 3 ≤ 2 * g + m ∧ PreAll α β z ∧
      ∀ j : Fin m, ConjCyc (y (ev j)) (z j)
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
def IsAffineMarkedExtension (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ 1 ≤ n ∧ 3 ≤ 2 * g + n ∧ PreAll α β x ∧
  MkAll p π x
variable {p}
def chF (π : E →* Γ) (e : E) : ProfiniteInt₂ := chA p (π e : padicAbsGaloisGroup p)
variable {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
def IsCurveStabilizerProfinite {G : CuspidalGraphOfGroups π.ker k n} (C : Cvs G) (ε : ℕ+ → Qb p) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) : Prop :=
  ∀ v : Fin (G.r + 1), IsMaximalUnramifiedTower (C v) ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
def IsThicknessClass {G : CuspidalGraphOfGroups π.ker k n} (C : Cvs G) (ε : ℕ+ → Qb p) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) {v w : Fin (G.r + 1)}
    (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ProfiniteInt₂) : Prop :=
  ∃ (O1 : ValuationSubring (Fx (C v).π)) (O2 : ValuationSubring (Fx (C w).π)) (κ1 : VertexStabiliser₂ G v → ProfiniteInt₂)
    (κ2 : VertexStabiliser₂ G w → ProfiniteInt₂), (C v).IsPlaceWithCyclicStabiliser (inc G v) b1 (yAt G v b1) O1 ∧ (C w).IsPlaceWithCyclicStabiliser (inc G w) b2 (yAt G w b2) O2 ∧
    IsKummerCocycleAt (C v) ε O1 s1 κ1 ∧ IsKummerCocycleAt (C w) ε O2 s2 κ2 ∧ ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 →
      (γ' : E) = (t : E)⁻¹ * γ * t → θ γ = h v * κ1 γ + h w * κ2 γ'
variable {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n} {C : Cvs G} {C' : Cvs G'}
def DIs (δ : GraphFieldBijection C C') (ε : ℕ+ → Qb p) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ) : Prop :=
  Legs δ.I ∧ (∀ v : Fin (G.r + 1), ProPCurveIsomorphisms.Semi p 1 (δ.ψ v) ∧ h' (δ.I.σ v) = h v ∧
    (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (δ.I.σ v)), π γ = π' γ' → ∀ z : (C v).M,
      δ.ψ v ((C v).a γ z) = (C' (δ.I.σ v)).a γ' (δ.ψ v z)) ∧
    ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 → ∀ z : (C v).M,
      z ∈ ((C v).b b).1 ↔ δ.ψ v z ∈ ((C' (δ.I.σ v)).b b').1) ∧
  ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G' (δ.I.σ v))
    (b2' : FlagAtVertex G' (δ.I.σ w)) (t' : π'.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ProfiniteInt₂) (θ' : E' → ProfiniteInt₂),
    Edge G b1.1 b2.1 t → Edge G' b1'.1 b2'.1 t' → b1'.1 = δ.I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
    IsThicknessClass C ε h b1 b2 t s1 s2 θ → IsThicknessClass C' ε h' b1' b2' t' (δ.ψ v s1) (δ.ψ w s2) θ' →
    ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chF π γ - 1) * m
end

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)}
def IsCyclotomicCocycleProfinite (θ : Γ → ProfiniteInt₂) : Prop := Continuous θ ∧ ∀ σ τ : Γ, θ (σ * τ) = θ σ + chA p σ * θ τ
def IsProfiniteKummerCocycle (ε : ℕ+ → Qb p) (u : Qb p) (κ : Γ → ProfiniteInt₂) : Prop := ∃ ρ : ℕ+ → Qb p, ρ 1 = u ∧
  (∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) ∧
  ∀ (σ : Γ) (m : ℕ+), (σ : padicAbsGaloisGroup p) (ρ m) = ε m ^ ex (κ σ) m * ρ m
end

structure Dat (Γ : Subgroup (padicAbsGaloisGroup p)) {k n : ℕ} (S : NodalGraphShape k n) where
  X : ∀ v : Fin (S.r + 1), MarkedFunctionFieldAction p Γ (S.Fa v)
  h : Fin (S.r + 1) → ProfiniteInt₂ˣ
  s : ∀ v : Fin (S.r + 1), S.Fa v → (X v).M
  θ : Fin k → Γ → ProfiniteInt₂

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {k k' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n}
def Dat.IsProfiniteNodalDatum (δ : Dat p Γ S) : Prop := (∀ v : Fin (S.r + 1), (δ.X v).IsMarkedCurveOfGenus (S.gv v)) ∧ ∀ e : Fin k,
  (δ.X _).Par (S.ft e) (δ.s _ (S.ft e)) ∧ (δ.X _).Par (S.fo e) (δ.s _ (S.fo e)) ∧ IsCyclotomicCocycleProfinite (δ.θ e)
def Dat.Iso (ε : ℕ+ → Qb p) (δ : Dat p Γ S) (δ' : Dat p Γ S') : Prop :=
  ∃ (σ : Fin (S.r + 1) ≃ Fin (S'.r + 1)) (τ : GraphFlag k n ≃ GraphFlag k' n)
    (ψ : ∀ v : Fin (S.r + 1), (δ.X v).M ≃+* (δ'.X (σ v)).M) (u : GraphFlag k n → Qb p) (κ : GraphFlag k n → Γ → ProfiniteInt₂),
    (∀ b : GraphFlag k n, S'.vx (τ b) = σ (S.vx b)) ∧ (∀ b : GraphFlag k n, τ (flip b) = flip (τ b)) ∧
    (∀ j : Fin n, τ (Sum.inr j) = Sum.inr j) ∧
    (∀ v : Fin (S.r + 1), ProPCurveIsomorphisms.Semi p 1 (ψ v) ∧ δ'.h (σ v) = δ.h v ∧
      (∀ (γ : Γ) (z : (δ.X v).M), ψ v ((δ.X v).a γ z) = (δ'.X (σ v)).a γ (ψ v z)) ∧
      ∀ (b : S.Fa v) (b' : S'.Fa (σ v)), b'.1 = τ b.1 →
        (∀ z : (δ.X v).M, z ∈ ((δ.X v).b b).1 ↔ ψ v z ∈ ((δ'.X (σ v)).b b').1) ∧
        ((∃ a : Fin k × Bool, b.1 = Sum.inl a) → IsProfiniteKummerCocycle ε (u b.1) (κ b.1) ∧ ((δ'.X (σ v)).b b').1.valuation
          (ψ v (δ.s v b) / δ'.s (σ v) b' - algebraMap (Qb p) (δ'.X (σ v)).M (u b.1)) < 1)) ∧
    ∀ (e : Fin k) (e' : Fin k') (d : Bool), τ (Sum.inl (e, true)) = Sum.inl (e', d) → ∃ m : ProfiniteInt₂, ∀ γ : Γ,
      δ'.θ e' γ + δ.h (S.vt e) * κ (Sum.inl (e, true)) γ + δ.h (S.vo e) * κ (Sum.inl (e, false)) γ - δ.θ e γ =
        (chA p γ - 1) * m
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}
def Real (A : Grd π.ker S) (C : Cvs A.gr) (ε : ℕ+ → Qb p) (δ : Dat p Γ S) : Prop :=
  IsCurveStabilizerProfinite C ε δ.h ∧ ∃ ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M,
    (∀ v : Fin (S.r + 1), IdentifiesCurve (C v) (δ.X v) (π.comp (VertexStabiliser₂ A.gr v).subtype) (ψ v)) ∧
    ∀ e : Fin k, IsThicknessClass C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e))) ((ψ _).symm (δ.s _ (S.fo e)))
      fun γ : E => δ.θ e (π γ)
end

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
