import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure Cv (F E J : Type) [Group F] [Group E] where
  M : Type
  [i1 : Field M]
  [i2 : Algebra (RatFunc (Qb p)) M]
  [i3 : FiniteDimensional (RatFunc (Qb p)) M]
  [i4 : Algebra (Qb p) M]
  [i5 : IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  b : J → Place (Qb p) M
  S : Finset (Place (Qb p) M)
  π : GaM M →* F
  a : E →* RingAut M
  Φ : E →* RingAut (Fx π)
attribute [instance] Cv.i1 Cv.i2 Cv.i3 Cv.i4 Cv.i5

namespace Cv
variable {p} {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [Group E'] (C : Cv p F E J) (C' : Cv p F' E' J')
def cs (s : Qb p) : Fx C.π := algebraMap C.M (Fx C.π) (algebraMap (Qb p) C.M s)
def IsCurveGaloisGroup (ε : ℕ → Qb p) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ℤ_[p]) (g : ℕ) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) C.M = g ∧ Function.Injective C.b ∧ (∀ V : Place (Qb p) C.M, V ∈ C.S ↔ ∃ c : J, C.b c = V) ∧
  CurveSurfaceGroup.Grp p C.S C.π ∧
  (∀ e : E, ProPCurveIsomorphisms.Semi p (pr e) (C.a e : C.M ≃+* C.M) ∧ ∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ C.a e z ∈ (C.b c).1) ∧
  Function.Injective C.Φ ∧ (∀ z : Fx C.π, IsOpen {e : E | C.Φ e z = z}) ∧
  (∀ (γ : GaM C.M) (z : Fx C.π), ((C.Φ (ι (C.π γ)) z : Fx C.π) : AlgebraicClosure C.M) = γ z) ∧
  (∀ (e : E) (z : C.M), C.Φ e (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) (C.a e z)) ∧
  (∀ T : RingAut (Fx C.π), (∀ z : C.M, (∀ e : E, C.a e z = z) →
    T (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) z) → ∃ e : E, C.Φ e = T) ∧
  ∀ c : J, ∃ (γ : GaM C.M) (w : F), CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (C.b c) γ ∧ IsPadicPower₄ p (y c) h w ∧ IsConj (C.π γ) w
def SemiT (σ : padicAbsGaloisGroup p) (g : Fx C.π ≃+* Fx C'.π) : Prop := ∀ s : Qb p, g (C.cs s) = C'.cs (σ s)
def OverT (ψ : C.M ≃+* C'.M) (g : Fx C.π ≃+* Fx C'.π) : Prop :=
  ∀ z : C.M, g (algebraMap C.M (Fx C.π) z) = algebraMap C'.M (Fx C'.π) (ψ z)
def ConjugatesAction (g : Fx C.π ≃+* Fx C'.π) (e : E) (e' : E') : Prop := ∀ z : Fx C.π, g (C.Φ e z) = C'.Φ e' (g z)
def KeepsValuationSubring (O : ValuationSubring (Fx C.π)) (e : E) : Prop := ∀ z : Fx C.π, z ∈ O ↔ C.Φ e z ∈ O
def IsPlaceWithCyclicStabiliser (ι : F →* E) (c : J) (w : F) (O : ValuationSubring (Fx C.π)) : Prop :=
  O.comap (algebraMap C.M (Fx C.π)) = (C.b c).1 ∧ ∀ d : F, C.KeepsValuationSubring O (ι d) ↔ d ∈ Cyc w
def Par (c : J) (s : C.M) : Prop := IsUnif (C.b c) s ∧ ∀ e : E, C.a e s = s
def Kap (ε : ℕ → Qb p) (O : ValuationSubring (Fx C.π)) (s : C.M) (κ : E → ℤ_[p]) : Prop :=
  ∃ r : ℕ → Fx C.π, (∀ m : ℕ, r m ≠ 0 ∧ O.valuation (r m ^ p ^ m / algebraMap C.M (Fx C.π) s - 1) < 1 ∧
    O.valuation (r (m + 1) ^ p / r m - 1) < 1) ∧ ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ,
      O.valuation (C.Φ e (r m) / r m - C.cs (ε m ^ (PadicInt.toZModPow m (κ e)).val)) < 1
end Cv

def chG (σ : padicAbsGaloisGroup p) : ℤ_[p] := ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
abbrev FlagAtVertex (G : CuspidalGraphOfGroups π.ker k n) (v : Fin (G.r + 1)) : Type := {b : GraphFlag k n // G.vx b = v}
def yAt (G : CuspidalGraphOfGroups π.ker k n) (v : Fin (G.r + 1)) (b : FlagAtVertex G v) : G.D v := ⟨G.y b.1, by have h := G.hy b.1; rwa [b.2] at h⟩
abbrev Cvs (G : CuspidalGraphOfGroups π.ker k n) : Type 1 := ∀ v : Fin (G.r + 1), Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)
def HasCurveVertexStabilisers {G : CuspidalGraphOfGroups π.ker k n} (C : Cvs G) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) : Prop :=
  ∀ v : Fin (G.r + 1), (C v).IsCurveGaloisGroup ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
def Edge (G : CuspidalGraphOfGroups π.ker k n) (b1 b2 : GraphFlag k n) (t : π.ker) : Prop := ∃ e : Fin k,
  (b1 = Sum.inl (e, true) ∧ b2 = Sum.inl (e, false) ∧ t = G.t e) ∨
    (b1 = Sum.inl (e, false) ∧ b2 = Sum.inl (e, true) ∧ t = (G.t e)⁻¹)
def IsThicknessCharacter {G : CuspidalGraphOfGroups π.ker k n} (C : Cvs G) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) {v w : Fin (G.r + 1)}
    (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ℤ_[p]) : Prop :=
  ∃ (O1 : ValuationSubring (Fx (C v).π)) (O2 : ValuationSubring (Fx (C w).π)) (κ1 : VertexStabiliser₂ G v → ℤ_[p])
    (κ2 : VertexStabiliser₂ G w → ℤ_[p]), (C v).IsPlaceWithCyclicStabiliser (inc G v) b1 (yAt G v b1) O1 ∧ (C w).IsPlaceWithCyclicStabiliser (inc G w) b2 (yAt G w b2) O2 ∧
    (C v).Kap ε O1 s1 κ1 ∧ (C w).Kap ε O2 s2 κ2 ∧ ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 →
      (γ' : E) = (t : E)⁻¹ * γ * t → θ γ = h v * κ1 γ + h w * κ2 γ'
structure GraphFieldBijection {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n} (C : Cvs G) (C' : Cvs G') where
  I : CuspidalGraphOfGroups.Iso G G'
  ψ : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C' (I.σ v)).M
variable {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n} {C : Cvs G} {C' : Cvs G'}
def GraphFieldBijection.IsNodalDataIso (δ : GraphFieldBijection C C') (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ) : Prop :=
  Legs δ.I ∧ (∀ v : Fin (G.r + 1), ProPCurveIsomorphisms.Semi p 1 (δ.ψ v) ∧ h' (δ.I.σ v) = h v ∧
    (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (δ.I.σ v)), π γ = π' γ' → ∀ z : (C v).M,
      δ.ψ v ((C v).a γ z) = (C' (δ.I.σ v)).a γ' (δ.ψ v z)) ∧
    ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 → ∀ z : (C v).M,
      z ∈ ((C v).b b).1 ↔ δ.ψ v z ∈ ((C' (δ.I.σ v)).b b').1) ∧
  ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G' (δ.I.σ v))
    (b2' : FlagAtVertex G' (δ.I.σ w)) (t' : π'.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ℤ_[p]) (θ' : E' → ℤ_[p]),
    Edge G b1.1 b2.1 t → Edge G' b1'.1 b2'.1 t' → b1'.1 = δ.I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
    IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C' ε h' b1' b2' t' (δ.ψ v s1) (δ.ψ w s2) θ' →
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chE π γ - 1) * m
def GraphFieldBijection.Ind (δ : GraphFieldBijection C C') (Θ : E ≃* E') : Prop := ∀ v : Fin (G.r + 1),
  ∃ (f : π'.ker) (g : Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π),
    (∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f : E')⁻¹ * Θ γ * f ∈ VertexStabiliser₂ G' (δ.I.σ v)) ∧ (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) g ∧
    ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (δ.I.σ v)), (γ' : E') = (f : E')⁻¹ * Θ γ * f → (C v).ConjugatesAction (C' (δ.I.σ v)) g γ γ'
def MkIso (π : E →* Γ) (π' : E' →* Γ) (x : Fin n → π.ker) (x' : Fin n → π'.ker) (Θ : E ≃* E') : Prop :=
  Continuous Θ ∧ (∀ e : E, π' (Θ e) = π e) ∧ ∀ j : Fin n, ∃ f : π'.ker, Θ (x j) = f * x' j * (f : E')⁻¹
end

def MarkedTreeAction : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), Hyp p π α β x →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), G.Good p x g ∧ G.Rig ∧ Nodes π x G.c ∧
      ∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I
def FunAuxiliaryStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (u : ℤ_[p]ˣ), Hyp p π α β x → Hyp p π' α' β' x' →
    G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c → Continuous Θ →
    (∀ y : π.ker, (φ y : E') = Θ y) → MkBy p x x' φ u → ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ G.NatBy p G' φ u I
def GraphVertexProperties : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h) ∧ (g = 0 → E1 G = ⊤) ∧ (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x ↔ k = 0)
def NodalStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (ε : ℕ → Qb p),
    Hyp p π α β x → CurveSurfaceGroup.Eps p ε → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), G.Good p x g ∧ G.Rig ∧ Nodes π x G.c ∧
      IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
      (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h) ∧ (g = 0 → E1 G = ⊤) ∧ (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x ↔ k = 0)
def ActionOnUnionOfTowers : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    HasCurveVertexStabilisers C ε h → ∀ (e : E) (v w : Fin (G.r + 1)), (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) →
      h w = h v ∧ ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T
def KummerCocycleProperties : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J) (ε : ℕ → Qb p)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ℤ_[p]ˣ) (g : ℕ) (c : J), C.IsCurveGaloisGroup ε ι pr y h g → CurveSurfaceGroup.Eps p ε →
    ι.range = pr.ker → MaxCyc (y c) → (∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) →
    (∃ s : C.M, C.Par c s) ∧ (∃! O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O) ∧
    ∀ O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O →
      (∀ e : E, C.KeepsValuationSubring O e ↔ e ∈ Subgroup.normalizer ((Cyc (y c)).map ι : Set E)) ∧
      ∀ s : C.M, C.Par c s → (∃ κ : E → ℤ_[p], C.Kap ε O s κ) ∧ ∀ κ : E → ℤ_[p], C.Kap ε O s κ →
        ContinuousOn κ {e : E | C.KeepsValuationSubring O e} ∧
        (∀ e e' : E, C.KeepsValuationSubring O e → C.KeepsValuationSubring O e' → κ (e * e') = κ e + chG p (pr e) * κ e') ∧
        (∀ (a : ℤ_[p]) (w : F), IsPadicPower₄ p (y c) a w → h * κ (ι w) = a) ∧
        ∀ (s' : C.M) (κ' : E → ℤ_[p]) (ρ : ℕ → Qb p), C.Par c s' → C.Kap ε O s' κ' →
          (C.b c).1.valuation (s' / s - algebraMap (Qb p) C.M (ρ 0)) < 1 → (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) →
          ∃ a : ℤ_[p], ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ, pr e (ρ m) =
            ε m ^ (PadicInt.toZModPow m (κ' e - κ e - (chG p (pr e) - 1) * a)).val * ρ m
def EdgeThicknessClass₃ : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    HasCurveVertexStabilisers C ε h → ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker), Edge G b1.1 b2.1 t →
      St G b1.1 ≤ VertexStabiliser₂ G v ∧ (∀ γ : E, γ ∈ St G b1.1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2.1) ∧
      (St G b1.1).map π = (E1 G).map π ∧ St G b1.1 ⊓ π.ker = (Cyc (G.y b1.1)).map π.ker.subtype ∧
      (∃ s : (C v).M, (C v).Par b1 s) ∧ ∀ (s1 : (C v).M) (s2 : (C w).M), (C v).Par b1 s1 → (C w).Par b2 s2 →
        (∃ θ : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ) ∧ ∀ θ : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ →
          ContinuousOn θ (St G b1.1) ∧ (∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1.1, θ (γ * γ') = θ γ + chE π γ * θ γ') ∧
          (∀ d ∈ Cyc (G.y b1.1), θ d = 0) ∧ ∀ θ' : E → ℤ_[p], IsThicknessCharacter C ε h b1 b2 t s1 s2 θ' →
            ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, θ' γ - θ γ = (chE π γ - 1) * m
def NodalIsomTheoremFixedGraph : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! δ : GraphFieldBijection C C', δ.IsNodalDataIso ε h h' ∧ δ.Ind Θ) ∧
    ∀ δ : GraphFieldBijection C C', δ.IsNodalDataIso ε h h' → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
