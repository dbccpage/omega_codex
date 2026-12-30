import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  top : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p
  isom : ProPCurveIsomorphisms.GroupIsoFromFieldIsoPosCusps p
  plc : ProPCurveIsomorphisms.Plc_Cut p
  fn : ProPCurveIsomorphisms.Fun_Cut p
  pow : CurveSurfaceGroup.Pow_Cut p
  grp : CurveSurfaceGroup.CurveGroupExists p
  mk' : CurveSurfaceGroup.Mk_Cut p
  sec : CurveSurfaceGroup.Sec_Cut p
  rho : CurveSurfaceGroup.Rho_Cut p

def Stab_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → G.Rig ∧
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ b : GraphFlag k n, IsClosed (St G b : Set E) ∧ St G b ≤ VertexStabiliser₂ G (G.vx b) ∧ (St G b).map π = (E1 G).map π ∧
      St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype ∧ MaxCyc (G.y b) ∧
      (∀ γ ∈ St G b, IsPadicPower₄ p (G.y b) (chE π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b) ∧
    ∀ (b1 b2 : GraphFlag k n) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2
def CvH {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] [TopologicalSpace E]
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (g : ℕ) : Prop :=
  Continuous ι ∧ Function.Injective ι ∧ Continuous pr ∧ IsOpen (pr.range : Set (padicAbsGaloisGroup p)) ∧ ι.range = pr.ker ∧
    ProP p F ∧ ∃ (m : ℕ) (α β : Fin g → F) (z : Fin m → F) (ev : Fin m ≃ J), MarkSys p α β z ∧
      ∀ j : Fin m, ConjCyc (y (ev j)) (z j)
def ExtensionIsoFromTowers₂ : Prop := In p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ℤ_[p]ˣ) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (J' : Type) (C' : Cv p F' E' J')
    (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (y' : J' → F') (h' : ℤ_[p]ˣ) (g' : ℕ) (ε : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E') (φ : F ≃* F') (τ : J ≃ J') (u : ℤ_[p]), CurveSurfaceGroup.Eps p ε →
    C.IsCurveGaloisGroup ε ι pr y h g → CvH p ι pr y g → C'.IsCurveGaloisGroup ε ι' pr' y' h' g' → CvH p ι' pr' y' g' → Continuous Θ →
    (∀ d : F, Θ (ι d) = ι' (φ d)) → (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) →
    (∀ c : J, ∃ f : F', IsPadicPower₄ p (y' (τ c)) u (f⁻¹ * φ (y c) * f)) →
    (h : ℤ_[p]) * u = h' * chG p σ ∧ ∃ (ψ : C.M ≃+* C'.M) (T : Fx C.π ≃+* Fx C'.π), ProPCurveIsomorphisms.Semi p σ ψ ∧
      C.OverT C' ψ T ∧ (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧
      (∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b (τ c)).1) ∧
      ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d))) → T1 = T
def CurveIsoLiftsToExtensions₂ : Prop := In p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ℤ_[p]ˣ) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (J' : Type) (C' : Cv p F' E' J')
    (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (y' : J' → F') (g' : ℕ) (ε : ℕ → Qb p)
    (ψ : C.M ≃+* C'.M) (τ : J ≃ J'), CurveSurfaceGroup.Eps p ε →
    C.IsCurveGaloisGroup ε ι pr y h g → CvH p ι pr y g → C'.IsCurveGaloisGroup ε ι' pr' y' h g' → CvH p ι' pr' y' g' → pr.range = pr'.range →
    ProPCurveIsomorphisms.Semi p 1 ψ → (∀ (e : E) (e' : E'), pr e = pr' e' → ∀ z : C.M, ψ (C.a e z) = C'.a e' (ψ z)) →
    (∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b (τ c)).1) →
    ∃ (T : Fx C.π ≃+* Fx C'.π) (Θ : E ≃* E') (φ : F ≃* F'), C.OverT C' ψ T ∧ Continuous Θ ∧ Continuous φ ∧
      (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧ (∀ d : F, Θ (ι d) = ι' (φ d)) ∧ (∀ e : E, pr' (Θ e) = pr e) ∧
      ∀ c : J, IsConj (φ (y c)) (y' (τ c))
def Crv_Cut : Prop := In p → Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p),
    Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), HasCurveVertexStabilisers C ε h

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
