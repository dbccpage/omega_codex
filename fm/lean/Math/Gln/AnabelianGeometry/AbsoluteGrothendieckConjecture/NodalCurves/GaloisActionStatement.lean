import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.LocalToGlobalStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n}
def CarriesVertexGroupInducing (C : Cvs G) (e : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M) : Prop :=
  (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) ∧ ∃ T : Fx (C v).π ≃+* Fx (C w).π,
    (C v).SemiT (C w) (π e) T ∧ (C v).OverT (C w) A T ∧ ∀ (d : G.D v) (d' : G.D w),
      ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T (inc G v d) (inc G w d')
def GraphFieldBijection.Eqv {C : Cvs G} {C' : Cvs G'} (δ : GraphFieldBijection C C') : Prop :=
  ∀ (e : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M), CarriesVertexGroupInducing C e v w A →
    ∃ (e' : E') (A' : (C' (δ.I.σ v)).M ≃+* (C' (δ.I.σ w)).M), π' e' = π e ∧ CarriesVertexGroupInducing C' e' (δ.I.σ v) (δ.I.σ w) A' ∧
      ∀ z : (C v).M, δ.ψ w (A z) = A' (δ.ψ v z)
end

def ActionOnCurveDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), Hyp p π α β x → G.Good p x g → Nodes π x G.c → CurveSurfaceGroup.Eps p ε →
    HasCurveVertexStabilisers C ε h → ∀ s : Γ, ∃ (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M), Legs I ∧
      (∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ (∃ e : E, π e = s ∧ CarriesVertexGroupInducing C e v (I.σ v) (A v)) ∧
        (∀ (e : E) (w : Fin (G.r + 1)) (B : (C v).M ≃+* (C w).M), π e = s → CarriesVertexGroupInducing C e v w B → w = I.σ v ∧ HEq B (A v)) ∧
        ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G (I.σ v)), b'.1 = I.τ b.1 → ∀ z : (C v).M,
          z ∈ ((C v).b b).1 ↔ A v z ∈ ((C (I.σ v)).b b').1) ∧
      ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G (I.σ v))
        (b2' : FlagAtVertex G (I.σ w)) (t' : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ θ' : E → ℤ_[p]),
        Edge G b1.1 b2.1 t → Edge G b1'.1 b2'.1 t' → b1'.1 = I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
        IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C ε h b1' b2' t' (A v s1) (A w s2) θ' →
        ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = s * π γ * s⁻¹ →
          θ' γ' - chG p s * θ γ = (chE π γ - 1) * m
def NodalIsomTheorem : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! δ : GraphFieldBijection C C', δ.IsNodalDataIso ε h h' ∧ δ.Eqv ∧ δ.Ind Θ) ∧
    ∀ δ : GraphFieldBijection C C', δ.IsNodalDataIso ε h h' → δ.Eqv → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

def StabiliserIsosGlueToFlagFixing : Prop := Stab_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → IsConj (φ v (yAt G v b)) (yAt G' (I.σ v) b')) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧ (∀ e : E1 G, π' (Ψ e) = π e) ∧
      (∀ (j : Fin n) (e : E1 G), (e : E) = x j → ∃ f : π'.ker, (Ψ e : E') = f * x' j * (f : E')⁻¹) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
