import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.Statement

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n} {C : Cvs G} {C' : Cvs G'}
def LcS (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ) : Prop :=
  Legs δ.I ∧ ∀ v : Fin (G.r + 1), ProPCurveIsomorphisms.Semi p σ (δ.ψ v) ∧ h' (δ.I.σ v) = h v ∧
    (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (δ.I.σ v)), (π' γ' : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹ → ∀ z : (C v).M,
      δ.ψ v ((C v).a γ z) = (C' (δ.I.σ v)).a γ' (δ.ψ v z)) ∧
    ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 → ∀ z : (C v).M,
      z ∈ ((C v).b b).1 ↔ δ.ψ v z ∈ ((C' (δ.I.σ v)).b b').1
def CarriesThicknessClassesToTwists (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ)
    (h' : Fin (G'.r + 1) → ℤ_[p]ˣ) : Prop :=
  ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G' (δ.I.σ v))
    (b2' : FlagAtVertex G' (δ.I.σ w)) (t' : π'.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ℤ_[p]) (θ' : E' → ℤ_[p]),
    Edge G b1.1 b2.1 t → Edge G' b1'.1 b2'.1 t' → b1'.1 = δ.I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
    IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C' ε h' b1' b2' t' (δ.ψ v s1) (δ.ψ w s2) θ' →
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, (π' γ' : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹ →
      θ' γ' - chG p σ * θ γ = (chE π γ - 1) * m
def cor (G : CuspidalGraphOfGroups π.ker k n) : Subgroup (padicAbsGaloisGroup p) := (E1 G).map (Γ.subtype.comp π)
def Std (C : Cvs G) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M)
    (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) : Prop := ∀ e : Fin k,
  (C _).Par (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)) (s _ ⟨Sum.inl (e, true), rfl⟩) ∧
  (C _).Par (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)) (s _ ⟨Sum.inl (e, false), rfl⟩) ∧
  IsThicknessCharacter C ε h (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)) (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)) (G.t e)
    (s _ ⟨Sum.inl (e, true), rfl⟩) (s _ ⟨Sum.inl (e, false), rfl⟩) fun γ : E => θ e (π γ)
def IsKummerCocycleOn₂ (B : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ → Qb p) (u : Qb p) (κ : padicAbsGaloisGroup p → ℤ_[p]) : Prop :=
  ∃ ρ : ℕ → Qb p, ρ 0 = u ∧ (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) ∧
    ∀ γ ∈ B, ∀ m : ℕ, γ (ρ m) = ε m ^ (PadicInt.toZModPow m (κ γ)).val * ρ m
def KummerClassesCorrespond (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ)
    (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M) (s' : ∀ v : Fin (G'.r + 1), FlagAtVertex G' v → (C' v).M)
    (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) (θ' : Fin k' → padicAbsGaloisGroup p → ℤ_[p]) : Prop :=
  ∃ (u : GraphFlag k n → Qb p) (κ : GraphFlag k n → padicAbsGaloisGroup p → ℤ_[p]),
    (∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 →
      (∃ a : Fin k × Bool, b.1 = Sum.inl a) → IsKummerCocycleOn₂ (cor G') ε (u b.1) (κ b.1) ∧
        ((C' (δ.I.σ v)).b b').1.valuation
          (δ.ψ v (s v b) / s' _ b' - algebraMap (Qb p) (C' (δ.I.σ v)).M (u b.1)) < 1) ∧
    ∀ (e : Fin k) (e' : Fin k') (d : Bool), δ.I.τ (Sum.inl (e, true)) = Sum.inl (e', d) → ∃ m : ℤ_[p], ∀ γ ∈ cor G,
      θ' e' (σ * γ * σ⁻¹) + h (G.vt e) * κ (Sum.inl (e, true)) (σ * γ * σ⁻¹) +
        h (G.vo e) * κ (Sum.inl (e, false)) (σ * γ * σ⁻¹) - chG p σ * θ e γ = (chG p γ - 1) * m
end

def graphOfGroupsMap₂ {F F' : Type} [Group F] [Group F'] {k n : ℕ} {S : NodalGraphShape k n} (A : Grd F S) (φ : F ≃* F') : Grd F' S where
  D v := (A.D v).map (φ : F →* F')
  y b := φ (A.y b)
  hy b := ⟨A.y b, A.hy b, rfl⟩
  t e := φ (A.t e)
  α v j := ⟨φ (A.α v j), _, (A.α v j).2, rfl⟩
  β v j := ⟨φ (A.β v j), _, (A.β v j).2, rfl⟩
  z v j := ⟨φ (A.z v j), _, (A.z v j).2, rfl⟩
def Emb {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E0 E : Type} [Group E0] [TopologicalSpace E0] [Group E] [TopologicalSpace E]
    (π0 : E0 →* Γ1) (π : E →* Γ) (J : E0 →* E) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Topology.IsOpenEmbedding J ∧
    (∀ z : E0, (π (J z) : padicAbsGaloisGroup p) = π0 z) ∧ ∀ e : E, e ∈ J.range ↔ (π e : padicAbsGaloisGroup p) ∈ Γ1

variable (p)
def ThicknessConditionFormsAgree : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M)
    (s' : ∀ v : Fin (G'.r + 1), FlagAtVertex G' v → (C' v).M) (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) (θ' : Fin k' → padicAbsGaloisGroup p → ℤ_[p]),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → (∀ τ : padicAbsGaloisGroup p, τ ∈ cor G ↔ σ * τ * σ⁻¹ ∈ cor G') →
    LcS δ σ h h' → Std C ε h s θ → Std C' ε h' s' θ' → (CarriesThicknessClassesToTwists δ σ ε h h' ↔ KummerClassesCorrespond δ σ ε h s s' θ θ')
def SemilinearStabiliserIsosGlue : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (σ : padicAbsGaloisGroup p) (u : ℤ_[p]ˣ),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    E1 G = ⊤ → E1 G' = ⊤ → (∀ τ : padicAbsGaloisGroup p, τ ∈ Γ ↔ σ * τ * σ⁻¹ ∈ Γ) → Legs I →
    (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, (π' (Θ v γ) : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹) ∧
      (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 →
        ∃ d : G'.D (I.σ v), IsPadicPower₄ p (yAt G' (I.σ v) b') u (d⁻¹ * φ v (yAt G v b) * d)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧
      (∀ e : E, (π' (Ψ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹
def SemilinearDataIsoIsInduced : Prop := SemilinearStabiliserIsosGlue p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ τ : padicAbsGaloisGroup p, τ ∈ Γ ↔ σ * τ * σ⁻¹ ∈ Γ) → LcS δ σ h h' → CarriesThicknessClassesToTwists δ σ ε h h' →
    ∃ (Θ : E ≃* E') (φ : π.ker ≃* π'.ker), Continuous Θ ∧ (∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) ∧
      (∀ y : π.ker, (φ y : E') = Θ y) ∧ δ.Ind Θ ∧ G.NatBy p G' φ (chG p σ) δ.I
def IsosDifferByInnerAut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (Θ Θ1 : E ≃* E'),
    Hyp p π α β x → Hyp p π' α' β' x' → G.Good p x g → Nodes π x G.c → G'.Good p x' g' → Nodes π' x' G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → Continuous Θ → Continuous Θ1 →
    (∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) → (∀ e : E, (π' (Θ1 e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) →
    δ.Ind Θ → δ.Ind Θ1 → ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹
def Desc_Cut : Prop := ∀ (Γ Γ1 : Subgroup (padicAbsGaloisGroup p)) (E0 : Type) [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0] [CompactSpace E0] [T2Space E0]
    [TotallyDisconnectedSpace E0] (π0 : E0 →* Γ1)
    (R : MulAut E0 → Γ → Prop), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → IsOpen (Γ1 : Set (padicAbsGaloisGroup p)) → Γ1 ≤ Γ →
    Continuous π0 → Function.Surjective π0 → (∀ f : π0.ker, (∀ z : E0, (f : E0) * z = z * f) → f = 1) →
    (∀ (Θ : MulAut E0) (s : Γ), R Θ s → Continuous Θ ∧ ∀ z : E0, (π0 (Θ z) : padicAbsGaloisGroup p) = s * π0 z * (s : padicAbsGaloisGroup p)⁻¹) →
    (∀ s : Γ, ∃ Θ : MulAut E0, R Θ s) →
    (∀ (Θ Θ' : MulAut E0) (s s' : Γ), R Θ s → R Θ' s' → R (Θ * Θ') (s * s')) →
    (∀ (z : E0) (s : Γ), (s : padicAbsGaloisGroup p) = π0 z → R (MulAut.conj z) s) →
    (∀ Θ : MulAut E0, R Θ 1 → ∃ f : π0.ker, Θ = MulAut.conj (f : E0)) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (J : E0 →* E), Emb π0 π J ∧
      ∀ e : E, ∃ Θ : MulAut E0, R Θ (π e) ∧ ∀ z : E0, J (Θ z) = e * J z * e⁻¹
def Tr_Cut : Prop := ∀ (Γ Γ1 : Subgroup (padicAbsGaloisGroup p)) (E0 : Type) [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0] [CompactSpace E0] [T2Space E0]
    [TotallyDisconnectedSpace E0] (π0 : E0 →* Γ1) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (J : E0 →* E) (g n k : ℕ)
    (α β : Fin g → π0.ker) (x : Fin n → π0.ker) (S : NodalGraphShape k n) (A : Grd π0.ker S) (φ : π0.ker ≃* π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Emb π0 π J → (∀ y : π0.ker, (φ y : E) = J y) → Hyp p π0 α β x →
    A.gr.Good p x g → Nodes π0 x A.gr.c →
    (∀ e : E, MkBy p (fun j : Fin n => φ (x j)) (fun j : Fin n => φ (x j)) (MulAut.conjNormal e) (chE π e)) →
    Hyp p π (fun i : Fin g => φ (α i)) (fun i : Fin g => φ (β i)) (fun j : Fin n => φ (x j)) ∧
      (graphOfGroupsMap₂ A φ).gr.Good p (fun j : Fin n => φ (x j)) g ∧ Nodes π (fun j : Fin n => φ (x j)) (graphOfGroupsMap₂ A φ).gr.c
def CurvesPassToLargerExtension : Prop := p ≠ 2 → ∀ (Γ Γ1 : Subgroup (padicAbsGaloisGroup p)) (E0 : Type) [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0] [CompactSpace E0] [T2Space E0]
    [TotallyDisconnectedSpace E0] (π0 : E0 →* Γ1) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (J : E0 →* E) (g n k : ℕ)
    (α β : Fin g → π0.ker) (x : Fin n → π0.ker) (S : NodalGraphShape k n) (A : Grd π0.ker S) (φ : π0.ker ≃* π.ker)
    (ε : ℕ → Qb p) (C : Cvs A.gr) (h : Fin (S.r + 1) → ℤ_[p]ˣ),
    Emb π0 π J → (∀ y : π0.ker, (φ y : E) = J y) → Hyp p π0 α β x → A.gr.Good p x g → Nodes π0 x A.gr.c →
    Hyp p π (fun i : Fin g => φ (α i)) (fun i : Fin g => φ (β i)) (fun j : Fin n => φ (x j)) →
    (graphOfGroupsMap₂ A φ).gr.Good p (fun j : Fin n => φ (x j)) g → Nodes π (fun j : Fin n => φ (x j)) (graphOfGroupsMap₂ A φ).gr.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → E1 A.gr = ⊤ → E1 (graphOfGroupsMap₂ A φ).gr = J.range →
    (∀ (v : Fin (S.r + 1)) (z : E0), z ∈ VertexStabiliser₂ A.gr v ↔ J z ∈ VertexStabiliser₂ (graphOfGroupsMap₂ A φ).gr v) ∧
    ∃ (C' : Cvs (graphOfGroupsMap₂ A φ).gr) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (C' v).M)
      (T : ∀ v : Fin (S.r + 1), Fx (C v).π ≃+* Fx (C' v).π), HasCurveVertexStabilisers C' ε h ∧
      (∀ v : Fin (S.r + 1), ProPCurveIsomorphisms.Semi p 1 (ψ v) ∧ (C v).OverT (C' v) (ψ v) (T v) ∧
        (∀ (γ : VertexStabiliser₂ A.gr v) (γ' : VertexStabiliser₂ (graphOfGroupsMap₂ A φ).gr v), (γ' : E) = J γ → (C v).ConjugatesAction (C' v) (T v) γ γ') ∧
        ∀ (c : S.Fa v) (z : (C v).M), z ∈ ((C v).b c).1 ↔ ψ v z ∈ ((C' v).b c).1) ∧
      ∀ (e : Fin k) (s1 : (C (S.vt e)).M) (s2 : (C (S.vo e)).M) (θ : E0 → ℤ_[p]) (θ' : E → ℤ_[p]),
        (∀ z : E0, θ' (J z) = θ z) → IsThicknessCharacter C ε h (S.ft e) (S.fo e) (A.t e) s1 s2 θ →
        IsThicknessCharacter C' ε h (S.ft e) (S.fo e) ((graphOfGroupsMap₂ A φ).t e) (ψ _ s1) (ψ _ s2) θ'

end
end AbsoluteGrothendieck.MarkedExtensionEquivalence
