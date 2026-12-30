import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.Defs

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DatumRealizedByMarkedExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (δ : GaloisNodalDatum p Γ S) (ε : ℕ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → S.IsStableConnectedWithLeg → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
      (A : Grd π.ker S) (C : Cvs A.gr) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M),
      Hyp p π α β x ∧ A.gr.Good p x g ∧ Nodes π x A.gr.c ∧ (∀ e : E, e ∈ E1 A.gr ↔ π e ∈ δ.core) ∧ RealizesGaloisNodalDatum A C ε δ ψ
def MarkedExtensionHasDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : NodalGraphShape k n) (A : Grd π.ker S) (ε : ℕ → Qb p),
    Hyp p π α β x → A.gr.Good p x g → Nodes π x A.gr.c → CurveSurfaceGroup.Eps p ε →
    S.IsStableConnectedWithLeg ∧ ∃ (C : Cvs A.gr) (δ : GaloisNodalDatum p Γ S) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M),
      δ.IsTwistedLogPoint ε ∧ RealizesGaloisNodalDatum A C ε δ ψ
def MarkedExtensionFullyFaithful : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (S : NodalGraphShape k n) (S' : NodalGraphShape k' n) (A : Grd π.ker S)
    (A' : Grd π'.ker S') (ε : ℕ → Qb p) (C : Cvs A.gr) (C' : Cvs A'.gr) (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S')
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M) (ψ' : ∀ v : Fin (S'.r + 1), (C' v).M ≃+* (δ'.X v).M),
    Hyp p π α β x → Hyp p π' α' β' x' → A.gr.Good p x g → Nodes π x A.gr.c → A'.gr.Good p x' g' →
    Nodes π' x' A'.gr.c → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε → δ'.IsTwistedLogPoint ε → RealizesGaloisNodalDatum A C ε δ ψ → RealizesGaloisNodalDatum A' C' ε δ' ψ' →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! μ : Mor δ.X δ'.X, IsMor ε δ δ' μ ∧ (μ.di C C' ψ ψ').Ind Θ) ∧
    ∀ μ : Mor δ.X δ'.X, IsMor ε δ δ' μ → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ (μ.di C C' ψ ψ').Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 →
        ((μ.di C C' ψ ψ').Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ComparisonStatement : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ)
    (E'' : Type) [Group E''] [TopologicalSpace E''] [IsTopologicalGroup E''] [CompactSpace E''] [T2Space E'']
    [TotallyDisconnectedSpace E''] (π'' : E'' →* Γ) (n k k' k'' : ℕ) (x : Fin n → π.ker) (x' : Fin n → π'.ker) (x'' : Fin n → π''.ker)
    (S : NodalGraphShape k n) (S' : NodalGraphShape k' n) (S'' : NodalGraphShape k'' n) (A : Grd π.ker S) (A' : Grd π'.ker S') (A'' : Grd π''.ker S'')
    (C : Cvs A.gr) (C' : Cvs A'.gr) (C'' : Cvs A''.gr) (X : Fam p S) (X' : Fam p S') (X'' : Fam p S'')
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (X v).M) (ψ' : ∀ v : Fin (S'.r + 1), (C' v).M ≃+* (X' v).M)
    (ψ'' : ∀ v : Fin (S''.r + 1), (C'' v).M ≃+* (X'' v).M),
    MkIso π π x x (MulEquiv.refl E) ∧ ((Mor.refl X).di C C ψ ψ).Ind (MulEquiv.refl E) ∧
    ∀ (Θ : E ≃* E') (Θ' : E' ≃* E''), MkIso π π' x x' Θ → MkIso π' π'' x' x'' Θ' →
      MkIso π' π x' x Θ.symm ∧ MkIso π π'' x x'' (Θ.trans Θ') ∧ ∀ (μ : Mor X X') (μ' : Mor X' X''),
        (μ.di C C' ψ ψ').Ind Θ → (μ'.di C' C'' ψ' ψ'').Ind Θ' → ((μ.trans μ').di C C'' ψ ψ'').Ind (Θ.trans Θ')
def NodalDataFormGroupoid : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (n k k' k'' : ℕ) (S : NodalGraphShape k n) (S' : NodalGraphShape k' n) (S'' : NodalGraphShape k'' n)
    (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S') (δ'' : GaloisNodalDatum p Γ S'') (ε : ℕ → Qb p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    S.IsStableConnectedWithLeg → S'.IsStableConnectedWithLeg → S''.IsStableConnectedWithLeg → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε → δ'.IsTwistedLogPoint ε → δ''.IsTwistedLogPoint ε → IsMor ε δ δ (Mor.refl δ.X) ∧
    ∀ μ : Mor δ.X δ'.X, IsMor ε δ δ' μ →
      (∃ ν : Mor δ'.X δ.X, IsMor ε δ' δ ν ∧ μ.trans ν = Mor.refl δ.X ∧ ν.trans μ = Mor.refl δ'.X) ∧
      ∀ μ' : Mor δ'.X δ''.X, IsMor ε δ' δ'' μ' → IsMor ε δ δ'' (μ.trans μ')
def ExistsCompleteCurveInstance : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (d : Qb p) (ε : ℕ → Qb p) (h : ℤ_[p]ˣ), d ≠ 0 →
    (∀ γ : Γ, (γ : padicAbsGaloisGroup p) d = d ∨ (γ : padicAbsGaloisGroup p) d = -d) → CurveSurfaceGroup.Eps p ε →
    ∃ (S : NodalGraphShape 1 1) (δ : GaloisNodalDatum p Γ S), S.IsStableConnectedWithLeg ∧ S.r = 0 ∧ (∀ v : Fin (S.r + 1), S.gv v = 0 ∧ δ.h v = h) ∧ δ.IsTwistedLogPoint ε ∧
      ∀ γ : Γ, γ ∈ δ.core ↔ (γ : padicAbsGaloisGroup p) d = d
def ExistsMarkedExtensionInstance : Prop := p ≠ 2 →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* (⊤ : Subgroup (padicAbsGaloisGroup p))) (α β : Fin 1 → π.ker) (x : Fin 1 → π.ker)
      (G : CuspidalGraphOfGroups π.ker 1 1), Hyp p π α β x ∧ G.Good p x 1 ∧ Nodes π x G.c ∧ E1 G ≠ ⊤

end
end AbsoluteGrothendieck.MarkedExtensionEquivalence
