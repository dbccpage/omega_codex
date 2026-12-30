import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.EdgeChangeOfParameters

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {δ : Dat p Γ S}

theorem datum_isParameter_at_edge_flag (h : δ.IsProfiniteNodalDatum) {v : Fin (S.r + 1)} (b : S.Fa v) {a : Fin k × Bool} (e : b.1 = Sum.inl a) :
    (δ.X v).Par b (δ.s v b) := by
  obtain ⟨b, rfl⟩ := b
  obtain rfl : b = Sum.inl a := e
  obtain ⟨e, _ | _⟩ := a
  · exact (h.2 e).2.1
  · exact (h.2 e).1

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {A : Grd π.ker S} {ε : ℕ+ → Qb p} {C : Cvs A.gr}

theorem isThicknessClass_datum_edge_flags (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g A.gr)
    {ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M}
    (hθ : ∀ e : Fin k, IsThicknessClass C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e)))
      ((ψ _).symm (δ.s _ (S.fo e))) fun γ : E => δ.θ e (π γ))
    {v w : Fin (S.r + 1)} {b1 : S.Fa v} {b2 : S.Fa w} {t : π.ker} (hE : Edge A.gr b1.1 b2.1 t) {e : Fin k}
    {d : Bool} (he : b1.1 = Sum.inl (e, d)) :
    IsThicknessClass C ε δ.h b1 b2 t ((ψ _).symm (δ.s _ b1)) ((ψ _).symm (δ.s _ b2)) fun γ : E => δ.θ e (π γ) := by
  obtain ⟨b1, rfl⟩ := b1
  obtain ⟨b2, rfl⟩ := b2
  obtain ⟨e0, ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩⟩ := hE
  all_goals
    obtain rfl : e0 = e := congrArg Prod.fst (Sum.inl.inj (e1.symm.trans he))
    change b1 = _ at e1
    change b2 = _ at e2
    subst e1 e2
  · exact hθ e0
  · exact isThicknessClass_swap_flags hS hp hH hG (b1 := S.ft e0) (b2 := S.fo e0) ⟨e0, Or.inl ⟨rfl, rfl, rfl⟩⟩ (hθ e0)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
