import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.EdgeClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Classification.EdgeParameterChange

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {δ : NodalCurveGraphOfGroups.Dat p Γ S}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {A : Grd π.ker S} {ε : ℕ+ → Qb p} {C : Cvs A.gr}

def DatumRealisedOnCurves (A : Grd π.ker S) (C : Cvs A.gr) (ε : ℕ+ → Qb p) (δ : NodalCurveGraphOfGroups.Dat p Γ S) : Prop :=
  ∃ ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M,
    (∀ v : Fin (S.r + 1), IdentifiesCurve (C v) (δ.X v) (π.comp (VertexStabiliser₂ A.gr v).subtype) (ψ v)) ∧
    ∀ e : Fin k, IsThicknessClass C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e))) ((ψ _).symm (δ.s _ (S.fo e)))
      fun γ : E => δ.θ e (π γ)

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem edgeClasses_scl_of_real (h : NodalCurveGraphOfGroups.Real A C ε δ) (u : ProfiniteInt₂ˣ) : DatumRealisedOnCurves A C ε (scale₃ δ u) := by
  obtain ⟨-, ψ, r1, r2⟩ := h
  refine ⟨ψ, r1, fun e => ?_⟩
  obtain ⟨O1, O2, κ1, κ2, a1, a2, a3, a4, a5⟩ := r2 e
  refine ⟨O1, O2, κ1, κ2, a1, a2, a3, a4, fun γ γ' b c => ?_⟩
  have := a5 γ γ' b c
  simp only [Units.val_mul] at this ⊢
  rw [this]
  ring

theorem ok_scl (h : δ.IsProfiniteNodalDatum) (u : ProfiniteInt₂ˣ) : (scale₃ δ u).IsProfiniteNodalDatum :=
  ⟨h.1, fun e => ⟨(h.2 e).1, (h.2 e).2.1, continuous_const.mul (h.2 e).2.2.1, fun σ τ => by
    change (u : ProfiniteInt₂) * δ.θ e (σ * τ) = u * δ.θ e σ + chA p σ * (u * δ.θ e τ)
    rw [(h.2 e).2.2.2]
    ring⟩⟩

theorem thicknessClass_of_datum_on_edge (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g A.gr)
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
  · exact thicknessClass_swap_flags hS hp hH hG (b1 := S.ft e0) (b2 := S.fo e0) ⟨e0, Or.inl ⟨rfl, rfl, rfl⟩⟩ (hθ e0)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
