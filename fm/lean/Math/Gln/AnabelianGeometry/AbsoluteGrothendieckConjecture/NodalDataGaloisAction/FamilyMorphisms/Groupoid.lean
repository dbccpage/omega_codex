import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.IntermediateStatements

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k k' k'' k''' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n} {S'' : NodalGraphShape k'' n}
  {S''' : NodalGraphShape k''' n} {X : Fam p S} {X' : Fam p S'} {X'' : Fam p S''} {X''' : Fam p S'''}

theorem familyHom_ext {μ ν : Mor X X'} (hσ : μ.σ = ν.σ) (hτ : μ.τ = ν.τ)
    (hψ : ∀ (v : Fin (S.r + 1)) (w : Fin (S'.r + 1)) (h : μ.σ v = w) (h' : ν.σ v = w) (z : (X v).M),
      μ.ψ v w h z = ν.ψ v w h' z) : μ = ν := by
  obtain ⟨σ, τ, a, b, ψ⟩ := μ
  obtain ⟨σ', τ', a', b', ψ'⟩ := ν
  simp only at hσ hτ hψ
  subst hσ hτ
  congr
  funext v w h
  exact RingEquiv.ext fun z => hψ v w h h z

def familyHomInv (μ : Mor X X') : Mor X' X where
  σ := μ.σ.symm
  τ := μ.τ.symm
  hvx b := by
    rw [Equiv.eq_symm_apply, ← μ.hvx, Equiv.apply_symm_apply]
  hfl b := by
    rw [Equiv.symm_apply_eq, μ.hfl, Equiv.apply_symm_apply]
  ψ v w h := (μ.ψ w v (by subst h; exact μ.σ.apply_symm_apply v)).symm

theorem familyHom_refl_trans (μ : Mor X X') : (Mor.refl X).trans μ = μ :=
  familyHom_ext rfl rfl fun v w h h' z => by rfl

theorem familyHom_trans_refl (μ : Mor X X') : μ.trans (Mor.refl X') = μ :=
  familyHom_ext rfl rfl fun v w h h' z => by subst h'; rfl

theorem familyHom_trans_assoc (μ : Mor X X') (μ' : Mor X' X'') (μ'' : Mor X'' X''') :
    (μ.trans μ').trans μ'' = μ.trans (μ'.trans μ'') :=
  familyHom_ext rfl rfl fun v w h h' z => by rfl

theorem familyHom_trans_familyHomInv (μ : Mor X X') : μ.trans (familyHomInv μ) = Mor.refl X :=
  familyHom_ext (Equiv.self_trans_symm _) (Equiv.self_trans_symm _) fun v w h h' z => by
    subst h'
    show (μ.ψ v (μ.σ v) _).symm (μ.ψ v (μ.σ v) rfl z) = z
    exact (μ.ψ v (μ.σ v) rfl).symm_apply_apply z

theorem inv_trans (μ : Mor X X') : (familyHomInv μ).trans μ = Mor.refl X' :=
  familyHom_ext (Equiv.symm_trans_self _) (Equiv.symm_trans_self _) fun v w h h' z => by
    subst h'
    show μ.ψ (μ.σ.symm v) v h ((μ.ψ (μ.σ.symm v) v _).symm z) = z
    exact (μ.ψ (μ.σ.symm v) v h).apply_symm_apply z

theorem familyHomInv_familyHomInv (μ : Mor X X') : familyHomInv (familyHomInv μ) = μ :=
  familyHom_ext rfl rfl fun v w h h' z => by rfl

end
end AbsoluteGrothendieck.MarkedExtensionEquivalence
