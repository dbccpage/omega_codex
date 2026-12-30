import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CentralSubgroup

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem ps_lift (hF : IsFreeProP p (⊤ : Subgroup F)) {P : Type} [Group P] [Finite P] (hp : IsPGroup p P)
    (N : Subgroup P) [N.Normal] (ψ : F →* P ⧸ N) (hψ : IsLocallyConstant ψ) :
    ∃ ψ₁ : F →* P, IsLocallyConstant ψ₁ ∧ ∀ f, ((ψ₁ f : P) : P ⧸ N) = ψ f := by
  obtain ⟨h, a, ha⟩ := hF
  have hs := QuotientGroup.mk_surjective (s := N)
  obtain ⟨t, ⟨ht, hta⟩, -⟩ := ha P hp fun i => Function.surjInv hs (ψ (a i))
  obtain ⟨t', -, hu⟩ := ha (P ⧸ N) (hp.to_quotient N) fun i => ψ (a i)
  have e1 := hu ((QuotientGroup.mk' N).comp t) ⟨ht.comp _, fun i => by
    simp only [MonoidHom.comp_apply, hta, QuotientGroup.mk'_apply]
    exact Function.surjInv_eq hs _⟩
  have e2 := hu (ψ.comp (⊤ : Subgroup F).subtype)
    ⟨hψ.comp_continuous continuous_subtype_val, fun i => rfl⟩
  let ι : F →* (⊤ : Subgroup F) := (MonoidHom.id F).codRestrict ⊤ fun f => Subgroup.mem_top f
  refine ⟨t.comp ι, ht.comp_continuous (continuous_id.subtype_mk _), fun f => ?_⟩
  have := DFunLike.congr_fun (e1.trans e2.symm) (ι f)
  exact this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
