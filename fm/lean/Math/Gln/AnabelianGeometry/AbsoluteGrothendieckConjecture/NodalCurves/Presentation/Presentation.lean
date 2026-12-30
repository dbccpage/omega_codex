import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CentralCorrection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CharacterLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pres_main : Pres_Cut p := by
  intro F _ _ _ _ _ _ g n α β x k G hP hM hS hC hN
  have key : ∀ (N : ℕ) (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P = N →
      ∀ (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v, IsLocallyConstant (φ v)) →
      G.Cmp φ s → ∃ a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧
        G.Over φ s a.1 a.2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro P _ _ hp hcard φ s hφ hCmp
    rcases subsingleton_or_nontrivial P with hP1 | hP1
    · exact ⟨(1, 1), IsLocallyConstant.of_constant _ (fun _ _ => Subsingleton.elim _ _), rfl,
        fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨z₀, hzc, hzo⟩ := ps_center hp
    have := ps_zpow_normal hzc
    have hQ : Nat.card (P ⧸ Subgroup.zpowers z₀) < N := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z₀)
      rw [Nat.card_zpowers, hzo, hcard] at h1
      have h2 : 0 < Nat.card (P ⧸ Subgroup.zpowers z₀) := Nat.card_pos
      have h3 := (Fact.out : p.Prime).two_le
      rw [h1]
      nlinarith
    obtain ⟨a, ha1, ha0, haO⟩ := ih _ hQ (P ⧸ Subgroup.zpowers z₀) (hp.to_quotient _) rfl
      (fun v => (QuotientGroup.mk' _).comp (φ v)) (fun e => (s e : P ⧸ Subgroup.zpowers z₀))
      (fun v => (hφ v).comp _) (fun e => by
        have := congrArg (QuotientGroup.mk' (Subgroup.zpowers z₀)) (hCmp e)
        simp only [map_mul, map_inv, map_one] at this
        simpa [MonoidHom.comp_apply] using this)
    obtain ⟨ψ₁, hψ₁, hψ₁e⟩ := ps_lift (AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hM) hp (Subgroup.zpowers z₀) a.1 ha1
    have hs := QuotientGroup.mk_surjective (s := Subgroup.zpowers z₀)
    classical
    let q₁ : Fin (G.r + 1) → P := fun v => if v = 0 then 1 else Function.surjInv hs (a.2 v)
    have hq₁ : ∀ v, ((q₁ v : P) : P ⧸ Subgroup.zpowers z₀) = a.2 v := fun v => by
      by_cases hv : v = 0
      · simp only [q₁, hv, if_true, QuotientGroup.mk_one, ha0]
      · simp only [q₁, hv, if_false]
        exact Function.surjInv_eq hs _
    refine exists_over_of_central_defect hP hM G hS hC hN hzc hzo φ s hφ hCmp ψ₁ hψ₁ q₁ (by simp [q₁]) (fun v d => ?_)
      (fun e => ?_)
    · apply QuotientGroup.eq.1
      rw [hψ₁e, haO.1 v d, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq₁]
      rfl
    · apply QuotientGroup.eq.1
      rw [hψ₁e, haO.2 e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq₁, hq₁]
  intro P _ _ hp φ s hφ hCmp
  obtain ⟨a, ha⟩ := key _ P hp rfl φ s hφ hCmp
  exact ⟨a, ha, fun a' ha' => over_unique_of_connected G hC φ s a' a ha'.1 ha.1 ha'.2.1 ha.2.1 ha'.2.2 ha.2.2⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
