import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspMarking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weight_one_form_eq_zero_of_one_cusp_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (hn : X.P.n = 1) (hV : M.V = ⊤) 
    (hf : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0) (y : M.up.V)
    (hy : M.up.ab (y : X.P.F) = 0) (φ : M.up.V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.P.ρ M.up.V 1) : φ y = 0 := by
  obtain ⟨H, h1, h2, ⟨h3, h4⟩, h5⟩ := hφ
  have hm : ∀ u : X.P.F, u ∈ M.up.V := fun u => (M.hV u).2 (hV ▸ trivial)
  let F : X.P.F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun u => Multiplicative.ofAdd (φ ⟨u, hm u⟩))
    fun u v => by rw [← ofAdd_add, ← h4]; rfl
  have hc : Continuous fun u : X.P.F => φ ⟨u, hm u⟩ := h3.comp (continuous_id.subtype_mk _)
  have hR : ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x ≤ F.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
      (isClosed_eq (continuous_ofAdd.comp hc) continuous_const)
    rintro _ ⟨c, rfl⟩
    obtain ⟨α', β', y', hM, -, c', hc'⟩ := exists_markSys_one_cusp hn M.up.V (eq_top_iff.mpr fun u _ => hm u) X.P.hyp.2.1
    have := additive_cusp_eq_zero_of_rel_eq_one hM.2.2.1 φ h4
    have hcc : c = c' := Fin.ext (by have := c.2; have := c'.2; omega)
    show Multiplicative.ofAdd (φ ⟨_, _⟩) = 1
    rw [show (⟨X.P.x c, hm _⟩ : M.up.V) = y' 0 from Subtype.ext (hcc ▸ hc'.symm), this]
    rfl
  have hE : ∀ u v : X.P.F, X.pr u = X.pr v → φ ⟨u, hm u⟩ = φ ⟨v, hm v⟩ := fun u v huv => by
    have := hR ((X.pr_ker (u⁻¹ * v)).1 (by rw [map_mul, map_inv, huv, inv_mul_cancel]))
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  let r : X.F → X.P.F := Function.surjInv X.pr_surjective₅
  have hr : ∀ v, X.pr (r v) = v := Function.surjInv_eq X.pr_surjective₅
  have hq : IsQuotientMap X.pr := (X.pr_cont.isClosedMap).isQuotientMap X.pr_cont X.pr_surjective₅
  have hc' : Continuous fun v : X.F => φ ⟨r v, hm _⟩ := hq.continuous_iff.mpr (by
    convert hc using 1
    funext u
    exact hE _ _ (hr _))
  have hw : (fun v : M.V => φ ⟨r v, hm _⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
    refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).1 (h2 hτ), ⟨hc'.comp continuous_subtype_val, fun u v => ?_⟩,
      fun σ hσ u hu => ?_⟩
    · rw [← h4]
      exact hE _ _ (by simp [hr])
    · rw [← h5 ⟨σ, h2 hσ⟩ hσ ⟨r u, hm _⟩ (hm _)]
      exact hE _ _ (by rw [hr, X.pr_eq ⟨σ, h2 hσ⟩ σ rfl, hr])
  have := hf ⟨X.pr y, (M.hV _).1 y.2⟩ ((M.hab _ y.2).symm.trans hy) _ hw
  exact (hE _ _ (hr _)).symm.trans this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
