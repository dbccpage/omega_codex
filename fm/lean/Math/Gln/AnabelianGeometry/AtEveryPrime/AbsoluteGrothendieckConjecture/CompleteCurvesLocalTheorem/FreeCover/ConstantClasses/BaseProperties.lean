import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.BaseProperties
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.FoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.LinearFormNorms

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Bp
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem base_subfield_le_gaussField_atEveryPrime {x : s.G.CC} (hx : x ∈ s.S.K') : x ∈ s.G.FF := s.hF ▸ s.S.C_le_F' (s.S.K'_le_C hx)

theorem smul_embedding_eq_embedding_res_smul_atEveryPrime (σ : s.Γ) (a : ℂ_[p]) : σ • s.G.io a = s.G.io (s.O.res σ • a) := by
  rw [← s.io_eq, s.O.io_equiv]

theorem beta_eq_sum_single₃_atEveryPrime (a : M.B) : s.β a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.β (Pi.single i 1) :=
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Sn.beta_eq_sum_mul_beta_single s.G.io _ s.c s.ht.2.2.1 a

theorem gamma_eq_sum_single_atEveryPrime (a : M.B) : s.γ a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.γ (Pi.single i 1) := by
  simp only [SrcAtEveryPrime.γ, AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Sn.toV_single_one₂]
  simp_rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (s.up _) (s.ht.2.2.2.1 _) (toV p a), map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i) = algebraMap ℚ_[p] ℂ_[p] (toV p a i) := rfl
  rw [this]
  ring

theorem beta_latticeAction_eq_cyclotomic_mul_smul_atEveryPrime (σ : s.Γ) (a : M.B) : s.β (s.actB σ a) = s.ck σ * σ • s.β a := by
  simp only [SrcAtEveryPrime.β, beta, Finset.smul_sum, Finset.mul_sum, smul_mul', s.θ_fix, smul_embedding_eq_embedding_res_smul_atEveryPrime, s.actB_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.ht.2.2.2.2.2.1 _ (s.O.res_mem σ), map_mul, rankOneBaseCp_iota_eq_zc, SrcAtEveryPrime.ck, s.O.chi_eq]
  ring

theorem gamma_latticeAction_eq_smul_atEveryPrime (σ : s.Γ) (a : M.B) : s.γ (s.actB σ a) = σ • s.γ a := by
  simp only [SrcAtEveryPrime.γ, Finset.smul_sum, smul_mul', s.θ_fix, smul_embedding_eq_embedding_res_smul_atEveryPrime, s.actB_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.ht.2.2.2.2.2.2.1 _ (s.O.res_mem σ), s.S.K'_fix σ _ (s.S.vr'_mem _)]

theorem res_eq_one_of_mem_delta_atEveryPrime {σ : s.Γ} (hσ : σ ∈ s.S.De) : s.O.res σ = 1 := by
  refine Subtype.ext (padicAbsGalois_eq_one_of_forall_smul_eq _ fun x => s.G.io.injective ?_)
  exact (smul_embedding_eq_embedding_res_smul_atEveryPrime s σ x).symm.trans (hσ _ (s.hF ▸ pointMap_io_mem_FF s.G x))

theorem latticeAction_eq_one_of_mem_delta_atEveryPrime {σ : s.Γ} (hσ : σ ∈ s.S.De) : s.actB σ = 1 := by
  refine LinearEquiv.ext fun a => funext fun i => Subtype.ext (congrFun (?_ : toV p _ = toV p _) i)
  rw [s.actB_eq, res_eq_one_of_mem_delta_atEveryPrime s hσ]
  show OpenInertiaAction.fn s.act 1 _ = _
  unfold OpenInertiaAction.fn
  split_ifs with h
  · exact congrArg (fun e : padicRationalSpace p M.h ≃ₗ[ℚ_[p]] padicRationalSpace p M.h => e (toV p a)) s.act.hom.map_one
  · rfl

theorem baseOverPointProperties_of_tateBound_atEveryPrime (p : ℕ) [Fact p.Prime] : Axg_Cut → TateBoundNoTwistedInvariants₂AtEveryPrime p → BaseOverPointPropertiesAtEveryPrime p := by
  intro hAx hTf hFun hInd X M z s H hH hDe
  exact {
    p3 := two_le_prime_of_freeCover_context_atEveryPrime X
    hFun := hFun
    hInd := hInd
    F_closed := s.hF ▸ s.S.F'_closed
    io_mem_field := pointMap_io_mem_FF s.G
    β_lin := beta_eq_sum_single₃_atEveryPrime s
    γ_lin := gamma_eq_sum_single_atEveryPrime s
    β_F := fun a => by
      unfold SrcAtEveryPrime.β beta
      exact s.G.FF.sum_mem fun j _ => s.G.FF.mul_mem (theta_mem_baseField s.G _) (pointMap_io_mem_FF s.G _)
    γ_F := fun a => s.G.FF.sum_mem fun j _ =>
      s.G.FF.mul_mem (s.G.FF.mul_mem (theta_mem_baseField s.G _) (base_subfield_le_gaussField_atEveryPrime s (s.S.vr'_mem _))) (pointMap_io_mem_FF s.G _)
    β_low := (continuous_and_exists_norm_lower_bound s.G.io_norm (beta_eq_sum_single₃_atEveryPrime s) (eq_zero_of_base_beta_eq_zero₂_atEveryPrime s)).2
    radius_mem_field := base_subfield_le_gaussField_atEveryPrime s s.S.varrho_mem
    dom := norm_gamma_le_mul_norm_beta₂_atEveryPrime s
    ne_expConvergenceRadius := pow_mul_norm_beta_ne_expConvergenceRadius_atEveryPrime s
    padicIntFixed := fun σ a => (smul_embedding_eq_embedding_res_smul_atEveryPrime s σ _).trans
      (congrArg s.G.io (padicAbsGalois_smul_algebraMap (s.O.res σ : padicAbsGaloisGroup p) (a : ℚ_[p])))
    F_stab := fun σ c hc => s.hF ▸ s.S.F'_stable σ c (s.hF ▸ hc)
    β_act := beta_latticeAction_eq_cyclotomic_mul_smul_atEveryPrime s
    γ_act := gamma_latticeAction_eq_smul_atEveryPrime s
    Mem_field_of_fixed := fun c hc => s.hF ▸ AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.axSenTateForBase_thm s.S c fun σ hσ => hc ⟨σ, hDe hσ⟩ hσ
    Chi_act_trivial_on_De := fun σ hσ => ⟨s.S.chi_eq_one_of_fixes σ hσ, latticeAction_eq_one_of_mem_delta_atEveryPrime s hσ, res_eq_one_of_mem_delta_atEveryPrime s hσ⟩
    ax := hAx p s.G.CC H Fact.out s.G.norm_p (fun σ c => s.S.isom σ c)
      (exists_isAlgebraic_norm_sub_lt₃ s.S _ (fun x hx σ => s.S.H'_fix σ x hx) fun x hx σ => s.S.K'_fix σ x hx)
    tf := (hTf X M z s H hH).1
    gen := by
      obtain ⟨y, h1, h2⟩ := exists_seq_units_norm_sub_eq_one s.S
      exact ⟨y, fun k => ⟨base_subfield_le_gaussField_atEveryPrime s (h1 k).1, (h1 k).2, fun σ => s.S.K'_fix σ _ (h1 k).1⟩, h2⟩ }

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Bp

end
