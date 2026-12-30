import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ModuleCusps

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Tors val es Eqv onZ dd Hol chi form eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (surfSys_image_of_markSys conj_cusp_mem_rad rad_le_of_conj_cusps_mem isClosed_rad₂ y_rad cusp_vectors_linearIndependent shiftedSectionSpan isEig_es_smul_and_dd_eq_zero)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem eucl_wt_atEveryPrime {k : ℤ} {c : Fin M.h → ℂ_[p]} (hc : M.ClosedFormHasWeight k c) : M.up.MarkedFormHasWeight₂ k c := by
  obtain ⟨H, h1, h2, ⟨h3, h3'⟩, h4⟩ := hc
  have hv : ∀ v : M.up.V, X.pr v ∈ M.V := fun v => (M.hV v).1 v.2
  have he : (fun v : M.up.V => form c (M.up.ab v)) =
      (fun v : M.V => form c (M.ab v)) ∘ fun v : M.up.V => (⟨X.pr v, hv v⟩ : M.V) :=
    funext fun v => by simp only [Function.comp, M.hab v v.2]
  refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).2 (h2 hτ), ⟨?_, ?_⟩, ?_⟩
  · rw [he]
    exact h3.comp ((X.pr_cont.comp continuous_subtype_val).subtype_mk _)
  · intro u v
    have := h3' ⟨X.pr u, hv u⟩ ⟨X.pr v, hv v⟩
    simp only [Subgroup.coe_mul, ← map_mul] at this ⊢
    rw [M.hab _ (mul_mem u.2 v.2), M.hab _ u.2, M.hab _ v.2]
    exact this
  · intro σ hσ u hu
    have e := X.pr_eq σ ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ rfl u
    have := h4 ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ hσ ⟨X.pr u, hv u⟩ (e ▸ (M.hV _).1 hu)
    simp only at this ⊢
    rw [M.hab _ hu, M.hab _ u.2, e]
    exact this

theorem eucl_grp_atEveryPrime (z : PtAtEveryPrime M) {U U' : Subgroup (padicInertiaSubgroup p)} (hU : z.up.Grp U) (h1 : IsOpen (U' : Set (padicInertiaSubgroup p)))
    (h2 : U' ≤ U) : z.Grp U' := by
  obtain ⟨-, h0, hk, hf⟩ := hU
  refine ⟨h1, fun u hu => (X.mem_H0_iff₂ u).1 (h0 (h2 hu)), fun σ hσ v => ?_, fun σ hσ v hv j => ?_⟩
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ v
    rw [← X.pr_eq ⟨σ, h0 (h2 hσ)⟩ σ rfl, ← M.hV, ← M.hV]
    exact hk _ (h2 hσ) y
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ v
    have hy := (M.hV y).2 hv
    rw [← X.pr_eq ⟨σ, h0 (h2 hσ)⟩ σ rfl, ← M.hab _ hy, ← M.hab _ ((hk _ (h2 hσ) y).2 hy)]
    exact hf ⟨σ, h0 (h2 hσ)⟩ (h2 hσ) y hy j

open Classical in
theorem eucl_cnt_atEveryPrime (hEx : Up.L0.MarkedGroupDataExist₂AtEveryPrime p) (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.up.Grp U) :
    ∃ (n : ℕ) (xc : Fin n → z.G.CC) (U' : Subgroup (padicInertiaSubgroup p)), IsOpen (U' : Set (padicInertiaSubgroup p)) ∧ U' ≤ U ∧
      M.FreeModuleRank₂ = M.R + n ∧ (∀ f, z.up.RepresentsMarkedClass₂ (xc f)) ∧
      (∀ x, Module.finrank z.G.CC (z.CuspSections₂ x) = (Finset.univ.filter fun f => Eqv z.β (xc f) x).card) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U' → z.G.IsIsometricAutomorphismOver σ u → ∀ x,
        Module.finrank z.G.CC (z.CuspSections₂ (z.G.io (chi p u) * σ x)) = Module.finrank z.G.CC (z.CuspSections₂ x) := by
  obtain ⟨⟨g, n, α, β, y, hM, hC⟩, h⟩ := cuspStatement_of_gradedSenMatrixExists_atEveryPrime hEx hGr hEg X M
  obtain ⟨-, n2, -, -, -, -, -, h⟩ := h g n α β y hM hC
  obtain ⟨a, t, H, xc, w, hHo, hx, -, hH, hK, hli, -, -, hCu⟩ := h z
  have hc := (eucl_exp_atEveryPrime z.up).cl
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.up.ex
  have h1 : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U ⊓ H → z.G.IsIsometricAutomorphismOver σ u → ∀ x f, Eqv z.β (xc f) x →
      Eqv z.β (xc f) (z.G.io (chi p u) * σ x) := by
    rintro σ u hu hσ x f ⟨b, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
    have h2 := eucl_β_act_atEveryPrime z.up hU ⟨u, hU.2.1 hu.1⟩ hu.1 hσ hv
    have h3 : z.G.io (chi p u) * σ (xc f) = xc f + z.β (M.up.ab (t f u)) := by
      simp only [hx, PtAtEveryPrime.β, (hH f ⟨u, hU.2.1 hu.1⟩ hu.2).2.2.2, map_sum, map_mul, map_sub, hσ.2.1, hσ.2.2,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨M.up.ab (t f u) + M.up.ab (X.P.ρ ⟨u, hU.2.1 hu.1⟩ v), ?_⟩
    rw [map_add, mul_add, h3, add_assoc]
    exact congrArg _ ((congrArg _ h2).trans (hc.add _ _).symm)
  refine ⟨n, xc, U ⊓ H, hU.1.inter hHo, inf_le_left, n2, fun f => ?_, fun x => (hCu x).2.1, fun σ u hu hσ x => ?_⟩
  · have : FiniteDimensional z.G.CC (z.K (xc f)) := eucl_fin_atEveryPrime z.up hGr (xc f)
    show 0 < Module.finrank z.G.CC (z.K (xc f))
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨(⟨w f, (hK f).1⟩ : z.K (xc f)),
      fun h => hli.ne_zero f (congrArg Subtype.val h)⟩
  · have hb : z.G.io (chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ⁻¹ (z.G.io (chi p u) * σ x) = x := by
      rw [map_mul, (ov_inv_of_ov hσ).2.1, smul_chi_eq_chi, ← mul_assoc, ← map_mul, ← chi_map_mul, Subgroup.coe_inv,
        inv_mul_cancel, chi_map_one, map_one, one_mul]
      exact σ.symm_apply_apply x
    rw [(hCu _).2.1, (hCu _).2.1]
    refine congrArg _ (Finset.filter_congr fun f _ => ⟨fun h => ?_, h1 σ u hu hσ x f⟩)
    exact hb ▸ h1 σ⁻¹ u⁻¹ (inv_mem hu) (ov_inv_of_ov hσ) _ f h

theorem eucl_m_add_atEveryPrime (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (z : PtAtEveryPrime M) (x : z.G.CC) : z.m x + Module.finrank z.G.CC (z.CuspSections₂ x) = z.up.m x := by
  have : FiniteDimensional z.G.CC (z.K x) := eucl_fin_atEveryPrime z.up hGr x
  exact Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
