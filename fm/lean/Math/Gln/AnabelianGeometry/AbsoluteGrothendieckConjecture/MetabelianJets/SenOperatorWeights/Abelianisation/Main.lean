import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.ActionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.IntegralAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.CommonKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.ExtensionByZero

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

def ab_Phi (hab : ∀ i, IsHom p V fun y => ab y i) : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p V where
  toFun c := ⟨fun v : V => form c (ab v), ab_form_hom hab c⟩
  map_add' c c' := Subtype.ext (funext fun v => by
    show form (c + c') (ab v) = form c (ab v) + form c' (ab v)
    simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib])
  map_smul' t c := Subtype.ext (funext fun v => by
    show form (t • c) (ab v) = t * form c (ab v)
    simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring)

theorem ab_Phi_inj (hP : Pair p ρ V act ab) : Function.Injective (ab_Phi hP.2.2.1) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => ?_
  obtain ⟨v, hv, e⟩ := hP.2.2.2.1 (Pi.single i 1)
  have h1 : form c (ab v) = 0 := congrFun (congrArg Subtype.val hc) ⟨v, hv⟩
  rw [e] at h1
  simpa [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)] using h1

theorem ab_th (hP : Pair p ρ V act ab) {Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p V)} (hTh : ThSpec p ρ V Th) {w : ℤ}
    {c : Fin h → ℂ_[p]} (hc : WtF p act w c) :
    Th (ab_Phi hP.2.2.1 c) = (w : ℂ_[p]) • ab_Phi hP.2.2.1 c := by
  obtain ⟨H, ho, hle, he⟩ := ab_eig hP hc
  exact hTh H w _ ho (hle.trans hP.1) (fun σ hσ => hP.2.1 σ (hle hσ)) he

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem ab_Phi_bij (hG : GalHypS p H0 F ρ) (hV : IsOpen (V : Set F)) (hP : Pair p ρ V act ab)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) : Function.Bijective (ab_Phi hP.2.2.1) := by
  refine ⟨ab_Phi_inj hP, fun φ => ?_⟩
  obtain ⟨c, hc⟩ := ab_fac hG hV hP.2.2.1 hP.2.2.2.1 hfull φ.1 φ.2
  exact ⟨c, Subtype.ext hc.symm⟩

theorem ab_mult (hG : GalHypS p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s) (hV : IsOpen (V : Set F))
    (hP : Pair p ρ V act ab) (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0)
    {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : Lat p act N) (k : ℤ) :
    Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' N) (k : ℂ_[p])) =
      V.index * s k + ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) := by
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG V hV
  rw [← AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p hG hU V hV Th hTh k]
  obtain ⟨c, w, hc, hw⟩ := hL.2.2.2.1
  let e := LinearEquiv.ofBijective _ (ab_Phi_bij hG hV hP hfull)
  have hcomm : Th ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ Matrix.toLin' N := by
    refine LinearMap.ext_on_range (hc.span_eq_top_of_card_eq_finrank' (by simp)) fun j => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, hL.2.2.2.2 _ _ (hw j), map_smul]
    exact ab_th hP hTh (hw j)
  have hpt : ∀ x, Th (e x) = e (Matrix.toLin' N x) := fun x => LinearMap.congr_fun hcomm x
  have hm : Module.End.eigenspace Th (k : ℂ_[p]) =
      (Module.End.eigenspace (Matrix.toLin' N) (k : ℂ_[p])).map e.toLinearMap := by
    ext φ
    obtain ⟨x, rfl⟩ := e.surjective φ
    rw [Submodule.mem_map_equiv, e.symm_apply_apply, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff, hpt, ← map_smul, e.injective.eq_iff]
  rw [mult, hm, LinearEquiv.finrank_map_eq]

theorem ab_lat (hG : GalHypS p H0 F ρ) (hV : IsOpen (V : Set F)) (hP : Pair p ρ V act ab)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) : ∃ N, Lat p act N := by
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG V hV
  let e := LinearEquiv.ofBijective _ (ab_Phi_bij hG hV hP hfull)
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG V hV
  obtain ⟨H, ι, _, bs, w, hH, hHH0, -, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hG.2.2.2.2.2 V hV
  have hcard : Fintype.card ι = h := by
    rw [← Module.finrank_eq_card_basis bs, ← e.finrank_eq]
    simp
  let E := Fintype.equivFinOfCardEq hcard
  have h2 := (Fact.out : p.Prime).two_le
  have h3 := hG.1
  refine ⟨LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ Th ∘ₗ e.toLinearMap), by omega, HodgeTateAction.ht_int hP,
    fun a => (HodgeTateAction.ht_cont hP hG.2.2.2.2.1 a).comp continuous_subtype_val,
    ⟨(bs.map e.symm).reindex E, fun k => w (E.symm k), Module.Basis.linearIndependent _, fun k => ?_⟩,
    fun k c hc => ?_⟩
  · rw [ab_wt hP, Module.Basis.reindex_apply, Module.Basis.map_apply]
    have h1 := congrArg Subtype.val (e.apply_symm_apply (bs (E.symm k)))
    refine ⟨H, hH, hHH0, ?_⟩
    have h4 := hw (E.symm k)
    rw [← h1] at h4
    exact h4
  · rw [LinearMap.toMatrix'_mulVec]
    show e.symm (Th (ab_Phi hP.2.2.1 c)) = _
    rw [ab_th hP hTh hc, map_smul]
    exact congrArg _ (e.symm_apply_apply c)

theorem ab_pair (hG : GalHypS p H0 F ρ) (hV : IsOpen (V : Set F)) :
    ∃ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab ∧
      (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ y, ρ σ y * y⁻¹ ∈ V := by
  obtain ⟨n, g, π, hπ, he, hs, hrep, -⟩ := ab_dual hG hV
  obtain ⟨K, ho, hle, hK⟩ := SenOperatorOnFunctions.OrderOneCase.tgt_grp p ρ hG.2.2.2.2.1 hG.2.1 V hV
  have hk := SenOperatorOnFunctions.OrderOneCase.tgt_keeps p ρ V K hK
  have hac : ∀ (σ : H0) y, SenOperatorOnFunctions.ac p ρ σ y = ρ σ y := fun σ y => by simp [SenOperatorOnFunctions.ac]
  let M : padicInertiaSubgroup p → Matrix (Fin n) (Fin n) ℤ_[p] := fun σ i j => π (SenOperatorOnFunctions.ac p ρ σ (g j)) i
  have hM : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ K → ∀ v ∈ V, π (ρ σ v) = (M σ).mulVec (π v) := by
    intro σ hσ v hv
    funext i
    have hl : IsHom p V fun y => π (ρ σ y) i := by
      refine ⟨(hπ i).1.comp (hG.2.2.2.2.1.comp (Continuous.prodMk_right σ)).continuousOn
        fun y hy => (hk σ hσ y).2 hy, fun x hx y hy => ?_⟩
      simp only [map_mul]
      exact (hπ i).2 _ ((hk σ hσ x).2 hx) _ ((hk σ hσ y).2 hy)
    rw [hrep _ hl v hv]
    simp only [M, hac, Matrix.mulVec, dotProduct]
  have h1 : M 1 = 1 := by
    ext i j : 2
    have := hac 1 (g j)
    rw [map_one, MulAut.one_apply, OneMemClass.coe_one] at this
    simp only [M, this, he, Matrix.one_apply, eq_comm]
  have hmul : ∀ σ ∈ K, ∀ τ ∈ K, M (σ * τ) = M σ * M τ := by
    intro σ hσ τ hτ
    ext i j : 2
    have e1 := hac (⟨σ, hle hσ⟩ * ⟨τ, hle hτ⟩) (g j)
    have e2 := hac ⟨τ, hle hτ⟩ (g j)
    have e3 := congrFun (hM ⟨σ, hle hσ⟩ hσ _ ((hk ⟨τ, hle hτ⟩ hτ _).2 (g j).2)) i
    rw [map_mul, MulAut.mul_apply] at e1
    rw [← e1, ← e2] at e3
    exact e3
  refine ⟨n, CleanQuotientHodgeTate.cl_act p K ho M h1 hmul, π, ⟨hle, hk, hπ, hs, fun σ hσ v hv i => ?_⟩,
    fun v hv h0 l hl => ?_, fun σ hσ y => hac σ y ▸ hK σ hσ y⟩
  · rw [hM σ hσ v hv]
    exact (CleanQuotientHodgeTate.cl_act_int (G := K) (hG := ho) (h1 := h1) (hmul := hmul) hσ (π v) i).symm
  · rw [hrep l hl v hv, h0]
    simp

theorem ab_main : Ab_Cut p := by
  intro X V hV
  refine ⟨?_, fun h act ab hP hfull => ⟨ab_wt hP, ab_fac X.hyp hV hP.2.2.1 hP.2.2.2.1 hfull, fun N hL b hb => ?_⟩⟩
  · obtain ⟨h, act, ab, hP, hfull, hc⟩ := ab_pair X.hyp hV
    obtain ⟨N, hL⟩ := ab_lat X.hyp hV hP hfull
    exact ⟨h, act, N, ab, hL, hP, hfull, hc⟩
  · have := ab_mult X.hyp X.unif hV hP hfull hL (-(b : ℤ))
    rw [if_neg (by omega), if_neg (by omega), Int.cast_neg, Int.cast_natCast] at this
    exact this

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
