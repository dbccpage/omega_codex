import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.ActionOnLeafCohomology
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.HodgeTateGrading
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Torelli

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Submodule Laplace Descent Density Forms.Rigidity
open MochizukiProPIsomorphism (IsCharacter)
open AnabelianReciprocityLaw.DeRham (LocalGroup act AxSenTate)
open scoped PowerSeries.WithPiTopology

variable {p g r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Y : Curve p (PadicAlgCl p) P} {L : Leaf Y r} {ψ : Character p P}

theorem isScalarAt (hψ : IsOpen (ψ.ker : Set P)) (extend : L.ClassesExtend ψ) (scalar : L.IsScalar ψ) : IsScalarAt Y ψ := by
  intro n hn
  obtain ⟨a, ha⟩ := scalar n hn
  let _ := L.const.toAlgebra
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one (PadicAlgCl p) (one_ne_zero' L.K)
  have eq {f} (hf : f ∈ cohomology ψ) : f ∘ n = l (constantCoeff a) • f := funext fun y => by
    have fix := Density.Torelli.apply_eq_of_fixesClass (hn.2 y) ψ (ψ.ker.isClosed_of_isOpen hψ)
    by_cases hy : ψ y = 1
    swap
    · simp [hf.1.2.1 y hy, hf.1.2.1 (n y) (fix.trans_ne hy)]
    obtain ⟨c, hc, const⟩ := extend (fun y => algebraMap _ _ (f y))
      ⟨((continuous_algebraMap _ _).comp hf.1.1).continuousOn, fun x hx y hy => by rw [hf.1.2.2 x hx y hy, map_add]⟩
      fun x y _ => by simp only [hf.2, map_mul, Algebra.smul_def]
    obtain ⟨b, hb⟩ := ha c hc
    have := congrArg constantCoeff (hb y)
    simp only [Function.comp_apply, map_add, map_mul, map_sub, Torus.constantCoeff_character, hy, Units.val_one, map_one,
      sub_self, mul_zero, add_zero, const y hy, const _ (fix.trans hy)] at this
    replace : f (n y) • 1 = f y • constantCoeff a := (mul_one _).trans (this.trans (mul_comm ..))
    simpa [one, mul_comm] using congrArg l this
  refine ⟨l (constantCoeff a), LinearMap.ext fun φ => LinearMap.ext fun f => .trans (congrArg φ ?_) (φ.map_smul _ f)⟩
  rw [pullback, dite_eq_left fun f hf => eq hf ▸ smul_mem _ _ hf]
  exact Subtype.ext (eq f.2)

namespace Logarithm

structure IsSmallGroup (Y : Curve p (PadicAlgCl p) P) (M : Subgroup P) {G : Type} [Group G] [TopologicalSpace G]
    [MulDistribMulAction G P] (ι : G →* LocalGroup p) : Prop extends IsSmallAction p G M where
  map_nhds : Filter.map ι (𝓝 1) = 𝓝 1
  mem_galois (γ : G) : (ι γ).toRingEquiv ∈ Y.galois
  localAut_apply (γ : G) (y : P) : localAut Y (ι γ) y = γ • y
  mem_closedFrattini (γ : G) (y : P) : y⁻¹ * γ • y ∈ closedFrattini p P

section weights
variable {G : Type} [Group G] [TopologicalSpace G] [MulDistribMulAction G P] {ι : G →* LocalGroup p} {M : Subgroup P}
  (h : IsSmallGroup Y M ι) {β : P → ℂ_[p]}
include h

theorem IsSmallGroup.hasWeight {N : Subgroup P} {c} (le : M ≤ N) (hβ : IsSemiInvariant (localAut Y) N c β) (n : ℤ)
    (hc : ∀ σ, cyclotomicValue σ ^ n * c σ = 1) :
    (M : Set P).indicator β ∈ Logarithm.characters ℂ_[p] M ∧ HasWeight ι (· • ·) n ((M : Set P).indicator β) := by
  refine ⟨indicator_mem_characters (hβ.1.mono le), (Tendsto.eventually h.map_nhds.le hβ.2).mono fun σ hσ y => ?_⟩
  by_cases hy : y ∈ M
  · simp [hy, h.smul_mem_iff le_rfl, hσ y (le hy), ← mul_assoc, hc, h.localAut_apply]
  · simp [hy, h.smul_mem_iff le_rfl]

omit [TopologicalSpace P] [IsTopologicalGroup P] h in
theorem mem_span_of_indicator {S T : Set (P → ℂ_[p])} (out : ∀ y ∉ M, β y = 0) (mem : β ∈ span ℂ_[p] S)
    (le : ∀ b ∈ S, (M : Set P).indicator b ∈ T) : β ∈ span ℂ_[p] T := by
  rw [← show (M : Set P).indicator β = β from Set.indicator_eq_self.2 (Function.support_subset_iff'.2 out)]
  exact span_mono (Set.image_subset_iff.2 le) <| apply_mem_span_image_of_mem_span
    (⟨⟨(M : Set P).indicator, Set.indicator_add' _⟩, Set.indicator_const_smul _⟩ : Module.End ℂ_[p] (P → ℂ_[p])) mem

end weights

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem tendsto_of_inv_mul_mem {I : Type} {l : Filter I} {u : I → P} {y : P}
    (h : ∀ N : OpenNormalSubgroup P, ∀ᶠ i in l, y⁻¹ * u i ∈ N) : Tendsto u l (𝓝 y) := tendsto_nhds.2 fun U hU hy => by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul y)) (by simpa)
  exact (h N).mono fun i hi => by simpa using hN hi

omit [Fact p.Prime] in
theorem eventually_pow_mem {G : Type} [Group G] {H : Subgroup G} {γ : G} {n : ℕ} (h : γ ^ p ^ n ∈ H) :
    ∀ᶠ j in atTop, γ ^ p ^ j ∈ H :=
  (eventually_ge_atTop n).mono fun _ le => (pow_dvd_pow p le).elim fun k e => by rw [e, pow_mul]; exact pow_mem h k

variable (hP : IsProSurfaceGroup p g P)
include hP

theorem tendsto_pow (y : P) : Tendsto (fun j => y ^ p ^ j) atTop (𝓝 1) := tendsto_of_inv_mul_mem fun N =>
  (hP.1 N y).elim fun n hn => by
    simp only [inv_one, one_mul]
    exact eventually_pow_mem ((QuotientGroup.eq_one_iff (y ^ p ^ n)).1 hn)

variable (Y) in
theorem exists_isSmallGroup [RiemannExistence] (M : OpenSubgroup P) : ∃ (G : OpenSubgroup (LocalGroup p))
    (_ : MulDistribMulAction G.toSubgroup P), IsSmallGroup Y M.toSubgroup G.toSubgroup.subtype := by
  obtain ⟨N, burnside⟩ := Forms.Moduli.Burnside.exists_level hP.toForms
  obtain ⟨e, _, dual⟩ := Y.exists_isDualBasis hP.1 M
  obtain ⟨_, _, top⟩ := Y.exists_isDualBasis hP.1 ⊤
  have small (V : OpenSubgroup P) : ∀ᶠ σ in 𝓝 1, ∀ y, y⁻¹ * localAut Y σ y ∈ V :=
    localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem V)
  obtain ⟨G, hG⟩ := AnabelianReciprocityLaw.DeRham.eventually_nhds_one_iff.1 <| (eventually_map.1 (Density.Torelli.eventually_mem_galois Y)).and <|
    (small M).and <| (small N.toOpenSubgroup).and <|
      small ⟨_, isOpen_closedFrattini (p := p) (dense_iff_closure_eq.2 top.closure_eq)⟩
  let φ : G.toSubgroup →* MulAut P := .mk' (localAut Y ·) fun σ τ => Y.aut_mul (hG σ σ.2).1 (hG τ τ.2).1
  let action := MulDistribMulAction.compHom P φ
  refine ⟨G, action, ⟨fun y => continuous_iff_continuousAt.2 fun γ => tendsto_of_inv_mul_mem fun V => ?_,
    fun γ y => tendsto_of_inv_mul_mem fun V => ?_, fun _ => Y.continuous_aut _, fun γ => (hG γ γ.2).2.1, M.isOpen,
    _, e, dual.closure_eq⟩, G.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _, fun γ => (hG γ γ.2).1, fun _ _ => rfl,
    fun γ => (hG γ γ.2).2.2.2⟩
  · rw [← map_mul_right_nhds_one, eventually_map]
    filter_upwards [(continuous_subtype_val.tendsto (1 : G.toSubgroup)).eventually (small V.toOpenSubgroup)] with σ hσ
    rw [mul_smul]
    exact hσ _
  · obtain ⟨n, hn⟩ := burnside (continuousAut (φ γ) (Y.continuous_aut _)) (hG γ γ.2).2.2.1 V
    refine (eventually_pow_mem (H := (Density.Torelli.trivialModulo V.toSubgroup).comap φ) (γ := γ) (n := n)
      fun x => V.isNormal'.mem_comm ?_).mono fun j hj => V.isNormal'.mem_comm (hj y)
    show x⁻¹ * γ ^ p ^ n • x ∈ V
    rw [← smul_iterate_apply]
    exact hn x

attribute [local instance] isAddTorsionFree

namespace IsSmallGroup
variable {G : Type} [Group G] [TopologicalSpace G] [MulDistribMulAction G P] {ι : G →* LocalGroup p}
  (h : IsSmallGroup Y ψ.ker ι)
include h

theorem localAut_mem_torelli_of_fixes_characters {n : G} (hn : ∀ f ∈ Logarithm.characters ℚ_[p] ⊤, ∀ y : P, f (n • y) = f y) :
    localAut Y (ι n) ∈ torelli Y := by
  refine ⟨⟨_, h.mem_galois n, rfl⟩, fun y => by_contra fun out => (hP.exists_ne_one_iff.2 out).elim fun ε hε => hε ?_⟩
  rw [h.localAut_apply, map_mul, map_inv, mul_inv_eq_one]
  exact Subtype.ext <| hn (fun y => ((ε y).toAdd : ℤ_[p]))
    ⟨⟨(continuous_subtype_val.comp ε.continuous).continuousOn, by simp⟩, by simp⟩ y

theorem isOperator [IsTopologicalGroup G] [CompactSpace G] (cartan : Cartan p) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (B : L.Frame ψ)
    (scalar : L.IsScalar ψ) {ξ : G →₀ ℂ_[p]}
    (kills : ∀ f ∈ Logarithm.characters ℂ_[p] ψ.ker, HasWeight ι (· • ·) 1 f → lieSum p ξ f = 0)
    (semi : ∀ᶠ σ in 𝓝 1, ∃ u : ℂ_[p], ∀ f ∈ Logarithm.characters ℂ_[p] ψ.ker, ∀ y,
      lieSum p (transport (act (ι σ)) (σ * · * σ⁻¹) ξ) f y = u * lieSum p ξ f y) : L.IsOperator ψ (lieSum p ξ) := by
  have zero {α} (hα : IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ)⁻¹) α) :=
    h.lieSum_eq_zero hα.1 ((h.hasWeight le_top hα 1 (by simp [cyclotomicValue_ne_zero])).elim (kills _))
  have cocycle {c} := h.isCocycle_lieSum (c := c) (zero L.weight₀) (zero L.weight₁)
  refine ⟨cocycle, fun {c c'} hc hc' => funext fun y => ?_, fun a hc => funext fun y =>
    (h.isDifferentiable hc).lieSum_map (.mulLeft _ a) (continuous_const_mul a) (fun _ => rfl) ξ,
    h.lieSum_coboundary (zero L.weight₀) (zero L.weight₁), fun y hc => ?_, ?_⟩
  · have add (γ : G) : lie p γ (c + c') y = _ := ((h.isDifferentiable hc γ y).add (h.isDifferentiable hc' γ y)).lie_eq fun _ => rfl
    simp only [Pi.add_apply, lieSum_apply, add, smul_add, Finset.sum_add_distrib]
  · simp only [lieSum_apply, ← algebraMap_smul L.K (ξ _)]
    exact isAnalytic_sum fun γ _ => (h.isAnalytic_lie (Logarithm.tendsto_pow hP) facts (h.mem_closedFrattini γ) hc y).smul _
  filter_upwards [facts.conj, Tendsto.eventually_mem (L.map_nhds.le.trans h.map_nhds.ge) (image_mem_map semi)]
    with s conj ⟨σ, ⟨u, hu⟩, res⟩
  obtain ⟨a, ha⟩ := h.exists_lieSum_eq_mul (ξ := transport (act (ι σ)) (σ * · * σ⁻¹) ξ - u • ξ) cartan B
    (fun n hn => by simpa only [Function.comp_def, h.localAut_apply] using scalar _ (h.localAut_mem_torelli_of_fixes_characters hP hn))
    fun α hα => h.lieSum_eq_zero hα <| funext fun y => by
      simpa only [lieSum, map_sub, map_smul, Pi.zero_apply, sub_eq_zero, smul_eq_mul] using
        hu _ (indicator_mem_characters (hα.mono le_top)) y
  refine ⟨algebraMap _ _ u, a, fun c hc => cohomologous_of_eq B ((conj _).1 (cocycle hc))
    (isCocycle_add (cocycle ((conj c).1 hc)) ((conj c).1 hc) _ _) fun k => ?_⟩
  let T : L.K⟦X⟧ →ₛₗ[act (ι σ)] L.K⟦X⟧ := ⟨L.series s, fun x f => PowerSeries.ext fun n => by
    simp [GaussPointField.series, L.smul_smul_eq, res]⟩
  have cont : Continuous (L.series s) := continuous_iff_continuousAt.2 fun f =>
    (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => by
      simp only [GaussPointField.series, RingHom.comp_apply, coeff_rescale, coeff_map]
      exact (((L.continuous_const_smul s).comp (WithPiTopology.continuous_coeff _ n)).tendsto f).const_mul _
  have eq (c y) : L.conj s c (σ • y) = T (c y) := by
    rw [Leaf.conj, ← res, ← h.localAut_apply, MulAut.inv_apply_self]
    rfl
  rw [← ha _ ((conj c).1 hc), ← smul_inv_smul σ (B.z k), eq, ← (h.isDifferentiable hc).lieSum_conj T cont (eq c),
    ← smul_eq_C_mul, algebraMap_smul]
  simp only [lieSum, map_sub, map_smul, add_sub_cancel]

end IsSmallGroup
end Logarithm

open Logarithm in
theorem keepsFiltration [RiemannExistence] [CompactSpace P] [TotallyDisconnectedSpace P] (tate : AxSenTate p)
    (cartan : Cartan p) (hP : IsProSurfaceGroup p g P) (hψ : IsOpen (ψ.ker : Set P)) (hodge : HasHodgeTateDecomposition₂ Y)
    (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (frame : L.RationalFrameExists₂ ψ) (extend : L.ClassesExtend ψ)
    (keep : L.OperatorsKeepFiltration ψ) (scalar : L.IsScalar ψ) : KeepsFiltration Y ψ := by
  obtain ⟨G, _, h : IsSmallGroup Y ψ.ker _⟩ := exists_isSmallGroup Y hP ⟨ψ.ker, hψ⟩
  have := Levels.compactSpace_openSubgroup G
  have hH := h.characters ℂ_[p] le_rfl
  have mem {y} (hy : y ∈ ψ.ker) (γ : G.toSubgroup) := (h.smul_mem_iff le_rfl γ).2 hy
  let E : Submodule ℂ_[p] (P → ℂ_[p]) :=
    { carrier := {β | IsEigenclass ψ β}
      zero_mem' := fun _ _ _ => (smul_zero _).symm
      add_mem' := fun a b x y hy => by simp only [Pi.add_apply, a x y hy, b x y hy, smul_add]
      smul_mem' := fun c _ a x y hy => by simp only [Pi.smul_apply, a x y hy, smul_comm c] }
  have member : IsFiniteSpace p G.toSubgroup (characters ℂ_[p] ψ.ker ⊓ E) := hH.mono inf_le_left fun γ f hf =>
    ⟨hH.stable γ hf.1, fun x y hy => by
      simp only [smul_mul', smul_inv', hf.2 _ _ (mem hy γ), ψ.eq_iff.2 (h.inv_mul_mem γ x)]⟩
  have stable := member.eventually_mem (U := weightZero (localAut Y) ψ.ker) fun γ β hβ zero => by
    refine lie_mem_of_semiInvariant tate h.map_nhds hH (fun f hf => ?_) (fun f hf weight => ?_)
      (mem_span_of_indicator hβ.1.2 zero fun b hb => h.hasWeight le_rfl hb 0 (by simp)) (fun ξ kills semi => ?_) γ
    · refine mem_span_of_indicator hf.2 ((span_union _ _).ge (hodge.mem_sup ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩ hf.1)) ?_
      rintro b (hb | hb)
      · exact (h.hasWeight le_rfl hb 0 (by simp)).imp_right (⟨0, .inl rfl, ·⟩)
      · exact (h.hasWeight le_rfl hb 1 (by simp [Logarithm.cyclotomicValue_ne_zero])).imp_right (⟨1, .inr rfl, ·⟩)
    · exact subset_span <| IsSemiInvariant.mk hf.1 <| h.map_nhds.ge <| weight.mono fun σ hσ y _ => by
        rw [h.localAut_apply]
        simpa using (hσ y).symm
    obtain ⟨c, hc, const⟩ := extend β hβ.1.1 hβ.2
    refine keep _ c β _ (h.isOperator hP cartan facts frame.choose scalar kills semi) hc (fun y hy => ⟨const y hy, ?_⟩) zero
    rw [← coeff_zero_eq_constantCoeff_apply, h.coeff_lieSum hc]
    exact (hH.isDifferentiable hβ.1).lieSum_map (Algebra.linearMap _ _) (continuous_algebraMap ℂ_[p] L.K)
      (fun γ => by simpa using const _ (mem hy γ)) ξ
  have small := (isLocalAction (P := .of P) Y).1 ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  have on (β : P → ℂ_[p]) {y} (hy : y ∈ ψ.ker) : (ψ.ker : Set P).indicator β y = β y := Set.indicator_of_mem hy β
  refine h.map_nhds.ge (stable.mono fun σ hσ β hβ eigen => mem_weightZero_congr small
    (hσ _ ⟨indicator_mem_characters (isCharacter_of_mem hβ), fun x y hy => ?_⟩
      (mem_weightZero_congr small hβ fun y hy => (on β hy).symm)) fun y hy => ?_)
  · rw [on β hy, on β (ψ.normal_ker.conj_mem y hy x), eigen x y hy]
  · exact (on β (mem hy σ)).trans (congrArg β (h.localAut_apply σ y).symm)

end MainClauses.AnabelianReciprocity.ProP.Two
