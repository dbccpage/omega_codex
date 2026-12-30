import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.Density
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealConvolutionCuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem continuous_apply_uf_mul_of_cpt {X : Type} [TopologicalSpace X] (F : X → GL (Fin n) ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (β : Mx n ℝ → ℂ) (hβ : Cpt β) :
    Continuous (fun p : X × Mx n ℝ => F p.1 (PolynomialVectorDensity.uf p.2) * β p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, m0⟩
  by_cases h0 : IsUnit (of m0)
  · have h1 : ContinuousAt (fun p : X × Mx n ℝ => (p.1, PolynomialVectorDensity.uf p.2)) (x0, m0) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := PolynomialVectorDensity.uf) (f := Prod.snd) (x := (x0, m0)) (PolynomialVectorDensity.continuousAt_unitFun m0 h0) continuousAt_snd)
    exact (hF.continuousAt.comp h1).mul (hβ.1.continuousAt.comp continuousAt_snd)
  · have hx0 : m0 ∉ tsupport β := fun h => h0 (hβ.2.2 h)
    have hz : β =ᶠ[𝓝 m0] 0 := notMem_tsupport_iff_eventuallyEq.mp hx0
    have hz2 : ∀ᶠ p in 𝓝 (x0, m0), β p.2 = (0 : Mx n ℝ → ℂ) p.2 := (continuous_snd.tendsto (x0, m0)).eventually hz
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hz2] with p hp
    simp [hp]

theorem ex0_mul_eq_comp_uf_mul (F : GL (Fin n) ℝ → ℂ) (β : Mx n ℝ → ℂ) (hβ : Cpt β) :
    (fun x => ex0 F x * β x) = fun x => F (PolynomialVectorDensity.uf x) * β x := funext (PolynomialVectorDensity.extendByZero_mul_eq_unitFun_mul F β hβ)

theorem integ2 (F : GL (Fin n) ℝ → ℂ) (hF : Continuous F) (β : Mx n ℝ → ℂ) (hβ : Cpt β) :
    Integrable (fun x => F (PolynomialVectorDensity.uf x) * β x) (muM volume n n) := by
  rw [← ex0_mul_eq_comp_uf_mul F β hβ]; exact PolynomialVectorDensity.integ F hF β hβ

theorem e_eq {A : Type} [Ring A] (e e' : A ≃+* ℝ) : e = e' := by
  have h : (e'.symm.trans e).toRingHom = RingHom.id ℝ := Subsingleton.elim _ _
  ext c
  have := DFunLike.congr_fun h (e' c)
  change e (e'.symm (e' c)) = e' c at this
  rwa [RingEquiv.symm_apply_apply] at this
end

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def cw (j : GL (Fin n) ℝ →* G k n) (β : Mx n ℝ → ℂ) (Φ : G k n → ℂ) (g : G k n) : ℂ :=
  ∫ x, Φ (g * j (PolynomialVectorDensity.uf x)) * β x ∂muM volume n n

theorem Cnv_cw_of_Cpt (j : GL (Fin n) ℝ →* G k n) (β : Mx n ℝ → ℂ) (hβ : Cpt β) (Φ : G k n → ℂ) :
    Cnv volume j β Φ (cw j β Φ) := fun g =>
  integral_congr_ae (Eventually.of_forall fun x => (PolynomialVectorDensity.extendByZero_mul_eq_unitFun_mul (fun y => Φ (g * j y)) β hβ x).symm)

theorem continuous_cw₃ {j : GL (Fin n) ℝ →* G k n} (hj : Continuous j) {β : Mx n ℝ → ℂ} (hβ : Cpt β) {Φ : G k n → ℂ}
    (hΦ : Continuous Φ) : Continuous (cw j β Φ) := by
  have e : cw j β Φ = fun g => ∫ x in tsupport β, Φ (g * j (PolynomialVectorDensity.uf x)) * β x ∂muM volume n n := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; simp).symm
  rw [e]
  exact continuous_parametric_integral_of_continuous (f := fun g x => Φ (g * j (PolynomialVectorDensity.uf x)) * β x)
    (continuous_apply_uf_mul_of_cpt (fun g y => Φ (g * j y)) (hΦ.comp (continuous_fst.mul (hj.comp continuous_snd))) β hβ) hβ.2.1

theorem fubini_average_integral_swap (hb : St_base) {ι : Type} [Fintype ι] (H : (ι → Ad k) → Mx n ℝ → ℂ) (hH : Continuous (Function.uncurry H))
    (K : Set (Mx n ℝ)) (hK : IsCompact K) (h0 : ∀ x y, y ∉ K → H x y = 0) :
    avg (fun x => ∫ y, H x y ∂muM volume n n) = ∫ y, avg (fun x => H x y) ∂muM volume n n := by
  have := (hb.avg k ι).haar
  obtain ⟨R, hR⟩ := (hb.sa k).2.2.1
  have hKx : IsCompact (Set.univ.pi fun _ : ι => box (k := k) R) := isCompact_univ_pi fun _ => hb.box k R
  have h1 : IntegrableOn (Function.uncurry H) ((Set.univ.pi fun _ : ι => box (k := k) R) ×ˢ K) ((muP k ι).prod (muM volume n n)) :=
    hH.continuousOn.integrableOn_compact (hKx.prod hK)
  have h2 : IntegrableOn (Function.uncurry H) ((Set.univ.pi fun _ : ι => D0 k) ×ˢ K) ((muP k ι).prod (muM volume n n)) :=
    h1.mono_set (Set.prod_mono (Set.pi_mono fun _ _ => hR) subset_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at h2
  have h3 : IntegrableOn (Function.uncurry H) (Set.univ ×ˢ K)
      (((muP k ι).restrict (Set.univ.pi fun _ : ι => D0 k)).prod (muM volume n n)) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]; exact h2
  have h4 : Integrable (Function.uncurry H) (((muP k ι).restrict (Set.univ.pi fun _ : ι => D0 k)).prod (muM volume n n)) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h3
    rintro ⟨x, y⟩ hxy
    exact ⟨Set.mem_univ _, by_contra fun hy => hxy (h0 x y hy)⟩
  unfold avg
  exact integral_integral_swap h4

theorem Cu_cw_of_Cu (hb : St_base) {j : GL (Fin n) ℝ →* G k n} (hj : Continuous j) {β : Mx n ℝ → ℂ} (hβ : Cpt β)
    {Φ : G k n → ℂ} (hc : Continuous Φ) (hu : IsCuspidalFunction₂ Φ) : IsCuspidalFunction₂ (cw j β Φ) := by
  refine ⟨fun γ g hγ => ?_, fun i h0 hi g => ?_⟩
  · unfold cw
    congr 1; funext x
    rw [mul_assoc, hu.1 γ _ hγ]
  · have hH : Continuous (Function.uncurry fun (x : Blk n i → Ad k) (y : Mx n ℝ) =>
        Φ (uni x * g * j (PolynomialVectorDensity.uf y)) * β y) :=
      continuous_apply_uf_mul_of_cpt (fun x y => Φ (uni x * g * j y))
        (hc.comp (((ConstantTermProperties.cont_uni.comp continuous_fst).mul continuous_const).mul (hj.comp continuous_snd))) β hβ
    have e := fubini_average_integral_swap hb _ hH (tsupport β) hβ.2.1 (fun x y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
    unfold cw
    rw [e]
    have h0' : ∀ y, avg (fun x : Blk n i → Ad k => Φ (uni x * g * j (PolynomialVectorDensity.uf y)) * β y) = 0 := by
      intro y
      have := hu.2 i h0 hi (g * j (PolynomialVectorDensity.uf y))
      unfold avg at this ⊢
      rw [integral_mul_const]
      simp only [mul_assoc] at this ⊢
      rw [this, zero_mul]
    simp only [h0', integral_zero]

theorem Sat_cw_of_Sat (hb : St_base) {j : GL (Fin n) ℝ →* G k n} (hj : Continuous j) {β : Mx n ℝ → ℂ} (hβ : Cpt β)
    {Φ : G k n → ℂ} (hc : Continuous Φ) (v : Pl k)
    (hcm : ∀ (x : GL (Fin n) (v.adicCompletion k)) y, finitePlaceEmbedding v x * j y = j y * finitePlaceEmbedding v x)
    (a : Multiset ℂ) (hs : Sat v Φ a) : Sat v (cw j β Φ) a := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · unfold cw
    congr 1; funext x
    rw [mul_assoc, hcm, ← mul_assoc, h2 κ hκ]
  · have hf := ConstantTermProperties.orb_fin hb.cos v i ϖ hϖ hi
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    unfold cw
    rw [← integral_finsetSum _ (fun h _ => integ2 (fun y => Φ (g * finitePlaceEmbedding v h.out * j y))
      (hc.comp (continuous_const.mul hj)) β hβ), ← integral_const_mul]
    congr 1; funext x
    have := h3 ϖ hϖ i hi (g * j (PolynomialVectorDensity.uf x))
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this
    rw [← Finset.sum_mul, ← mul_assoc, ← this]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, hcm, ← mul_assoc]
end

end GeneralLinearForms.GodementJacquet.RealConvolutionCuspidal
