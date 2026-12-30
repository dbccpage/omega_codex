import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.ApproximateIdentities
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.Eigenfunctions
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
open NumberField MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinSoluble.X.A12
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.Fr.CalcR
theorem inner_eq {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : Lp ℂ 2 μ} {f g : X → ℂ} (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) :
    inner ℂ b a = ∫ x, f x * star (g x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]; rfl
section gen
variable {G : Type} [MeasurableSpace G] {μ : Measure G} [TopologicalSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ]
  {D : Set G} (fd : IsFundamentalDomain Γ D μ) {β : G → ℂ} (cβ : Continuous β) (sβ : HasCompactSupport β)
include fd cβ sβ
theorem bound {w : G → ℂ} (c : Continuous w) (hw : ∀ (a : Γ) g, w (a.1 * g) = w g) (m : MemLp w 2 (μ.restrict D)) :
    (eLpNorm (fun g => ∫ h, β h * w (g * h) ∂μ) 2 (μ.restrict D)).toReal ≤ (∫ h, ‖β h‖ ∂μ) * (eLpNorm w 2 (μ.restrict D)).toReal := by
  obtain ⟨T, -, e, i⟩ := P3.SmoothApproximation.exists_orbit' fd c hw m
  rw [← eLpNorm_congr_ae (i β cβ sβ), ← Lp.norm_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext h
  rw [norm_smul, Lp.norm_def, eLpNorm_congr_ae (e h), P3.SmoothApproximation.eLpNorm_mul fd hw]
theorem adj : ∃ z : ℂ, ∀ w w' : G → ℂ, Continuous w → (∀ (a : Γ) g, w (a.1 * g) = w g) → MemLp w 2 (μ.restrict D) →
    Continuous w' → (∀ (a : Γ) g, w' (a.1 * g) = w' g) → MemLp w' 2 (μ.restrict D) →
    ∫ g in D, (∫ h, β h * w (g * h) ∂μ) * star (w' g) ∂μ = ∫ g in D, w g * star (∫ h, z * star (β h⁻¹) * w' (g * h) ∂μ) ∂μ := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ F : G → ℂ, ∫ h, F h ∂μ = z * ∫ h, F h⁻¹ ∂μ := by
    obtain ⟨z, hz⟩ : ∃ z : NNReal, μ.inv = z • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul μ.inv μ⟩
    refine ⟨(z : ℝ), fun F => ?_⟩
    have : ∫ h, F h⁻¹ ∂μ.inv = ∫ h, F h⁻¹⁻¹ ∂μ := integral_map_equiv (MeasurableEquiv.inv G) _
    rw [hz, integral_smul_nnreal_measure] at this
    simpa [NNReal.smul_def] using this.symm
  refine ⟨star z, fun w w' c hw m c' hw' m' => ?_⟩
  obtain ⟨T, cT, e, i⟩ := P3.SmoothApproximation.exists_orbit' fd c hw m
  obtain ⟨T', cT', e', i'⟩ := P3.SmoothApproximation.exists_orbit' fd c' hw' m'
  have c1 : Continuous fun h => star z * star (β h⁻¹) := by fun_prop
  have s1 : HasCompactSupport fun h => star z * star (β h⁻¹) :=
    (sβ.comp_homeomorph (Homeomorph.inv G)).comp_left (g := fun x => star z * star x) (by simp)
  rw [← inner_eq (i β cβ sβ) m'.coeFn_toLp, ← inner_eq m.coeFn_toLp (i' _ c1 s1), ← inner_conj_symm _ (m.toLp w),
    ← integral_inner (f := fun h => β h • T h) ((cβ.smul cT).integrable_of_hasCompactSupport sβ.smul_right),
    ← integral_inner (f := fun h => (star z * star (β h⁻¹)) • T' h) ((c1.smul cT').integrable_of_hasCompactSupport s1.smul_right),
    ← integral_conj, hz, ← integral_const_mul]
  congr 1; funext h
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, inner_eq (e _) m'.coeFn_toLp, inner_eq m.coeFn_toLp (e' _), ← mul_assoc]
  refine congrArg₂ _ (by simp) ?_
  have mp := measurePreserving_mul_right μ h
  have fd' : IsFundamentalDomain Γ ((· * h) ⁻¹' D) μ :=
    fd.preimage_of_equiv mp.quasiMeasurePreserving Function.bijective_id fun a g => mul_assoc a.1 g h
  rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.mulRight h).measurableEmbedding]
  simp only [mul_inv_cancel_right]
  refine fd'.setIntegral_eq fd fun a g => ?_
  change w (a.1 * g) * star (w' (a.1 * g * h)) = _
  rw [hw, mul_assoc, hw']
end gen
theorem orb_left {G : Type} [Group G] {U : Subgroup G} (F : G → ℂ) (inv : ∀ u ∈ U, ∀ g, F (g * u) = F g) (y : G ⧸ U) (u : U) :
    ∑ᶠ c ∈ MulAction.orbit U y, F (u.1 * c.out) = ∑ᶠ c ∈ MulAction.orbit U y, F c.out := by
  refine finsum_mem_eq_of_bijOn (u • ·) ⟨fun c h => MulAction.mem_orbit_of_mem_orbit u h, (MulAction.injective u).injOn,
    fun c h => ⟨_, MulAction.mem_orbit_of_mem_orbit u⁻¹ h, smul_inv_smul u c⟩⟩ fun c _ => ?_
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * c.out)
  rw [← inv _ x.2 (u.1 * _), ← hx]
  exact congrArg (fun c : G ⧸ U => F (u • c).out) c.out_eq
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' β : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k}
attribute [local instance] Fix.h
def IsIntegralTestFunction (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) : Prop := Continuous β ∧ HasCompactSupport β ∧ ∀ v ∉ Sg, ∀ g, β g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r
theorem l2_R (hw : Z.L2 Sg w) (t : IsIntegralTestFunction Sg β) : Z.L2 Sg (Z.R β w) := by
  obtain ⟨T, -, -, int⟩ := P3.SmoothApproximation.exists_orbit hw
  refine ⟨P3.SmoothApproximation.r_cont t.1 t.2.1 hw.1, fun γ g => by simp only [Fix.R, mul_assoc, hw.2.1], fun v p x q g => ?_,
    (Lp.memLp _).ae_eq (int β t.1 t.2.1)⟩
  refine integral_congr_ae (.of_forall fun h => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_))
  have m := t.2.2 v p h ne
  rw [mul_assoc, P3.SmoothApproximation.jFin_mul, ← mul_assoc, hw.2.2.1 v p _ (mul_mem (mul_mem (inv_mem m) q) m)]
theorem integ (hw : Continuous w) (t : IsIntegralTestFunction Sg β) (g) : Integrable (fun h => β h * w (g * h)) Z.μ :=
  (t.1.mul (hw.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport t.2.1.mul_right
theorem hecke_sum (y : GL (Fin r) (v.adicCompletion k)) : ∃ (ι : Type) (s : Finset ι) (x : ι → RamanujanSelberg.G k r),
    ∀ w, RamanujanSelberg.hecke v y w = fun g => ∑ i ∈ s, w (g * x i) :=
  ⟨_, _, _, fun _ => funext fun _ => finsum_mem_eq_finite_toFinset_sum _ (CapelliOperator.orb_fin (CapelliOperator.isOpen_integralPoints v) (CapelliOperator.isCompact_integralPoints v) (QuotientGroup.mk y))⟩
theorem hecke_rightTranslate (hw : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {a : RamanujanSelberg.G k r} (ha : cpt v a ∈ RamanujanSelberg.KO v r) (y g) :
    RamanujanSelberg.hecke v y w (g * a) = RamanujanSelberg.hecke v y (fun g => w (g * a)) g := by
  have inv : ∀ u ∈ RamanujanSelberg.KO v r, ∀ x, w (g * a * RamanujanSelberg.finitePlaceEmbedding v (x * u)) = w (g * a * RamanujanSelberg.finitePlaceEmbedding v x) := fun u hu x => by
    rw [map_mul, ← mul_assoc, hw u hu]
  refine (orb_left (fun x => w (g * a * RamanujanSelberg.finitePlaceEmbedding v x)) inv _ ⟨_, inv_mem ha⟩).symm.trans (finsum_mem_congr rfl fun c _ => ?_)
  beta_reduce
  rw [← inv _ ha, mul_assoc g, ← P3.SmoothApproximation.jFin_mul, mul_assoc]
open Classical in
theorem cpt_jFin (x : GL (Fin r) _) : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x :=
  P3.SmoothApproximation.Bump.map_emb _ _ (.id _) True (fun a => by exact RestrictedProduct.single_eq_same (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v a) x
open Classical in
theorem cpt_jFin_ne {w} (ne : w ≠ v) (x : GL (Fin r) _) : cpt w (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := .trans (Units.ext (Matrix.ext fun _ _ => by
  exact add_eq_left.2 (RestrictedProduct.single_eq_of_ne (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) _ ne))) (map_one (cpt w))
theorem l2_hecke (hw : Z.L2 Sg w) (hv : v ∉ Sg) (y) : Z.L2 Sg (RamanujanSelberg.hecke v y w) := by
  obtain ⟨ι, s, x, e⟩ := hecke_sum y
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have c i : Continuous fun g => w (g * x i) := hw.1.comp (continuous_id.mul continuous_const)
  refine ⟨?_, fun γ g => by simp only [e, mul_assoc, hw.2.1], fun u hu z hz g => ?_, ?_⟩
  · rw [e]; exact continuous_finsetSum _ fun i _ => c i
  · rw [hecke_rightTranslate (hw.2.2.1 v hv), funext (hw.2.2.1 u hu z hz)]
    by_cases h : v = u
    · subst h; rwa [cpt_jFin]
    · rw [cpt_jFin_ne (ne := h)]; exact one_mem _
  · rw [e]
    exact memLp_finsetSum _ fun i _ => memLp_iff.2 ((P3.SmoothApproximation.eLpNorm_mul Z.fd hw.2.1 _).trans_lt (memLp_iff.1 hw.2.2.2))
theorem hecke_R (hw : Z.L2 Sg w) (t : IsIntegralTestFunction Sg β) (hv : v ∉ Sg) (y) : RamanujanSelberg.hecke v y (Z.R β w) = Z.R β (RamanujanSelberg.hecke v y w) := by
  obtain ⟨ι, s, x, e⟩ := hecke_sum y
  funext g
  rw [e]
  refine (integral_finsetSum _ fun i _ => integ hw.1 t _).symm.trans (integral_congr_ae (.of_forall fun h => ?_))
  beta_reduce
  rw [← Finset.mul_sum]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
  rw [hecke_rightTranslate (hw.2.2.1 v hv) (t.2.2 v hv h ne), e]
theorem l2_heckeWord_and_convolution_comm (hw : Z.L2 Sg w) (t : IsIntegralTestFunction Sg β) (l : LocalElementWord k r) (hl : ∀ p ∈ l, p.1 ∉ Sg) :
    Z.L2 Sg (hkW l w) ∧ hkW l (Z.R β w) = Z.R β (hkW l w) := by
  induction l with
  | nil => exact ⟨hw, rfl⟩
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨h1, h2⟩ := ih hl.2
    exact ⟨l2_hecke h1 hl.1 p.2, (congrArg (RamanujanSelberg.hecke p.1 p.2) h2).trans (hecke_R h1 t hl.1 p.2)⟩
variable (Z) in
theorem isMixedSpectralMeasure_adjoint (t : IsIntegralTestFunction Sg β) : ∃ β', IsIntegralTestFunction Sg β' ∧ ∀ w w' ν d, Z.L2 Sg w → Z.L2 Sg w' → Z.IsMixedSpectralMeasure Sg (Z.R β w) w' ν d → Z.IsMixedSpectralMeasure Sg w (Z.R β' w') ν d := by
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  have : T2Space (RamanujanSelberg.Ad k) := by
    first
    | exact inferInstanceAs (T2Space ((∀ p : NumberField.InfinitePlace k, p.Completion) × RestrictedProduct _ _ _))
    | infer_instance
  have : T2Space (RamanujanSelberg.G k r) := by first | exact Units.isEmbedding_embedProduct.t2Space | infer_instance
  obtain ⟨z, hz⟩ := adj Z.fd t.1 t.2.1
  have t' : IsIntegralTestFunction Sg fun h => z * star (β h⁻¹) := ⟨continuous_const.mul (t.1.comp continuous_inv).star,
    (t.2.1.comp_homeomorph (Homeomorph.inv _)).comp_left (g := fun x => z * star x) (by simp),
    fun v hv g h => inv_mem_iff.1 (t.2.2 v hv g⁻¹ (star_ne_zero.1 (right_ne_zero_of_mul h)))⟩
  refine ⟨_, t', fun w w' ν d hw hw' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun l l' hl => ?_⟩⟩
  obtain ⟨a, e⟩ := l2_heckeWord_and_convolution_comm hw t l fun p h => hl p (List.mem_append_left _ h)
  obtain ⟨b, e'⟩ := l2_heckeWord_and_convolution_comm hw' t' l' fun p h => hl p (List.mem_append_right _ h)
  rw [h.2.2.2.2 l l' hl, e, e']
  exact hz _ _ a.1 a.2.1 a.2.2.2 b.1 b.2.1 b.2.2.2
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_extension_by_zero_orthogonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (J : H →ₗᵢ[ℂ] E) :
    ∃ X : (H →L[ℂ] H) → E →L[ℂ] E, (∀ A B, X (A * B) = X A * X B) ∧ (∀ A, X (star A) = star (X A)) ∧ ∀ A x, X A (J x) = J (A x) := by
  have e x : J.toContinuousLinearMap.adjoint (J x) = x := congrArg (· x) J.adjoint_comp_self
  refine ⟨fun A => J.toContinuousLinearMap ∘L A ∘L J.toContinuousLinearMap.adjoint, fun A B => ?_, fun A => ?_, fun A x => ?_⟩
  · ext x; simp [e]
  · simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]; rfl
  · simp [e]
set_option maxHeartbeats 600000 in
theorem isCalc [IsTotallyComplex k] (S : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (hS : ∀ {w}, w ∈ S ↔ Z.L2 Sg w) (ι : S →ₗ[ℂ] H) (dense : DenseRange ι)
    (J : H →ₗᵢ[ℂ] FundamentalDomainL2 Z) (hJ : ∀ w : S, J (ι w) = (hS.1 w.2).2.2.2.toLp w.1) (Φ : (Dat k → ℂ) → H →L[ℂ] H)
    (mul : ∀ G G', IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ G' → Φ (G * G') = Φ G * Φ G') (st : ∀ G, IsBoundedMeasurable₃ G → Φ (star G) = star (Φ G))
    (ex : ∀ u u' : S, ∃ ν d, Z.IsMixedSpectralMeasure Sg u.1 u'.1 ν d)
    (cmp : ∀ (u u' : S) ν d G, Z.IsMixedSpectralMeasure Sg u.1 u'.1 ν d → IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = inner ℂ (ι u') (Φ G (ι u))) :
    ∃ Φ Rop, IsCalc Z Sg Φ Rop := by
  have hR (β) : ∃ R : H →L[ℂ] H, ∀ (t : IsIntegralTestFunction Sg β) (w : S), R (ι w) = ι ⟨Z.R β w.1, hS.2 (l2_R (hS.1 w.2) t)⟩ := by
    by_cases t : IsIntegralTestFunction Sg β
    swap; exact ⟨0, fun h => (t h).elim⟩
    let A : S →ₗ[ℂ] S :=
      { toFun w := ⟨Z.R β w.1, hS.2 (l2_R (hS.1 w.2) t)⟩
        map_add' a b := Subtype.ext (funext fun g => by
          refine Eq.trans ?_ (integral_add (integ (hS.1 a.2).1 t g) (integ (hS.1 b.2).1 t g))
          exact congrArg _ (funext fun h => mul_add _ _ _))
        map_smul' c a := Subtype.ext (funext fun g => by
          refine Eq.trans ?_ (integral_const_mul c fun h => β h * a.1 (g * h))
          exact congrArg _ (funext fun h => mul_left_comm _ c _)) }
    refine ⟨_, fun _ => LinearMap.extendOfNorm_eq (f := ι ∘ₗ A) dense ⟨∫ h, ‖β h‖ ∂Z.μ, fun w => ?_⟩⟩
    have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
    rw [← J.norm_map, ← J.norm_map (ι w), LinearMap.comp_apply, hJ, hJ, Lp.norm_toLp, Lp.norm_toLp]
    have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
    have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
    have : T2Space (RamanujanSelberg.Ad k) := by
      first
      | exact inferInstanceAs (T2Space ((∀ p : NumberField.InfinitePlace k, p.Completion) × RestrictedProduct _ _ _))
      | infer_instance
    have : T2Space (RamanujanSelberg.G k r) := by first | exact Units.isEmbedding_embedProduct.t2Space | infer_instance
    exact bound Z.fd t.1 t.2.1 (hS.1 w.2).1 (hS.1 w.2).2.1 (hS.1 w.2).2.2.2
  choose R hR using hR
  have ext {A B : H →L[ℂ] H} (h : ∀ u u', inner ℂ (ι u') (A (ι u)) = inner ℂ (ι u') (B (ι u))) : A = B :=
    DFunLike.coe_injective (dense.equalizer A.continuous B.continuous (funext fun u => ext_inner_left ℂ fun x =>
      dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (h u)))
  have inn (u u' : S) {ν d} (h : Z.IsMixedSpectralMeasure Sg u.1 u'.1 ν d) : inner ℂ (ι u') (ι u) = _ :=
    Eq.trans (by rw [← J.inner_map_map, hJ, hJ]; exact inner_eq (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)) (h.2.2.2.2 [] [] (by simp)).symm
  have comm β (t : IsIntegralTestFunction Sg β) G (hG : IsBoundedMeasurable₃ G) : R β * Φ G = Φ G * R β := by
    obtain ⟨β', t', h⟩ := isMixedSpectralMeasure_adjoint Z t
    have key u u' : inner ℂ (R β' (ι u')) (ι u) = inner ℂ (ι u') (R β (ι u)) ∧
        inner ℂ (R β' (ι u')) (Φ G (ι u)) = inner ℂ (ι u') (Φ G (R β (ι u))) := by
      obtain ⟨ν, d, h1⟩ := ex ⟨Z.R β u.1, hS.2 (l2_R (hS.1 u.2) t)⟩ u'
      have h2 := h _ _ ν d (hS.1 u.2) (hS.1 u'.2) h1
      rw [hR β t, hR β' t']
      exact ⟨(inn u ⟨_, _⟩ h2).trans (inn _ _ h1).symm, (cmp u ⟨_, _⟩ ν d G h2 hG).symm.trans (cmp _ _ ν d G h1 hG)⟩
    have a : (R β').adjoint = R β := ext fun u u' => by rw [ContinuousLinearMap.adjoint_inner_right, (key u u').1]
    refine ext fun u u' => Eq.trans ?_ (key u u').2
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← a, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨X, x1, x2, x3⟩ := exists_extension_by_zero_orthogonal J
  have testElement {β : RamanujanSelberg.G k r → ℂ} (t : IsAdelicTestFunction₂ Sg β) : IsIntegralTestFunction Sg β := ⟨(t.1 []).1, t.2.2.1, fun v p => (t.2.2.2.2 v p).1⟩
  have hJ' {u} (hu : Z.L2 Sg u) : hu.2.2.2.toLp u = J (ι ⟨u, hS.2 hu⟩) := (hJ ⟨u, hS.2 hu⟩).symm
  refine ⟨fun G => X (Φ G), fun β => X (R β), fun G G' h h' => ?_, fun G h => ?_, fun β G t h => ?_, fun β u hu hv t => ?_,
    fun u u' ν d G hu hu' h hG => ?_⟩ <;> beta_reduce
  · rw [mul G G' h h', x1]
  · rw [st G h, x2]
  · exact (x1 _ _).symm.trans ((congrArg X (comm β (testElement t) G h)).trans (x1 _ _))
  · rw [hJ' hu, x3, hR β (testElement t), hJ]
  · rw [hJ' hu, hJ' hu', x3, J.inner_map_map]; exact cmp ⟨u, _⟩ ⟨u', _⟩ ν d G h hG
end ArtinSoluble.X.Fr.CalcR
