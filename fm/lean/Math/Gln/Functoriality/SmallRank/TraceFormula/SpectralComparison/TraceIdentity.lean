import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ArchimedeanFunctions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
open TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
theorem ex_m {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
    (m : Measure G) [IsTwoSidedHaarMeasure m] (m' : Measure G') [IsTwoSidedHaarMeasure m'] : ∃ μ : Measure H, IsTwoSidedHaarMeasure μ ∧ μ.map e = m.prod m' := by
  have ms : Measurable e.symm := e.symm.continuous.measurable
  have me : Measurable e := e.continuous.measurable
  have : ((m.prod m').map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map _
  have : ((m.prod m').map e.symm).IsMulRightInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_mul_const g) ms,
      show (· * g) ∘ e.symm = e.symm ∘ (· * e g) from funext fun x => by simp,
      ← Measure.map_map ms (measurable_mul_const _), map_mul_right_eq_self]⟩
  refine ⟨(m.prod m').map e.symm, IsTwoSidedHaarMeasure.of_right _, ?_⟩
  rw [Measure.map_map me ms,
    show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (t : SimpleSupercuspidalType v n)
theorem zpow_conj_mem_iff (z : ℤ) : ∀ a, (t.g ^ z)⁻¹ * a * t.g ^ z ∈ t.J ↔ a ∈ t.J := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => intro a; rw [← ih a, ← (t.nrm ((t.g ^ (k : ℤ))⁻¹ * a * t.g ^ (k : ℤ))).1]; simp [_root_.zpow_add_one, mul_assoc]
  | pred k ih =>
    intro a
    rw [← ih a, ← (t.nrm _).1]; simp [_root_.zpow_sub_one, mul_assoc]
theorem cos_mul {z z' : ℤ} {x x'} (h : (t.g ^ z)⁻¹ * x ∈ t.J) (h' : (t.g ^ z')⁻¹ * x' ∈ t.J) :
    (t.g ^ (z + z'))⁻¹ * (x * x') ∈ t.J := by
  have := t.J.mul_mem ((zpow_conj_mem_iff t z' _).2 h) h'
  simpa [_root_.zpow_add, mul_assoc] using this
theorem cos_prod {G : Type} [Group G] (p : G →* GLv (Fin n) v) : ∀ k (κ : Fin k → ℤ) (y : Fin k → G),
    (∀ i, (t.g ^ κ i)⁻¹ * p (y i) ∈ t.J) → (t.g ^ ∑ i, κ i)⁻¹ * p (List.ofFn y).reverse.prod ∈ t.J
  | 0, _, _, _ => by simp
  | k + 1, κ, y, h => by
    rw [show (List.ofFn y).reverse.prod = y (Fin.last _) * (List.ofFn (Fin.init y)).reverse.prod by
      rw [List.ofFn_succ']; simp; rfl, map_mul, Fin.sum_univ_castSucc, add_comm (∑ _, _)]
    exact cos_mul t (h _) (cos_prod p k (Fin.init κ) (Fin.init y) fun i => h _)
theorem one_eq {S : Finset (Pl F)} {R : Set (Pl F)} (h : ∀ x, x ∈ R ↔ x ∈ S) (g : FiniteAdelicGLAwayFrom₂ n S) (y : GF F n)
    (e : ∀ x ∉ S, cp x g.1 = cp x y) : (if ∀ x ∉ R, cp x y ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0 : ℂ) = one S g := by
  refine if_congr ⟨fun a x => ?_, fun a x hx => e x (fun z => hx ((h x).2 z)) ▸ a x⟩ rfl rfl
  by_cases hx : x ∈ S
  · rw [Glob.component_awayFrom_eq_one _ hx]; exact Subgroup.one_mem _
  · rw [e x hx]; exact a x fun z => hx ((h x).1 z)
end
section
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
  {U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
instance lg0 : LG (G0 n T) := { toBorelSpace := ⟨rfl⟩ }
instance lgS (S : Finset (Pl F)) : LG (FiniteAdelicGLAwayFrom₂ n S) := Soft.locallyCompactGroup_glAwayFromS S
def e0 : G0 n T ≃ₜ* ArchimedeanGL₄ F n × ∀ u : T, GLv (Fin n) u.1 := ContinuousMulEquiv.refl _
def ExtensionTestFunction (φ₀ : Fin (m + 1) → G0 n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * one b.SL (b.eL y).2
def GFf (φ₀ : G0 n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (y : GA F (Fin n)) : ℂ :=
  φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * one (T ∪ N) (b.eF y).2
theorem TfL (rg : ∀ x, x ∈ Set.range (placesAboveIndexed b) ↔ x ∈ b.SL) (h κ φ) :
    ProductTestFunction₃ (placesAboveIndexed b) (ArchimedeanTensorPower b h) (fL b U v t κ φ) = ExtensionTestFunction b (fun k => tp e0 h (piTensorFunction (fT U v t (κ k)))) φ := funext fun y => by
  rw [ProductTestFunction₃, ExtensionTestFunction, one_eq rg (b.eL y).2 y.2 (b.L_S y), Fintype.prod_sum_type, Fintype.prod_prod_type, ← mul_assoc, ← mul_assoc,
    ArchimedeanTensorPower, ← Finset.prod_mul_distrib]
  congr 2
  · refine Finset.prod_congr rfl fun k _ => ?_
    show _ = h ((b.eL y).1.1 k).1 * ∏ u, fT U v t (κ k) u (((b.eL y).1.1 k).2 u)
    rw [inf_eq, inf_eq]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    show fT U v t (κ k) u (GeneralLinearGroup.map _ (cp (b.wT u k) y.2)) = _
    rw [b.L_T]
    exact congrArg _ (Units.ext (Matrix.ext fun i j => (b.ιT u k).symm_apply_apply _))
  · exact Finset.prod_congr rfl fun u _ => congrArg (φ u) (b.L_N y u).symm
theorem TfF (A z f) : ProductTestFunction₃ (wF T N) A (fF U v t z f) = GFf b (tp e0 A (piTensorFunction (fT U v t z))) f := funext fun y => by
  rw [ProductTestFunction₃, GFf, one_eq (S := T ∪ N) (fun x => ?_) (b.eF y).2 y.2 (b.F_S y), Fintype.prod_sum_type, ← mul_assoc, ← mul_assoc]
  · congr 2
    · show _ = A (b.eF y).1.1.1 * ∏ u, fT U v t z u ((b.eF y).1.1.2 u)
      simp only [b.F_inf, b.F_T]; rfl
    · simp only [b.F_N]; rfl
  · rw [Finset.mem_union]
    exact ⟨by rintro ⟨a | a, rfl⟩; exacts [.inl a.2, .inr a.2], fun h => h.elim (fun a => ⟨.inl ⟨x, a⟩, rfl⟩)
      fun a => ⟨.inr ⟨x, a⟩, rfl⟩⟩
theorem extensionTestFunction_left_translate (φ₀ φ k g) : (fun y => ExtensionTestFunction b φ₀ φ ((splitFactorInclusion b k g)⁻¹ * y)) =
    ExtensionTestFunction b (Function.update φ₀ k fun x => φ₀ k (g⁻¹ * x)) φ := funext fun y => by
  simp only [ExtensionTestFunction, map_mul, map_inv, extensionSplitting_embedding, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, inv_one, one_mul]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp
  · simp [h]
theorem baseTestFunction_left_translate (φ₀ f g) : (fun y => GFf b φ₀ f ((j0 b g)⁻¹ * y)) = GFf b (fun x => φ₀ (g⁻¹ * x)) f := funext fun y => by
  simp only [GFf, map_mul, map_inv, baseSplitting_embedding, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, inv_one, one_mul]
theorem exists_cv_fT_eq_mul_fT_add (hn : 0 < n) (co : ∀ u, IsCompactOpenSubgroup₄ (U u)) (u : T) : ∃ r : ℂ, r ≠ 0 ∧ ∀ z z' x,
    cv (mv n u.1) (fT U v t z u) (fT U v t z' u) x = r * fT U v t (z + z') u x := by
  by_cases h : u = v
  · subst h
    simp only [fT_apply_self]
    exact ⟨_, vol_ne t.op t.cpt, fun z z' x => (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.1 z).2.2 z' x⟩
  · simp only [fT_apply_of_ne _ h]
    exact ⟨_, vol_ne (co _).1 (co _).2, fun _ _ x => cv_dcf_dcf_eq_measureReal_mul (co _) x⟩
end
theorem tri (gc : GeometricSidesAgree) (lt : LocalFieldTransport₂) (hD : PlacesAndIwahoriCommutation) (hS : ProductOperatorOnCuspForm) : TranslatedTraceIdentity := by
  intro F L _ _ _ _ _ _ _ σ m n pr fr ord hn c sF sL I hc hI T N b v t U h ok co hh
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨hw, rg, -⟩ := hD F L σ m n pr fr ord hn c sF sL I hc hI T N b ok
  obtain ⟨a1, a2⟩ := arch F L σ m n pr fr ord hn h hh
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u x y => ok.2.1 u y (ok.1 u x)
  have hwF : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  obtain ⟨m₀, _, hm⟩ := ex_m (e0 (n := n) (T := T)) (mI F n) (Measure.pi fun u : T => mv n u.1)
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  have := Soft.locallyCompactGroup_glAwayFromS (n := n) b.SL
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  obtain ⟨rF, r1, eF⟩ := ex_prod b.eF sF.μ (m₀.prod (Measure.pi fun u : N => mv n u.1)) Measure.haar
  obtain ⟨rL, r2, eL⟩ := ex_prod b.eL sL.μ ((Measure.pi fun _ => m₀).prod (Measure.pi fun u : N => mv n (b.w u))) Measure.haar
  have : NeZero rF := ⟨r1⟩
  have : NeZero rL := ⟨r2⟩
  obtain ⟨C, C0, G⟩ := gc F L σ m n pr fr ord hn T N b ok.2.2 c sF.μ sL.μ sF.D sL.D m₀ _ _ _ _ hc inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance) inferInstance inferInstance eF eL sF.hD sL.hD
  choose r r0 hr using exists_cv_fT_eq_mul_fT_add (v := v) (t := t) hn co
  refine ⟨C * ∏ u, r u ^ m, mul_ne_zero C0 (Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (r0 u)),
    fun κ φ f a cop mt g gv => ?_⟩
  have LT := fun u k => lt F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  have aL := (hS L n c sL hn hc _ _ _ hw (a2 T N b)).1 (fL b U v t κ φ) (by
    rintro (p | u)
    exacts [((LT _ _).1 _).1 (lcc_fT hn co _ _), (mt u).1]) ⟨.inl (0, v), ((LT v 0).1 _).2 (lcc_fT hn co _ v) (cuspLoc_fT hn _)⟩
  have aF := (hS F n _ sF hn hc' _ _ _ hwF a1).1 (fF U v t (∑ k, κ k) f) (by
    rintro (p | u)
    exacts [lcc_fT hn co _ _, (mt u).2.1]) ⟨.inl v, cuspLoc_fT hn _⟩
  have fF' := ((soft F n).fd hn _ hc' sF.μ inferInstance).2 _ sF.hD
  have iF := ((twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds _ _ sF.μ sF.D _ sF.hD fF' ((soft F n).disc hn _ hc') (.refl _)
    ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩).choose_spec.2 _ aF).1
  refine ⟨_, ?_, hasTrace_translate_mul_op sF.hD fF' ((soft F n).disc hn _ hc') aF iF _⟩
  have h1 := hasTrace_twisted_kernel sL.hD (((soft L n).fd hn c hc sL.μ inferInstance).2 _ sL.hD) ((soft L n).disc hn c hc)
    ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv) hI aL (splitFactorInclusion b 0 g)
  have e1 : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (splitFactorInclusion b 0 g) = splitFactorInclusion b (Fin.last m) g := by rw [← galoisConj_extensionEmbedding_succ b (Fin.last m), Fin.last_add_one]
  let ψ : Fin (m + 1) → G0 n T → ℂ := fun k => tp e0 h (piTensorFunction (fT U v t (κ k)))
  have cψ : ∀ k, IsContinuousCompactSupport₉ (ψ k) := fun k =>
    have := cc_ox_of_forall_cc (f := fT U v t (κ k)) fun u => ⟨(lcc_fT hn co _ u).1.continuous, (lcc_fT hn co _ u).2⟩
    ⟨continuous_tensorTestFunction _ (hh.cc (soft F n)).1 this.1, hasCompactSupport_tensorTestFunction _ (hh.cc (soft F n)).2 this.2⟩
  have sψ : ∀ k y, ψ k y ≠ 0 → (t.g ^ κ k)⁻¹ * y.2 v ∈ t.J := fun k y x => by
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul x) v (Finset.mem_univ _)
    rw [fT_apply_self] at this
    exact not_not.1 fun z => this (if_neg z)
  have h2 := G v (Function.update ψ (Fin.last m) fun x => ψ (Fin.last m) (g⁻¹ * x)) φ f a (fun k => by
      by_cases x : k = Fin.last m
      · subst x; rw [Function.update_self]
        exact ⟨(cψ _).1.comp (by fun_prop), (cψ _).2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
      · rw [Function.update_of_ne x]; exact cψ k) (fun y hy => by
      have := cos_prod t ((Pi.evalMonoidHom (fun u : T => GLv (Fin n) u.1) v).comp (MonoidHom.snd (ArchimedeanGL₄ F n) _)) _ κ y fun k => by
        have := hy k
        by_cases x : k = Fin.last m
        · subst x; rw [Function.update_self] at this
          simpa [gv] using sψ _ _ this
        · rw [Function.update_of_ne x] at this; exact sψ _ _ this
      simpa using t.ell _ cop _ this) mt
  have e2 : cvF m₀ m ψ = fun x => (∏ u, r u ^ m) * tp e0 (cvF (mI F n) m fun _ => h) (piTensorFunction (fT U v t (∑ k, κ k))) x := by
    rw [iterConvolution_aux_eq e0 hm, iterConvolution_pi_tensor]
    ext x
    simp only [tp, piTensorFunction, fun u => iterConvolution_graded_eq_pow_mul (fun z => fT U v t z u) _ (hr u), Finset.prod_mul_distrib]; ring
  rw [e1] at h1
  rw [TfL b rg, TfF b, baseTestFunction_left_translate] at *
  rw [extensionTestFunction_left_translate] at h1
  convert h1 using 1
  refine .trans ?_ h2.symm
  rw [cvF_left, e2]
  simp only [AutomorphicKernel, GFf, mul_assoc (∏ u, r u ^ m), tsum_mul_left, integral_const_mul]
  ring
end SimpleTraceFormula.SpectralComparison
