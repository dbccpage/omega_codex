import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.LocalLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.BumpPoincareSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
set_option synthInstance.maxHeartbeats 80000
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {ψ : GlobalAddCharacter F S0} {l : LeviMeasureData F S0 n}
def finiteAdelicToNormOne : FiniteAdelicGL₅ F S0 n →* NormOneAdelicGL F S0 n := pjH.comp (MonoidHom.inr _ _)
theorem jf_eq_normOneProjection (h : FiniteAdelicGL₅ F S0 n) : finiteAdelicToNormOne h = pj (1, h) := rfl
theorem continuous_finiteToNormOneAdelicGL : Continuous (finiteAdelicToNormOne : FiniteAdelicGL₅ F S0 n → NormOneAdelicGL F S0 n) := continuous_normOneProjection₂.comp (Continuous.prodMk_right _)
section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] [SFinite ν] {e : X → FiniteAdelicGL₅ F S0 n} {α : X → ℂ}
theorem ex_conv (φ : NormOneAdelicGL F S0 n → ℂ) : ex (WhittakerL2Bounds.conv ν (fun x => finiteAdelicToNormOne (e x)) α φ) =
    WhittakerL2Bounds.conv ν (fun x => ((1, e x) : AdelicGL F S0 (Fin n))) α (ex φ) :=
  funext fun a => by simp only [ex, WhittakerL2Bounds.conv, normOneProjection_mul, jf_eq_normOneProjection]
theorem whittaker_conv_eq_integral (he : Continuous e) (hα : Continuous α) (hs : HasCompactSupport α) {φ : NormOneAdelicGL F S0 n → ℂ}
    (c : Continuous φ) (a) : WL ψ l (ex (WhittakerL2Bounds.conv ν (fun x => finiteAdelicToNormOne (e x)) α φ)) a =
    ∫ x, α x * WL ψ l (ex φ) (a * (1, e x)) ∂ν := by
  obtain ⟨K, hK, hEK⟩ := l.q.2.2.2
  have hj : Continuous fun x => ((1, e x) : AdelicGL F S0 (Fin n)) := continuous_const.prodMk he
  rw [ex_conv]
  exact WhittakerL2Bounds.fubini_integral_conv_mul_swap hj.measurable (hα.integrable_of_hasCompactSupport hs) (ex_cont c) (lb hj hs (ex_cont c))
    l.q.2.2.1 hK hEK l.q.2.1.nullMeasurableSet (c := fun u => (ψL ψ u.1)⁻¹)
    ((ψL_cont ψ).comp continuous_subtype_val).measurable.inv (fun u => by simp [ψL_norm]) a
theorem conv_mem' (sp : InSpecL l) (he : Continuous e) (hα : Continuous α) (hs : HasCompactSupport α) {ρ}
    (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ) : WhittakerL2Bounds.conv ν (fun x => finiteAdelicToNormOne (e x)) α φ ∈ ρ :=
  have := l.m.haar
  have := sp.1
  WhittakerL2Bounds.conv_mem l.m.fd (continuous_finiteToNormOneAdelicGL.comp he).measurable (hα.integrable_of_hasCompactSupport hs)
    (lb (continuous_finiteToNormOneAdelicGL.comp he) hs (hρ.1.1 hφ).1) hρ.1 hφ
theorem kill (sp : InSpecL l) (fo : InFourier ψ l) (he : Continuous e) (hα : Continuous α)
    (hs : HasCompactSupport α) {ρ 𝒰} (hρ : l.Cusp ρ) (hU : IsCompL ψ l ρ 𝒰) {φ} (hφ : φ ∈ ρ)
    (hf : FinSmooth (ex φ)) (hk : ∀ W, IsPureWhittakerTensorGL 𝒰 W → ∀ a, ∫ x, α x * whittakerEulerProduct W (a * e x) ∂ν = 0) :
    WhittakerL2Bounds.conv ν (fun x => finiteAdelicToNormOne (e x)) α φ = 0 := by
  refine (fo ρ hρ _ (conv_mem' sp he hα hs hρ hφ)).1 (funext fun a => ?_)
  rw [whittaker_conv_eq_integral he hα hs (hρ.1.1 hφ).1]
  have key : ∀ ξ ∈ Submodule.span ℂ {P | ∃ W, IsPureWhittakerTensorGL 𝒰 W ∧ P = whittakerEulerProduct W},
      Continuous ξ ∧ ∫ x, α x * ξ (a.2 * e x) ∂ν = 0 := fun ξ hξ => by
    have it : ∀ ξ : FiniteAdelicGL₅ F S0 n → ℂ, Continuous ξ → Integrable (fun x => α x * ξ (a.2 * e x)) ν := fun ξ h =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right
    induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨W, hW, rfl⟩ := hx
      exact ⟨(smooth_pureTensor hW.2 fun v => (hU.1 v).1.2.2.1 _ (hW.1 v)).isLocallyConstant.continuous, hk W hW _⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (it _ hx.1) (it _ hy.1), hx.2, hy.2, add_zero]
    | smul c x _ hx =>
      refine ⟨hx.1.const_smul c, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      rw [integral_const_mul, hx.2, mul_zero]
  have := (key _ (hU.2.2 φ hφ hf a.1)).2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) this
  exact congrArg (fun b => α x * WL ψ l (ex φ) b) (Prod.ext (mul_one _) rfl)
end
theorem cs_one {X : Type} [TopologicalSpace X] [CompactSpace X] : HasCompactSupport (1 : X → ℂ) :=
  isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
def avK (m : Pf F S0 → ℕ) (φ : NormOneAdelicGL F S0 n → ℂ) : NormOneAdelicGL F S0 n → ℂ :=
  WhittakerL2Bounds.conv (normalizedHaar (KfL S0 (Fin n) m) Set.univ) (fun k => finiteAdelicToNormOne k.1) 1 φ
theorem congruenceAverage_mul_right (m) (φ : NormOneAdelicGL F S0 n → ℂ) {k} (hk : k ∈ KfL S0 (Fin n) m) (g) :
    avK m φ (g * finiteAdelicToNormOne k) = avK m φ g := by
  simp only [avK, WhittakerL2Bounds.conv, Pi.one_apply, one_mul]
  rw [← integral_mul_left_eq_self (fun x : KfL S0 (Fin n) m => φ (g * finiteAdelicToNormOne x.1)) ⟨k, hk⟩]
  simp [mul_assoc]
theorem finSmooth_congruenceAverage {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0) (φ : NormOneAdelicGL F S0 n → ℂ) :
    FinSmooth (ex (avK m φ)) := by
  have h := fun k => congruenceAverage_mul_right m φ (k := k)
  generalize avK m φ = φ' at h ⊢
  have : KfL S0 (Fin n) m ≤ (stab (ex φ')).comap (MonoidHom.inr _ _) := fun k hk => by
    rw [Subgroup.mem_comap, mem_stab, MonoidHom.inr_apply, ← extend_rightTranslate_normOneProjection]
    exact congrArg ex (funext (h k hk))
  exact Subgroup.isOpen_mono this (isOpen_adelicCongruenceGL hm)
theorem integralGLAverage_mem_of_smooth {v : Pl F} {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) {W} (hW : W ∈ 𝒱) (hs : FSmooth W) :
    eJ (IntegralGLSubgroup v (Fin n)) W ∈ 𝒱 := by
  obtain ⟨T, -, -, hT⟩ := integral_avg (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (J := (stab W).subgroupOf _)
    ((iff_stab.1 hs).preimage continuous_subtype_val)
  have : eJ (IntegralGLSubgroup v (Fin n)) W = ((T.card : ℂ)⁻¹) • ∑ t ∈ T, rt t.1 W := funext fun g => by
    rw [eJ, hT (fun k => W (g * k.1)) fun b j hj => by
      simpa [mul_assoc] using congrFun (mem_stab.1 (Subgroup.mem_subgroupOf.1 hj)) (g * b.1)]
    simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => h _ _ hW)
theorem sph_glob (sp : InSpecL l) (fo : InFourier ψ l) {ρ 𝒰} (hρ : l.Cusp ρ) (hU : IsCompL ψ l ρ 𝒰)
    {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0) {φ} (hφ : φ ∈ ρ) (h0 : avK m φ ≠ 0) {v} (hv : m v = 0) :
    ∃ W ∈ 𝒰 v, W ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k W = W := by
  classical
  by_contra hc
  have he : Continuous fun k : IntegralGLSubgroup v.1 (Fin n) => localToFiniteAdelicGL₂ v k.1 := (continuous_finitePlaceEmbeddingGL v).comp continuous_subtype_val
  have h1 : avK m φ ∈ ρ := conv_mem' sp continuous_subtype_val continuous_one cs_one hρ hφ
  have h2 := finSmooth_congruenceAverage hm φ
  have h3 := fun k => congruenceAverage_mul_right m φ (k := k)
  generalize avK m φ = φ' at h0 h1 h2 h3
  have := kill (ν := normalizedHaar (IntegralGLSubgroup v.1 (Fin n)) Set.univ) sp fo he continuous_one cs_one hρ hU h1 h2 fun W hW a => ?_
  · refine h0 (Eq.trans (funext fun g => ?_) this)
    have : ∀ k : IntegralGLSubgroup v.1 (Fin n), localToFiniteAdelicGL₂ v k.1 ∈ KfL S0 (Fin n) m := fun k v' => by
      by_cases e : v' = v
      · subst e; rw [(finitePlaceEmbeddingGL_spec _ _).1, hv, principalCongruenceSubgroupGL_zero]; exact k.2
      · rw [(finitePlaceEmbeddingGL_spec _ _).2 v' e]; exact one_mem _
    simp [WhittakerL2Bounds.conv, h3 _ (this _)]
  · have z : eJ (IntegralGLSubgroup v.1 (Fin n)) (W v) = 0 := by
      by_contra z
      refine hc ⟨_, integralGLAverage_mem_of_smooth (hU.1 v).1.1 (hW.1 v) ((hU.1 v).1.2.2.1 _ (hW.1 v)), z, fun k hk => funext fun g => ?_⟩
      simp only [rightTranslate_apply₂, eJ]
      rw [← integral_mul_left_eq_self (fun x : IntegralGLSubgroup v.1 (Fin n) => W v (g * x.1)) ⟨k, hk⟩]
      simp [mul_assoc]
    have : ∀ k : IntegralGLSubgroup v.1 (Fin n), whittakerEulerProduct W (a * localToFiniteAdelicGL₂ v k.1) =
        W v (GeneralLinearGroup.map (finiteAdeleEval v) a * k.1) * whittakerEulerProduct (Function.update W v 1) a := fun k => by
      rw [← rightTranslate_apply₂ (localToFiniteAdelicGL₂ v k.1) (whittakerEulerProduct W), ← tensorExtendAtPlace_self hW.2 v, rightTranslate_embP_extL]; rfl
    simp only [this, Pi.one_apply, one_mul, integral_mul_const]
    exact mul_eq_zero_of_left (congrFun z _) _
variable (S : Finset (Pf F S0))
abbrev LocalGLProduct₄ (n : ℕ) := ∀ v : S, GL (Fin n) (Fv F v.1.1)
abbrev νS (n : ℕ) : Measure (LocalGLProduct₄ S n) := Measure.pi fun v => localHaarGL n v.1.1
open Classical in
theorem exists_finiteAdelicGL_extend_by_one (x : LocalGLProduct₄ S n) : ∃ g : FiniteAdelicGL₅ F S0 n, ∀ v,
    GeneralLinearGroup.map (finiteAdeleEval v) g = if h : v ∈ S then x ⟨v, h⟩ else 1 :=
  exists_finiteAdelicGL_map_eq _ (S.finite_toSet.compl_mem_cofinite |> fun h => mem_of_superset h fun v hv => by
    have : v ∉ S := hv
    simp only [Set.mem_ofPred_eq, dif_neg this]; exact one_mem _)
def eS : LocalGLProduct₄ S n →* FiniteAdelicGL₅ F S0 n where
  toFun x := (exists_finiteAdelicGL_extend_by_one S x).choose
  map_one' := finiteAdelicGL_ext fun v => by rw [(exists_finiteAdelicGL_extend_by_one S 1).choose_spec]; simp
  map_mul' x y := finiteAdelicGL_ext fun v => by
    rw [map_mul, (exists_finiteAdelicGL_extend_by_one S _).choose_spec, (exists_finiteAdelicGL_extend_by_one S _).choose_spec, (exists_finiteAdelicGL_extend_by_one S _).choose_spec]
    split_ifs <;> simp
def prS : FiniteAdelicGL₅ F S0 n →* LocalGLProduct₄ S n := MonoidHom.pi fun v => GeneralLinearGroup.map (finiteAdeleEval v.1)
variable {S}
theorem map_evf_eS_of_mem (x : LocalGLProduct₄ S n) (v : S) : GeneralLinearGroup.map (finiteAdeleEval v.1) (eS S x) = x v :=
  ((exists_finiteAdelicGL_extend_by_one S x).choose_spec v.1).trans (dif_pos v.2)
theorem map_evf_eS_of_notMem (x : LocalGLProduct₄ S n) {v} (h : v ∉ S) : GeneralLinearGroup.map (finiteAdeleEval v) (eS S x) = 1 :=
  ((exists_finiteAdelicGL_extend_by_one S x).choose_spec v).trans (dif_neg h)
theorem projectionToPlaces_extendByOne (x : LocalGLProduct₄ S n) : prS S (eS S x) = x := funext (map_evf_eS_of_mem x)
theorem continuous_extendByOne : Continuous (eS S : LocalGLProduct₄ S n → _) :=
  continuous_finiteAdelicGL_of_components S (fun x v h => by rw [map_evf_eS_of_notMem x h]; exact one_mem _) fun v => by
    by_cases h : v ∈ S
    · simp only [map_evf_eS_of_mem _ ⟨v, h⟩]; exact continuous_apply _
    · simp only [map_evf_eS_of_notMem _ h]; exact continuous_const
theorem continuous_projectionToPlaces : Continuous (prS S : _ → LocalGLProduct₄ S n) := continuous_pi fun v => glMap_cont (continuous_finiteAdeleEval v.1)
theorem finiteAdelicAbs_S {g : FiniteAdelicGL₅ F S0 n} (h : ∀ v ∉ S, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ IntegralGLSubgroup v.1 (Fin n)) :
    finiteAdelicAbs F S0 g.val.det = ∏ v : S, ‖(prS S g v).val.det‖ := by
  have e : ∀ v, finiteAdeleEval v g.val.det = (GeneralLinearGroup.map (finiteAdeleEval v) g).val.det := fun v => RingHom.map_det _ _
  rw [finiteAdelicAbs, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
    by_contra h'; exact hv (by show ‖_‖ = _; rw [e, norm_det_integralGLSubgroup (h v h')]), ← Finset.prod_coe_sort]
  simp only [e]; rfl
theorem prodWhittaker_mul_extendByOne {W : LocalFunctionFamily₅ S0 n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (a : FiniteAdelicGL₅ F S0 n) : ∃ c : ℂ, ∀ x : LocalGLProduct₄ S n,
    whittakerEulerProduct W (a * eS S x) = (∏ v : S, W v (prS S a v * x v)) * c := by
  refine ⟨∏ᶠ v ∈ (S : Set (Pf F S0))ᶜ, W v (GeneralLinearGroup.map (finiteAdeleEval v) a), fun x => ?_⟩
  rw [whittakerEulerProduct, ← finprod_mem_univ, ← Set.union_compl_self (S : Set (Pf F S0)),
    finprod_mem_union' disjoint_compl_right
      ((finite_mulSupport_localFactors hW _).inter_of_right _) ((finite_mulSupport_localFactors hW _).inter_of_right _), finprod_mem_coe_finset,
    ← Finset.prod_coe_sort]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by rw [map_mul, map_evf_eS_of_mem]; rfl
  · exact finprod_mem_congr rfl fun v hv => by rw [map_mul, map_evf_eS_of_notMem x hv, mul_one]
end SymplecticTransfer.E2
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open AdelicSymplecticBasics
theorem lc_right {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {h : X → ℂ}
    (hl : IsLocallyConstant h) (hc : HasCompactSupport h) : ∀ᶠ y in 𝓝 (1 : X), ∀ x, h (x * y) = h x := by
  have h1 : ∀ᶠ y in 𝓝 (1 : X), ∀ x ∈ tsupport h, h (x * y) = h x :=
    hc.isCompact.eventually_forall_of_forall_eventually fun x _ => by
      have a := (continuous_snd.mul continuous_fst).tendsto' ((1 : X), x) x (mul_one x)
      filter_upwards [a (hl.eventually_eq x), (continuous_snd.tendsto ((1 : X), x)) (hl.eventually_eq x)]
        with p h1 h2 using h1.trans h2.symm
  filter_upwards [h1, (continuous_inv.tendsto' (1 : X) 1 inv_one) h1] with y a b x
  by_cases hx : x ∈ tsupport h
  · exact a x hx
  · by_contra e
    rw [image_eq_zero_of_notMem_tsupport hx] at e
    have := b _ (subset_tsupport h e)
    rw [mul_inv_cancel_right, image_eq_zero_of_notMem_tsupport hx] at this
    exact e this.symm
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {ψ : GlobalAddCharacter F S0} {l : LeviMeasureData F S0 n} {S : Finset (Pf F S0)}
theorem exists_level {h : LocalGLProduct₄ S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h) :
    ∃ m : Pf F S0 → ℕ, (∀ v ∉ S, m v = 0) ∧ ∀ k ∈ KfL S0 (Fin n) m, ∀ x, h (x * prS S k) = h x := by
  classical
  obtain ⟨m, -, hm⟩ := exists_adelicCongruenceGL_subset_of_nhds_one ((continuous_projectionToPlaces.tendsto' 1 1 (map_one _)) (lc_right hl hc))
  refine ⟨fun v => if v ∈ S then m v else 0, fun v hv => if_neg hv, fun k hk => ?_⟩
  have := hm (eS S (prS S k)) fun v => by
    by_cases e : v ∈ S
    · rw [map_evf_eS_of_mem _ ⟨v, e⟩]; have := hk v; simp only [if_pos e] at this; exact this
    · rw [map_evf_eS_of_notMem _ e]; exact one_mem _
  rwa [Set.mem_preimage, projectionToPlaces_extendByOne] at this
open Classical in
def sg (u : S) : GL (Fin n) (Fv F u.1.1) →* LocalGLProduct₄ S n := MonoidHom.mulSingle (fun v : S => GL (Fin n) (Fv F v.1.1)) u
theorem singlePlace_apply_self (u : S) (a : GL (Fin n) (Fv F u.1.1)) : sg u a u = a := by simp [sg]
theorem singleAtPlace_apply_of_ne {u v : S} (h : v ≠ u) (a : GL (Fin n) (Fv F u.1.1)) : sg u a v = 1 := by simp [sg, h]
theorem continuous_singlePlace (u : S) : Continuous (sg u : _ → LocalGLProduct₄ S n) := continuous_pi fun v => by
  by_cases h : v = u
  · subst h; simp only [singlePlace_apply_self]; exact continuous_id
  · simp only [singleAtPlace_apply_of_ne h]; exact continuous_const
def LocalUnipotentInProduct (u : S) (wt : Fin n → ℤ) : Subgroup (LocalGLProduct₄ S n) :=
  (unipotentRadicalGL wt (Fv F u.1.1)).comap (Pi.evalMonoidHom _ u) ⊓ ⨅ v ≠ u, (Pi.evalMonoidHom _ v).ker
theorem mem_localUnipotentInProduct_iff {u : S} {wt} {x : LocalGLProduct₄ S n} : x ∈ LocalUnipotentInProduct u wt ↔ x u ∈ unipotentRadicalGL wt (Fv F u.1.1) ∧ ∀ v ≠ u, x v = 1 := by
  simp [LocalUnipotentInProduct]
theorem isClosed_localUnipotentInProduct (u : S) (wt : Fin n → ℤ) : IsClosed (LocalUnipotentInProduct u wt : Set (LocalGLProduct₄ S n)) := by
  have : (LocalUnipotentInProduct u wt : Set (LocalGLProduct₄ S n)) = (fun x => x u) ⁻¹' (unipotentRadicalGL wt (Fv F u.1.1)) ∩ ⋂ v ≠ u, {x | x v = 1} := by
    ext x; simp [mem_localUnipotentInProduct_iff]
  rw [this]
  exact ((isClosed_unipotentRadicalGL wt).preimage (continuous_apply u)).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const)
open Classical in
def NSe (u : S) (wt : Fin n → ℤ) : unipotentRadicalGL wt (Fv F u.1.1) ≃ₜ* LocalUnipotentInProduct u wt where
  toFun a := ⟨sg u a.1, mem_localUnipotentInProduct_iff.2 ⟨by simp [singlePlace_apply_self], fun v h => singleAtPlace_apply_of_ne h _⟩⟩
  invFun x := ⟨x.1 u, (mem_localUnipotentInProduct_iff.1 x.2).1⟩
  left_inv a := by simp [singlePlace_apply_self]
  right_inv x := Subtype.ext (funext fun v => by
    by_cases h : v = u
    · subst h; simp [singlePlace_apply_self]
    · simp [singleAtPlace_apply_of_ne h, (mem_localUnipotentInProduct_iff.1 x.2).2 v h])
  map_mul' a b := Subtype.ext (map_mul (sg u) _ _)
  continuous_toFun := ((continuous_singlePlace u).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_apply u).comp continuous_subtype_val).subtype_mk _
instance : (νS S n).IsInvInvariant := haar_inv_of_right _
open Classical in
theorem cusp_T (hB : InBruhat) {α : LocalGLProduct₄ S n → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) (u : S)
    (H2 : ∀ j, 1 ≤ j → j < n → ∀ ν : Measure (unipotentRadicalGL (om n j) (Fv F u.1.1)), ν.IsHaarMeasure →
      ∀ x y, ∫ a, α (x * sg u a.1 * y) ∂ν = 0)
    {Ψ : NormOneAdelicGL F S0 n → ℂ} (c : Continuous Ψ) (i : ∀ γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 _), ∀ g, Ψ (γ * g) = Ψ g) :
    Cuspidal ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _)
      (WhittakerL2Bounds.conv (νS S n) (fun x => (finiteAdelicToNormOne (eS S x))⁻¹) α Ψ) := by
  rintro _ ⟨c0, ⟨b, hb⟩, rfl⟩
  have ew : (fun a => if a ≤ c0 then 1 else 0) = om n (c0 + 1) := funext fun a => by
    simp [om]
  rw [ew]
  set wt := om n (c0 + 1)
  intro ρ E q g
  have := locallyCompactSpace_closed_subgroup (isClosed_localUnipotentInProduct u wt)
  have : (haarAny (unipotentRadicalGL wt (Fv F u.1.1))).IsMulRightInvariant := haar_right_uni (isClosed_unipotentRadicalGL wt)
    (fun a ha i j hij => mem_unipotentRadicalGL.1 ha i j (by
      have : (j : ℕ) ≤ i := hij
      simp only [wt, om]; split_ifs <;> omega)) _
  let e := NSe u wt
  have me : Measurable e := e.continuous.measurable
  have : ((haarAny _).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have : ((haarAny _).map e).IsMulRightInvariant := ⟨fun a => by
    rw [Measure.map_map (measurable_mul_const a) me,
      show (· * a) ∘ e = e ∘ (· * e.symm a) from funext fun x => by simp,
      ← Measure.map_map me (measurable_mul_const _), map_mul_right_eq_self]⟩
  let y := prS S g.1.2
  have := cusp_abs hB (νS S n) (j := finiteAdelicToNormOne.comp (eS S)) (continuous_finiteToNormOneAdelicGL.comp continuous_extendByOne) hα hs c i q (isClosed_localUnipotentInProduct u wt)
    ((haarAny _).map e) (fun a ha => ?_) (fun x y => ?_) (g' := g * (finiteAdelicToNormOne (eS S y))⁻¹) (fun x => ?_) y
  · simpa using this
  · have : ((1, eS S a) : AdelicGL F S0 (Fin n)) ∈ adelicUnipotentRadicalGL F S0 _ wt := mem_adelicRadicalGL_iff.2 ⟨Rad.one _, radical_iff_forall_finiteAdeleEval.2 fun v => by
      refine mem_unipotentRadicalGL.1 (?_ : GeneralLinearGroup.map (finiteAdeleEval v) (eS S a) ∈ _)
      by_cases h : v ∈ S
      · rw [map_evf_eS_of_mem a ⟨v, h⟩]
        by_cases h' : (⟨v, h⟩ : S) = u
        · subst h'; exact (mem_localUnipotentInProduct_iff.1 ha).1
        · rw [(mem_localUnipotentInProduct_iff.1 ha).2 _ h']; exact one_mem _
      · rw [map_evf_eS_of_notMem a h]; exact one_mem _⟩
    show pj (1, eS S a) ∈ _
    rw [normOneProjection_of_mem (adelicRadicalGL_le_normOne _ this)]; exact this
  · rw [show (e : _ → _) = e.toHomeomorph.toMeasurableEquiv from rfl, integral_map_equiv]
    exact H2 _ (by omega) (by have : (c0 : ℕ) < b := hb; omega) _ inferInstance x y
  · rw [← normOneProjection_coe g]
    simp only [MonoidHom.comp_apply, jf_eq_normOneProjection, ← normOneProjection_inv, ← normOneProjection_mul]
    refine congrArg pj (Prod.ext (by simp) (finiteAdelicGL_ext fun v => ?_))
    simp only [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv]
    by_cases h : v ∈ S
    · rw [map_evf_eS_of_mem y ⟨v, h⟩, show y ⟨v, h⟩ = GeneralLinearGroup.map (finiteAdeleEval v) g.1.2 from rfl]; simp
    · simp [map_evf_eS_of_notMem _ h]
theorem Γ1_fin (K : Set (NormOneAdelicGL F S0 n)) (hK : IsCompact K) : 
    (K ∩ ((ΓL F S0 (Fin n)).subgroupOf (G1 F S0 (Fin n)) : Subgroup (NormOneAdelicGL F S0 n))).Finite :=
  ((ΓL_inter (hK.image continuous_subtype_val)).preimage Subtype.val_injective.injOn).subset
    fun _ h => ⟨⟨_, h.1, rfl⟩, h.2⟩
theorem exists_Ψ {h : LocalGLProduct₄ S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (H1 : ∀ x x', h x ≠ 0 → h x' ≠ 0 → ∏ v, ‖(x v).val.det‖ = ∏ v, ‖(x' v).val.det‖) (m : Pf F S0 → ℕ) :
    ∃ Ψ : NormOneAdelicGL F S0 n → ℂ, Continuous Ψ ∧ (∀ γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 _), ∀ g, Ψ (γ * g) = Ψ g) ∧
      (∃ C, ∀ g, ‖Ψ g‖ ≤ C) ∧ ∀ k ∈ KfL S0 (Fin n) m, ∀ x, h x ≠ 0 → Ψ (finiteAdelicToNormOne (eS S x * k)⁻¹) = h (x * prS S k) := by
  have hs : IsCompact (Function.support h) :=
    hc.isCompact.of_isClosed_subset (hl.isClopen_fiber 0).compl.isClosed (subset_tsupport h)
  have ab : ∀ k ∈ KfL S0 (Fin n) m, ∀ x, abDet ((1, eS S x * k) : AdelicGL F S0 (Fin n)) = ∏ v, ‖(x v).val.det‖ :=
    fun k hk x => by
      rw [abDet, finiteAdelicAbs_S (S := S) fun v hv => by
        rw [map_mul, map_evf_eS_of_notMem x hv, one_mul]; exact principalCongruenceSubgroupGL_le₄ _ (hk v)]
      simp only [Units.val_one, det_one, semilocalAbs_one, one_mul, map_mul, projectionToPlaces_extendByOne, Pi.mul_apply, Units.val_mul, det_mul,
        norm_mul]
      exact Finset.prod_congr rfl fun v _ => by
        rw [show ‖(prS S k v).val.det‖ = 1 from norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ (hk v)), mul_one]
  have H := poincare_exists_invariant_bounded_extension (Γ1_fin (F := F) (S0 := S0) (n := n))
    (((isCompact_adelicCongruenceGL m).prod hs).image (f := fun p => finiteAdelicToNormOne (eS S p.2 * p.1)⁻¹)
      (continuous_finiteToNormOneAdelicGL.comp ((continuous_extendByOne.comp continuous_snd).mul continuous_fst).inv))
    (θ := fun g => h (prS S g.1.2)⁻¹) ?_
    (hl.continuous.comp (continuous_projectionToPlaces.comp (continuous_snd.comp continuous_subtype_val)).inv)
  · obtain ⟨Ψ, a, b, c, d⟩ := H
    refine ⟨Ψ, a, b, c, fun k hk x hx => (d _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩).trans ?_⟩
    simp only [jf_eq_normOneProjection, normOneProjection_snd]
    rw [map_inv, inv_inv, map_mul, projectionToPlaces_extendByOne]
  rintro γ hγ _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
  obtain ⟨γ0, h0⟩ := mem_ΓL.1 (Subgroup.mem_subgroupOf.1 hγ)
  have e1 := congrArg (fun g : NormOneAdelicGL F S0 n => g.1.1) e
  have t : ∀ a : FiniteAdelicGL₅ F S0 n, tA ((1, a⁻¹) : AdelicGL F S0 (Fin n)) = -tA ((1, a) : AdelicGL F S0 (Fin n)) := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← tA_mul_eq_add]; simp [tA, show ((1, 1) : AdelicGL F S0 (Fin n)) = 1 from rfl, abDet_one])
  simp only [Subgroup.coe_mul, jf_eq_normOneProjection, normOneProjection_val, Prod.fst_mul, mul_one, t] at e1
  simp only [tA, ab _ hp.1, ab _ hp'.1, H1 _ _ hp.2 hp'.2] at e1
  have e2 : GeneralLinearGroup.map (toSemilocalRing F S0) γ0 = 1 := by
    rw [← h0] at e1; exact (mul_eq_right.1 e1.symm)
  have : γ0 = 1 := Units.ext (Matrix.ext fun i j => toSemilocalRing_injective (S0 := S0) (by
    have := congrArg (fun g : GL (Fin n) (RR F S0) => g.val i j) e2
    simp only [GeneralLinearGroup.map_apply, Units.val_one] at this ⊢
    rw [this]; simp [Matrix.one_apply, apply_ite (toSemilocalRing F S0)]))
  exact Subtype.ext (by rw [← h0, this, rationalGL_one]; rfl)
set_option maxHeartbeats 800000 in
open Classical in
theorem glob (hB : InBruhat) (sp : InSpecL l) (fo : InFourier ψ l) (fl : FlathUniquenessGL ψ l)
    {h : LocalGLProduct₄ S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (H1 : ∀ x x', h x ≠ 0 → h x' ≠ 0 → ∏ v, ‖(x v).val.det‖ = ∏ v, ‖(x' v).val.det‖) (u : S)
    (H2 : ∀ j, 1 ≤ j → j < n → ∀ ν : Measure (unipotentRadicalGL (om n j) (Fv F u.1.1)), ν.IsHaarMeasure →
      ∀ x y, ∫ a, h (x * sg u a.1 * y) ∂ν = 0)
    (H3 : ∀ ρ 𝒰, l.Cusp ρ → IsCompL ψ l ρ 𝒰 →
      (∀ v ∉ S, ∃ W ∈ 𝒰 v, W ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k W = W) → ∀ W, IsPureWhittakerTensorGL 𝒰 W →
      ∀ a : LocalGLProduct₄ S n, ∫ x, h x * ∏ v : S, W v (a v * x v) ∂νS S n = 0) : h = 0 := by
  obtain ⟨m, hm, hK⟩ := exists_level hl hc
  have hm' : ∀ᶠ v in cofinite, m v = 0 := mem_of_superset S.finite_toSet.compl_mem_cofinite hm
  obtain ⟨Ψ, c, i, ⟨C, hC⟩, hΨ⟩ := exists_Ψ hl hc H1 m
  have := l.m.haar
  have := sp.1
  have : IsFiniteMeasure (l.m.μ.restrict l.m.D) := ⟨by simpa using sp.2.1⟩
  have L2 : MemLp Ψ 2 (l.m.μ.restrict l.m.D) := .of_bound c.aestronglyMeasurable C (ae_of_all _ hC)
  have hj : Continuous fun x => finiteAdelicToNormOne (eS S x : FiniteAdelicGL₅ F S0 n) := continuous_finiteToNormOneAdelicGL.comp continuous_extendByOne
  have hk : Continuous fun k : KfL S0 (Fin n) m => finiteAdelicToNormOne k.1 := continuous_finiteToNormOneAdelicGL.comp continuous_subtype_val
  have hs' : HasCompactSupport (star h) := hc.comp_left (star_zero ℂ)
  obtain ⟨c1, i1, l1⟩ := conv_L2 (ν := νS S n) l.m.fd hj.inv hl.continuous.star hs' c i L2
  have cu := cusp_T hB hl.continuous.star hs' u (fun j a b ν hν x y => by
    simp only [Pi.star_apply, ← starRingEnd_apply, integral_conj, H2 j a b ν hν, map_zero]) c i
  have s1 : HasCompactSupport (star (1 : KfL S0 (Fin n) m → ℂ)) := by rw [star_one]; exact cs_one
  have A := sp.2.2.2.2 _ (WhittakerL2Bounds.conv_C2 (ν := normalizedHaar (KfL S0 (Fin n) m) Set.univ) l.m.fd hk.inv.measurable
    (continuous_one.star.integrable_of_hasCompactSupport s1) (lb hk.inv s1 c1) ⟨c1, i1, l1, cu⟩)
    fun ρ hρ φ hφ => ?_
  · have e := congrFun A 1
    have e2 : ∀ (k : KfL S0 (Fin n) m) x, star (h x) * Ψ ((finiteAdelicToNormOne k.1)⁻¹ * (finiteAdelicToNormOne (eS S x))⁻¹) = (‖h x‖ ^ 2 : ℝ) := fun k x => by
      by_cases hx : h x = 0
      · simp [hx]
      · rw [← _root_.mul_inv_rev, ← map_mul, ← map_inv, hΨ _ k.2 x hx, hK _ k.2]
        simp [Complex.conj_mul']
    simp only [WhittakerL2Bounds.conv, Pi.inv_apply, one_mul, star_one, Pi.one_apply, Pi.star_apply] at e
    simp only [e2, integral_const, probReal_univ,
      one_smul, integral_complex_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero] at e
    have cn : Continuous fun x => ‖h x‖ ^ 2 := hl.continuous.norm.pow 2
    funext x
    by_contra hx
    exact (cn.integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
      (fun x => by positivity) (x := x) (by simpa using hx)).ne' e
  · have p := hρ.1.1 hφ
    have h1 : avK m φ ∈ ρ := conv_mem' sp continuous_subtype_val continuous_one cs_one hρ hφ
    have p1 := hρ.1.1 h1
    refine (adj l.m.fd hk continuous_one cs_one p.1 p.2.1 p.2.2.1 c1 i1 l1).trans
      ((adj l.m.fd hj hl.continuous hc p1.1 p1.2.1 p1.2.2.1 c i L2).trans ?_)
    have : WhittakerL2Bounds.conv (νS S n) (fun x => finiteAdelicToNormOne (eS S x)) h (avK m φ) = 0 := by
      by_cases h0 : avK m φ = 0
      · rw [h0]; funext g; simp [WhittakerL2Bounds.conv]
      obtain ⟨𝒰, hU⟩ := (fl ρ hρ).1
      refine kill sp fo continuous_extendByOne hl.continuous hc hρ hU h1 (finSmooth_congruenceAverage hm' φ) fun W hW a => ?_
      obtain ⟨c, hc⟩ := prodWhittaker_mul_extendByOne (S := S) hW.2 a
      simp only [hc, ← mul_assoc, integral_mul_const]
      rw [H3 ρ 𝒰 hρ hU (fun v hv => sph_glob sp fo hρ hU hm' hφ h0 (hm v hv)) W hW, zero_mul]
    simp [this]
end SymplecticTransfer.E2
end
end
