import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (mem_int_iff int_coe isCompact_int)
variable {K : Type} [Field K] [NumberField K]
theorem int_open (v : Pl K) : IsOpen (v.adicCompletionIntegers K : Set (Fv K v)) :=
  Valued.isOpen_valuationSubring _
instance instT2SpaceFiniteAdeles : T2Space (FiniteAdeles₄ K) := inferInstanceAs <|
  T2Space (Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K])
instance finiteAdelesLocallyCompact : LocallyCompactSpace (FiniteAdeles₄ K) :=
  haveI : Fact (∀ v : Pl K, IsOpen (v.adicCompletionIntegers K : Set (Fv K v))) := ⟨int_open⟩
  RestrictedProduct.locallyCompactSpace_of_addGroup (fun v : Pl K => Fv K v)
    (B := fun v => v.adicCompletionIntegers K)
    (.of_forall fun v => by rw [int_coe]; exact isCompact_int v)
theorem ev_int (x : FiniteAdeles₄ K) : ∀ᶠ v in cofinite, ‖ev v x‖ ≤ 1 := by
  filter_upwards [x.2] with v hv using (mem_int_iff _).1 hv
theorem ev_alg (v : Pl K) (a : K) : ev v (algebraMap K (FiniteAdeles₄ K) a) = toV v a := rfl
theorem cof_le (T : Finset (Pl K)) : cofinite ≤ 𝓟 ((T : Set (Pl K))ᶜ) :=
  le_principal_iff.2 T.finite_toSet.compl_mem_cofinite
def AfT (T : Finset (Pl K)) : Set (FiniteAdeles₄ K) := {x | ∀ v ∉ T, ‖ev v x‖ ≤ 1}
theorem isOpen_integralOutside₃ (T : Finset (Pl K)) : IsOpen (AfT T) := by
  have := RestrictedProduct.isOpen_forall_imp_mem (R := fun v : Pl K => Fv K v) int_open
    (p := fun v => v ∉ T)
  have e : AfT T = {f : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] | ∀ v, v ∉ T →
      f.1 v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} :=
    Set.ext fun x => forall₂_congr fun v _ => (mem_int_iff _).symm
  rw [e]; exact this
theorem exists_mem_integralOutside (x : FiniteAdeles₄ K) : ∃ T, x ∈ AfT T :=
  ⟨(ev_int x).toFinset, fun v hv => by simpa using hv⟩
theorem exists_subset_integralOutside_of_isCompact {C : Set (FiniteAdeles₄ K)} (hK : IsCompact C) : ∃ T, C ⊆ AfT T := by
  classical
  refine hK.elim_directed_cover AfT isOpen_integralOutside₃ (fun x _ => Set.mem_iUnion.2 (exists_mem_integralOutside x)) ?_
  exact directed_of_isDirected_le fun T T' h x hx v hv => hx v fun h' => hv (Finset.mem_of_subset h h')
instance finiteAdelesSecondCountable : SecondCountableTopology (FiniteAdeles₄ K) := by
  have (T : Finset (Pl K)) : SecondCountableTopology (AfT T) := by
    have h1 := (RestrictedProduct.isEmbedding_coe_of_principal (R := fun v : Pl K => Fv K v)
      (A := fun v => v.adicCompletionIntegers K)
      (S := (T : Set (Pl K))ᶜ)).secondCountableTopology
    have h2 := (RestrictedProduct.isEmbedding_inclusion_principal (R := fun v : Pl K => Fv K v)
      (A := fun v => v.adicCompletionIntegers K) (cof_le T)).toHomeomorph.symm.secondCountableTopology
    rw [RestrictedProduct.range_inclusion] at h2
    have e : AfT T = {x : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] |
        ∀ᶠ v in 𝓟 ((T : Set (Pl K))ᶜ), x v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} := by
      ext x; exact forall₂_congr fun v _ => (mem_int_iff _).symm
    rw [e]; exact h2
  exact TopologicalSpace.secondCountableTopology_of_countable_cover isOpen_integralOutside₃
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_mem_integralOutside x))
theorem ev_cont (v : Pl K) : Continuous (ev v) := RestrictedProduct.continuous_eval v
def FiniteAdeles₄.mk' (x : (v : Pl K) → Fv K v) (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) : FiniteAdeles₄ K :=
  ⟨x, h.mono fun v hv => (mem_int_iff (x v)).2 hv⟩
@[simp] theorem ev_mk' (x : (v : Pl K) → Fv K v) (h) (v) : ev v (FiniteAdeles₄.mk' x h) = x v := rfl
variable (K) in
def IntegralFiniteAdeles₃ : Subring (FiniteAdeles₄ K) where
  carrier := {x | ∀ v, ‖ev v x‖ ≤ 1}
  mul_mem' ha hb v := by rw [map_mul, norm_mul]; exact mul_le_one₀ (ha v) (norm_nonneg _) (hb v)
  one_mem' v := by simp
  add_mem' ha hb v := by rw [map_add]; exact SymplecticTransfer.norm_add_le_of_le_local (ha v) (hb v)
  zero_mem' v := by simp
  neg_mem' ha v := by rw [map_neg, norm_neg]; exact ha v
theorem mem_integralFiniteAdeles {x : FiniteAdeles₄ K} : x ∈ IntegralFiniteAdeles₃ K ↔ ∀ v, ‖ev v x‖ ≤ 1 := Iff.rfl
theorem isOpen_integralFiniteAdeles₄ : IsOpen (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
  convert isOpen_integralOutside₃ (K := K) ∅ using 1
  ext x; simp [AfT, mem_integralFiniteAdeles]
theorem isCompact_integralFiniteAdeles₄ : IsCompact (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
  have (v : Pl K) : CompactSpace (v.adicCompletionIntegers K : Set (Fv K v)) :=
    isCompact_iff_compactSpace.1 (by rw [int_coe]; exact isCompact_int v)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Pl K => Fv K v) (A := fun v => v.adicCompletionIntegers K)
    (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  have e : (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) = {f : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] |
      ∀ v, f.1 v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} :=
    Set.ext fun x => forall_congr' fun v => (mem_int_iff _).symm
  rw [e]; exact h
theorem continuous_finiteAdeles_of_components₃ {X : Type*} [TopologicalSpace X] {f : X → FiniteAdeles₄ K} (T : Finset (Pl K))
    (hT : ∀ x, ∀ v ∉ T, ‖ev v (f x)‖ ≤ 1) (h : ∀ v, Continuous fun x => ev v (f x)) :
    Continuous f := by
  let g : X → Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K]_[𝓟 ((T : Set (Pl K))ᶜ)] :=
    fun x => ⟨(f x).1, fun v hv => (mem_int_iff _).2 (hT x v hv)⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal_iff_forall.2 h
  exact (RestrictedProduct.continuous_inclusion (cof_le T)).comp hg
def abF (x : (FiniteAdeles₄ K)ˣ) : ℝ := ∏ᶠ v, ‖ev v x.val‖
theorem nrm_mul_inv (x : (FiniteAdeles₄ K)ˣ) (v) : ‖ev v x.val‖ * ‖ev v (x⁻¹).val‖ = 1 := by
  rw [← norm_mul, ← map_mul]; simp
theorem nrm_one {x : (FiniteAdeles₄ K)ˣ} {v} (h : ‖ev v x.val‖ ≤ 1) (h' : ‖ev v (x⁻¹).val‖ ≤ 1) :
    ‖ev v x.val‖ = 1 := le_antisymm h (by
  nlinarith [nrm_mul_inv x v, norm_nonneg (ev v x.val), norm_nonneg (ev v (x⁻¹).val)])
theorem finite_mulSupport_norm_ev (x : (FiniteAdeles₄ K)ˣ) : (Function.mulSupport fun v => ‖ev v x.val‖).Finite :=
  ((ev_int x.val).and (ev_int (x⁻¹).val)).mono fun _ h => nrm_one h.1 h.2
theorem finiteIdelicNorm_one : abF (1 : (FiniteAdeles₄ K)ˣ) = 1 := by simp [abF]
theorem finiteIdelicNorm_mul (x y : (FiniteAdeles₄ K)ˣ) : abF (x * y) = abF x * abF y := by
  simp only [abF, Units.val_mul, map_mul, norm_mul]
  exact finprod_mul_distrib (finite_mulSupport_norm_ev x) (finite_mulSupport_norm_ev y)
theorem finiteIdeleNorm_pos₂ (x : (FiniteAdeles₄ K)ˣ) : 0 < abF x := by
  rw [abF, finprod_eq_prod _ (finite_mulSupport_norm_ev x)]
  exact Finset.prod_pos fun v _ => norm_pos_iff.2 (x.isUnit.map (ev v)).ne_zero
theorem finiteIdeleNorm_eq_one_of_integral {a : (FiniteAdeles₄ K)ˣ} (h : a.val ∈ IntegralFiniteAdeles₃ K) (h' : (a⁻¹).val ∈ IntegralFiniteAdeles₃ K) : abF a = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => nrm_one (h v) (h' v)
variable (K) in
def IntegralFiniteAdeleUnits : Subgroup (FiniteAdeles₄ K)ˣ where
  carrier := {a | a.val ∈ IntegralFiniteAdeles₃ K ∧ (a⁻¹).val ∈ IntegralFiniteAdeles₃ K}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact mul_mem hb.2 ha.2⟩
  one_mem' := ⟨one_mem _, one_mem _⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩
theorem mem_integralFiniteAdeleUnits_iff {a : (FiniteAdeles₄ K)ˣ} : a ∈ IntegralFiniteAdeleUnits K ↔ ∀ v, ‖ev v a.val‖ = 1 :=
  ⟨fun h v => nrm_one (h.1 v) (h.2 v), fun h => ⟨fun v => (h v).le, fun v => by
    have := nrm_mul_inv a v; rw [h, one_mul] at this; exact this.le⟩⟩
theorem isOpen_integralFiniteAdeleUnits : IsOpen (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ) :=
  (isOpen_integralFiniteAdeles₄.preimage Units.continuous_val).inter (isOpen_integralFiniteAdeles₄.preimage Units.continuous_coe_inv)
theorem isCompact_UO : IsCompact (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ) :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_integralFiniteAdeles₄.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 isCompact_integralFiniteAdeles₄))
theorem isLocallyConstant_finiteIdeleNorm : IsLocallyConstant (abF (K := K)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have ho : IsOpen {b : (FiniteAdeles₄ K)ˣ | a⁻¹ * b ∈ IntegralFiniteAdeleUnits K} := isOpen_integralFiniteAdeleUnits.preimage (by fun_prop)
  filter_upwards [ho.mem_nhds (by simp [one_mem])] with b hb
  have : b = a * (a⁻¹ * b) := by simp
  rw [this, finiteIdelicNorm_mul, finiteIdeleNorm_eq_one_of_integral hb.1 hb.2, mul_one]
theorem ideleNorm_eq_prod (x : IdeleGroup₃ K) :
    abI x = (∏ w, |(x.1.1 w : ℝ)|) * (∏ w, ‖(x.1.2 w : ℂ)‖ ^ 2) * abF x.2 := rfl
theorem ideleNorm_one₂ : abI (1 : IdeleGroup₃ K) = 1 := by simp [abI]
theorem ideleNorm_mul₃ (x y : IdeleGroup₃ K) : abI (x * y) = abI x * abI y := by
  simp only [ideleNorm_eq_prod, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul, abs_mul, norm_mul,
    mul_pow, Finset.prod_mul_distrib, finiteIdelicNorm_mul]
  ring
theorem ideleNorm_pos₂ (x : IdeleGroup₃ K) : 0 < abI x := by
  rw [ideleNorm_eq_prod]
  exact mul_pos (mul_pos (Finset.prod_pos fun w _ => abs_pos.2 (Units.ne_zero _))
    (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (Units.ne_zero _)) _)) (finiteIdeleNorm_pos₂ _)
theorem ideleNorm_inv (x : IdeleGroup₃ K) : abI x⁻¹ = (abI x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ideleNorm_mul₃, inv_mul_cancel, ideleNorm_one₂])
theorem continuous_ideleNorm₃ : Continuous (abI (K := K)) := by
  have := (isLocallyConstant_finiteIdeleNorm (K := K)).continuous
  simp only [funext (ideleNorm_eq_prod (K := K))]
  fun_prop
theorem abs_realEmbedding_eq_place (w : RP K) (a : K) : |reE w a| = w.1 a := InfinitePlace.norm_embedding_of_isReal w.2 a
theorem norm_complexEmbedding_eq_place (w : CP K) (a : K) : ‖coE w a‖ = w.1 a := w.1.norm_embedding_eq a
theorem prod_inf {α : Type*} [CommMonoid α] (f : InfinitePlace K → α) :
    ∏ w, f w = (∏ w : RP K, f w.1) * ∏ w : CP K, f w.1 := by
  convert InfinitePlace.prod_eq_prod_mul_prod f
theorem ideleNorm_principal_eq_one (a : Kˣ) : abI (principalIdele₂ K a) = 1 := by
  rw [← prod_abs_eq_one a.ne_zero, prod_inf, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine congrArg₂ _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_)
    (Finset.prod_congr rfl fun w _ => ?_)) rfl
  · rw [InfinitePlace.mult_isReal, pow_one]; exact abs_realEmbedding_eq_place w a
  · rw [InfinitePlace.mult_isComplex]; exact congrArg (· ^ 2) (norm_complexEmbedding_eq_place w a)
def dK (K : Type) [Field K] [NumberField K] : ℕ := Fintype.card (RP K) + 2 * Fintype.card (CP K)
theorem dK_pos : 0 < dK K := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases w.isReal_or_isComplex with h | h
  · have : Nonempty (RP K) := ⟨⟨w, h⟩⟩
    have := Fintype.card_pos (α := RP K); unfold dK; omega
  · have : Nonempty (CP K) := ⟨⟨w, h⟩⟩
    have := Fintype.card_pos (α := CP K); unfold dK; omega
theorem ideleNorm_archimedeanScalar (t : ℝ) : abI (aI t : IdeleGroup₃ K) = Real.exp (dK K * t) := by
  simp [ideleNorm_eq_prod, aI, finiteIdelicNorm_one, dK, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  ring
theorem archimedeanScalarIdele_add (s t : ℝ) : (aI (s + t) : IdeleGroup₃ K) = aI s * aI t := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (by simp [aI])
  · simp [aI, Real.exp_add]
  · simp [aI, Complex.exp_add]
theorem archimedeanScalarIdele_zero : (aI 0 : IdeleGroup₃ K) = 1 := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) rfl <;> simp [aI]
theorem aI_neg_eq_inv (t : ℝ) : (aI (-t) : IdeleGroup₃ K) = (aI t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← archimedeanScalarIdele_add, neg_add_cancel, archimedeanScalarIdele_zero])
theorem aI_nat_mul_eq_pow (n : ℕ) (t : ℝ) : (aI (n * t) : IdeleGroup₃ K) = aI t ^ n := by
  induction n with
  | zero => simp [archimedeanScalarIdele_zero]
  | succ n ih => rw [pow_succ, ← ih, ← archimedeanScalarIdele_add]; congr 1; push_cast; ring
theorem continuous_archimedeanScalarIdele : Continuous (aI : ℝ → IdeleGroup₃ K) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_))
    continuous_const
  · exact Units.continuous_iff.2 ⟨Real.continuous_exp, Real.continuous_exp.inv₀ Real.exp_ne_zero⟩
  · have : Continuous fun t : ℝ => Complex.exp t := by fun_prop
    exact Units.continuous_iff.2 ⟨this, this.inv₀ fun _ => Complex.exp_ne_zero _⟩
theorem continuous_update_finiteAdele (v : Pl K) {a : FiniteAdeles₄ K} (ha : a ∈ IntegralFiniteAdeles₃ K) : Continuous (upd v a) := by
  refine continuous_finiteAdeles_of_components₃ {v} (fun x w hw => by rw [ev_update_ne (by simpa using hw)]; exact ha w) fun w => ?_
  by_cases h : w = v
  · subst h; simp only [ev_update_self]; exact continuous_id
  · simp only [ev_update_ne h]; exact continuous_const
theorem continuous_localIdeleInclusion (v : Pl K) : Continuous (localIdeleEmbedding₂ v) :=
  continuous_const.prodMk (Units.continuous_iff.2 ⟨(continuous_update_finiteAdele v (one_mem _)).comp Units.continuous_val,
    (continuous_update_finiteAdele v (one_mem _)).comp Units.continuous_coe_inv⟩)
def jIH (v : Pl K) : (Fv K v)ˣ →* IdeleGroup₃ K := MonoidHom.mk' (localIdeleEmbedding₂ v) fun x y =>
  Prod.ext (by simp [localIdeleEmbedding₂]) (Units.ext (ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [localIdeleEmbedding₂, ev_update_self]
    · simp [localIdeleEmbedding₂, ev_update_ne h]))
theorem localIdeleInclusion_mul (v : Pl K) (x y) : localIdeleEmbedding₂ v (x * y) = localIdeleEmbedding₂ v x * localIdeleEmbedding₂ v y := (jIH v).map_mul x y
theorem ideleNorm_localIdeleInclusion (v : Pl K) (x : (Fv K v)ˣ) : abI (localIdeleEmbedding₂ v x) = ‖x.val‖ := by
  have : abF (localIdeleEmbedding₂ v x).2 = ‖x.val‖ := by
    rw [abF, finprod_eq_single _ v fun w h => by simp [localIdeleEmbedding₂, ev_update_ne h]]
    simp [localIdeleEmbedding₂, ev_update_self]
  rw [ideleNorm_eq_prod, this]; simp [localIdeleEmbedding₂]
theorem K_discrete {C : Set (((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K)} (hK : IsCompact C) :
    {x : K | ((fun w => reE w x, fun w => coE w x), algebraMap K _ x) ∈ C}.Finite := by
  classical
  obtain ⟨T, hT⟩ := exists_subset_integralOutside_of_isCompact (hK.image continuous_snd)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => (x.1, fun v : T => ev v.1 x.2))
    (continuous_fst.prodMk (continuous_pi fun v => (ev_cont v.1).comp continuous_snd)).continuousOn
  refine (SymplecticTransfer.finite_bdd T B).subset fun x hx => ?_
  have h := hB _ hx
  simp only [Prod.norm_def, max_le_iff] at h
  refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => hT ⟨_, hx, rfl⟩ v hv⟩
  · rcases w.isReal_or_isComplex with hw | hw
    · exact (abs_realEmbedding_eq_place ⟨w, hw⟩ x).ge.trans ((norm_le_pi_norm _ (⟨w, hw⟩ : RP K)).trans h.1.1)
    · exact (norm_complexEmbedding_eq_place ⟨w, hw⟩ x).ge.trans ((norm_le_pi_norm _ (⟨w, hw⟩ : CP K)).trans h.1.2)
  · exact (norm_le_pi_norm _ (⟨v, hv⟩ : T)).trans h.2
end AutomorphicRepresentationsGL
