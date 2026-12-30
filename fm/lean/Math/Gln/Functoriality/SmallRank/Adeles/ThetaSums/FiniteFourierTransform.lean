import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise FourierTransform InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
def lv (v : Pl K) : (ι → FiniteAdeles₄ K) →+ (ι → Fv K v) where
  toFun x i := ev v (x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
def pf (Φ : ∀ v : Pl K, (ι → Fv K v) → ℂ) (x : ι → FiniteAdeles₄ K) : ℂ := ∏ᶠ v, Φ v fun i => ev v (x i)
def IsLocalBruhatFamily (Φ : ∀ v : Pl K, (ι → Fv K v) → ℂ) : Prop := (∀ v, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) ∧
  ∀ᶠ v in cofinite, ∀ x, Φ v x = if ‖x‖ ≤ 1 then 1 else 0
theorem isLocalBruhatFamily_of_admissible {n} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (h : AdmΦ Φ) : IsLocalBruhatFamily Φ :=
  ⟨h.1, h.2.mono fun v e x => by rw [e]; rfl⟩
variable (ι) in
def bO (v : Pl K) : AddSubgroup (ι → Fv K v) where
  carrier := {y | ‖y‖ ≤ 1}
  add_mem' {a b} ha hb := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    SymplecticTransfer.norm_add_le_of_le_local ((norm_le_pi_norm a i).trans ha) ((norm_le_pi_norm b i).trans hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha
theorem mem_integralBox_iff {v : Pl K} {y : ι → Fv K v} : y ∈ bO ι v ↔ ∀ i, ‖y i‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one
theorem bO_eq_pi_closedBall (v : Pl K) : (bO ι v : Set (ι → Fv K v)) = univ.pi fun _ => {x : Fv K v | ‖x‖ ≤ 1} := by
  ext y; simp [mem_integralBox_iff]
theorem rd : L1.IsRestrictedProduct (lv (K := K) (ι := ι)) (bO ι) where
  ce v := continuous_pi fun a => (ev_cont v).comp (continuous_apply a)
  Bo v := by rw [bO_eq_pi_closedBall]; exact isOpen_set_pi finite_univ fun _ _ => SymplecticTransfer.isOpen_int v
  Bc v := by rw [bO_eq_pi_closedBall]; exact isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v
  Ao S := by
    have e : {x : ι → FiniteAdeles₄ K | ∀ v ∉ S, lv v x ∈ bO ι v} = ⋂ a, (fun x : ι → FiniteAdeles₄ K => x a) ⁻¹' AfT S := by
      ext x; simp only [mem_iInter, mem_ofPred_eq, mem_preimage, AfT, mem_integralBox_iff]
      exact ⟨fun h a v hv => h v hv a, fun h v hv a => h a v hv⟩
    rw [e]
    exact isOpen_iInter_of_finite fun a => (isOpen_integralOutside₃ S).preimage (continuous_apply a)
  fin x := by
    simp only [mem_integralBox_iff]
    exact eventually_all.2 fun a => ev_int (x a)
  ex S y := by
    refine ⟨fun a => FiniteAdeles₄.mk' (fun v => if h : v ∈ S then y ⟨v, h⟩ a else 0)
      (S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => ?_), fun v => ?_, fun v hv => mem_integralBox_iff.2 fun a => ?_⟩
    · rw [dif_neg (by simpa using hv)]; simp
    · funext a; simp [lv, v.2]
    · simp [lv, hv]
theorem finiteCharacter_eq_prod (T : Finset (Pl K)) : ∀ x ∈ AfT T, finiteAdeleAddChar x = ∏ v ∈ T, psi v (ev v x) := by
  induction T using Finset.induction_on with
  | empty => exact fun x h => finiteAddChar_eq_one_of_integral fun v => h v (by simp)
  | insert v T hv ih =>
    intro x h
    have e : ∀ w, w ≠ v → ev w (x - upd v 0 (ev v x)) = ev w x := fun w hw => by rw [map_sub, ev_update_ne hw]; simp
    rw [Finset.prod_insert hv, ← LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update, ← Finset.prod_congr rfl fun w hw => congrArg (psi w) (e w fun c => hv (c ▸ hw)),
      ← ih _ fun w hw => ?_, ← AddChar.map_add_eq_mul, add_sub_cancel]
    by_cases c : w = v
    · subst c; simp [ev_update_self]
    · rw [e w c]; exact h w (by simp [c, hw])
theorem finiteCharacter_eq_finprod (x : FiniteAdeles₄ K) : (finiteAdeleAddChar x : ℂ) = ∏ᶠ v, (psi v (ev v x) : ℂ) := by
  obtain ⟨T, hT⟩ := exists_mem_integralOutside x
  rw [finiteCharacter_eq_prod T x hT, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun c =>
    hv (by simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ (hT v c)])]
  exact map_prod Circle.coeHom _ _
theorem msf {α : Type} {f : α → ℂ} (h : ∀ᶠ v in cofinite, f v = 1) : (Function.mulSupport f).Finite := h
theorem nm {α : Type} {p : α → Prop} (h : ∀ᶠ v in cofinite, p v) {v} (hv : v ∉ Set.Finite.toFinset h) : p v :=
  not_not.1 fun c => hv ((Set.Finite.mem_toFinset h).2 c)
variable {Φ : ∀ v : Pl K, (ι → Fv K v) → ℂ}
theorem IsLocalBruhatFamily.fin (h : IsLocalBruhatFamily Φ) (x : ι → FiniteAdeles₄ K) : (Function.mulSupport fun v => Φ v fun i => ev v (x i)).Finite :=
  msf ((h.2.and (rd.fin x)).mono fun v e => by rw [e.1]; exact if_pos e.2)
theorem IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ (h : IsLocalBruhatFamily Φ) : FiniteSchwartzBruhat (pf Φ) := by
  let S := Set.Finite.toFinset h.2
  have hS : ∀ v ∉ S, ∀ x, Φ v x = if ‖x‖ ≤ 1 then 1 else 0 := fun v hv => nm h.2 hv
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, ?_⟩
  · let T := S ∪ Set.Finite.toFinset (rd.fin x)
    have k : ∀ y : ι → FiniteAdeles₄ K, (∀ v ∉ T, lv v y ∈ bO ι v) → pf Φ y = ∏ v ∈ T, Φ v (lv v y) := fun y hy =>
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun c => hv (by
        exact (hS v (fun e => c (Finset.mem_union_left _ e)) _).trans (if_pos (hy v c)))
    have hx : ∀ v ∉ T, lv v x ∈ bO ι v := fun v hv => by_contra fun c =>
      hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))
    filter_upwards [(rd.Ao T).mem_nhds hx, (eventually_all_finset T).2 fun v _ =>
      ((h.1 v).1.comp_continuous (rd.ce v)).eventually_eq x] with y h1 h2
    rw [k y h1, k x hx]; exact Finset.prod_congr rfl h2
  · have : ∀ v, ∃ z : Fv K v, ∀ x, Φ v x ≠ 0 → ‖x‖ ≤ ‖z‖ := fun v => by
      obtain ⟨r, hr⟩ := (h.1 v).2.isCompact.isBounded.exists_norm_le
      obtain ⟨z, hz⟩ := NormedField.exists_lt_norm (Fv K v) r
      exact ⟨z, fun x hx => (hr x (subset_tsupport _ hx)).trans hz.le⟩
    choose z hz using this
    obtain ⟨y, hy, -⟩ := rd.ex S fun v (_ : ι) => z v
    obtain ⟨N, N0, hN⟩ := den_cpt (finite_range y).isCompact
    refine .intro (isCompact_hasFiniteAdelicLevel N0) fun x hx => by_contra fun c => hx fun i v => ?_
    have nz : Φ v (lv v x) ≠ 0 := fun e => c (finprod_eq_zero _ v e (h.fin x))
    have n1 : ‖ev v (N : FiniteAdeles₄ K)‖ ≤ 1 := natCast_mem (IntegralFiniteAdeles₃ K) N v
    rw [map_mul, norm_mul]
    by_cases hv : v ∈ S
    · have := hN _ ⟨i, rfl⟩ v
      rw [map_mul, norm_mul, show ev v (y i) = z v from congrFun (hy ⟨v, hv⟩) i] at this
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (lv v x) i).trans (hz v _ nz)) (norm_nonneg _)).trans this
    · rw [hS v hv] at nz
      exact mul_le_one₀ n1 (norm_nonneg _) ((norm_le_pi_norm (lv v x) i).trans (by_contra fun e => nz (if_neg e)))
theorem psi_dot {v : Pl K} {x y : ι → Fv K v} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : psi v (x ⬝ᵥ y) = 1 :=
  LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (norm_mul_le _ _).trans
    (mul_le_one₀ ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) ((norm_le_pi_norm y i).trans hy)))
theorem finite_fourier_eq_finprod_local (h : IsLocalBruhatFamily Φ) (ν : ∀ v : Pl K, Measure (ι → Fv K v)) [∀ v, (ν v).IsAddHaarMeasure]
    (hν : ∀ v, ν v {x | ‖x‖ ≤ 1} = 1) (y : ι → FiniteAdeles₄ K) :
    Ff (pf Φ) y = ∏ᶠ v, ∫ x, Φ v x * psi v (x ⬝ᵥ fun i => ev v (y i)) ∂ν v := by
  rw [← rd.int (μf K ι) (by
      rw [← O_vol (K := K) (ι := ι)]; congr 1; ext x
      simp only [mem_ofPred_eq, mem_integralBox_iff, HasFiniteAdelicLevel, Nat.cast_one, one_mul]; exact forall_comm) ν hν
    (Set.Finite.toFinset (h.2.and (rd.fin y))) (fun v x => Φ v x * psi v (x ⬝ᵥ fun i => ev v (y i)))
    (fun v => (h.1 v).1.continuous.mul (continuous_subtype_val.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp
      (continuous_id.dotProduct continuous_const)))) fun v hv x => ?_]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [finiteCharacter_eq_finprod, pf, ← finprod_mul_distrib (h.fin x) (msf ((ev_int (x ⬝ᵥ y)).mono fun v e => by
      rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ e]; rfl))]
    refine finprod_congr fun v => ?_
    simp only [dotProduct, map_sum, map_mul]; rfl
  · have := nm (h.2.and (rd.fin y)) hv
    rw [this.1]
    split_ifs with a b b
    · rw [psi_dot (y := fun i => ev v (y i)) a this.2]; simp
    · exact (b a).elim
    · exact (a b).elim
    · simp
variable (K) in
def cS (n : ℕ) : ℂ := ∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ n : ℝ) : ℂ)
theorem finite_mulSupport_sdv_pow (n : ℕ) : (Function.mulSupport fun v : Pl K => ((selfDualVolume₂ (psi v) ^ n : ℝ) : ℂ)).Finite :=
  msf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram.mono fun v e => by simp [selfDualVolume_of_unramified e])
theorem cS_ne (n : ℕ) : cS K n ≠ 0 := by
  rw [cS, finprod_eq_prod _ (finite_mulSupport_sdv_pow n)]
  exact Finset.prod_ne_zero_iff.2 fun v _ => LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) n
theorem admΦ_hat {n} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (h : AdmΦ Φ) : AdmΦ fun v => hat (psi v) (Φ v) :=
  ⟨fun v => fourier_mem_schwartzBruhat (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) (h.1 v),
    (h.2.and LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram).mono fun v e => by beta_reduce; rw [e.1, hat_one e.2]⟩
theorem prod_localFourier_eq_finiteAdelicFourierTransform {n} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (h : AdmΦ Φ) (y) :
    pf (fun v => hat (psi v) (Φ v)) y = cS K n * Ff (pf Φ) y := by
  rw [finite_fourier_eq_finprod_local (isLocalBruhatFamily_of_admissible h) (SymplecticTransfer.integralVectorHaar n) (fun v => SymplecticTransfer.vectorVolume_unitBall), cS, ← finprod_mul_distrib (finite_mulSupport_sdv_pow n)]
  · rfl
  · refine Set.Finite.subset (((isLocalBruhatFamily_of_admissible (admΦ_hat h)).fin y).union (finite_mulSupport_sdv_pow n)) fun v hv => by_contra fun c => hv ?_
    simp only [mem_union, Function.mem_mulSupport, not_or, not_not] at c
    have := c.1
    rwa [hat, c.2, one_mul] at this
end RankinSelbergTheory.D
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise FourierTransform InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem oneF : FiniteSchwartzBruhat (fun y : ι → FiniteAdeles₄ K => if HasFiniteAdelicLevel 1 y then (1 : ℂ) else 0) := by
  have o : IsClopen {y : ι → FiniteAdeles₄ K | HasFiniteAdelicLevel 1 y} := ⟨(isCompact_hasFiniteAdelicLevel one_pos).isClosed, by
    simp only [HasFiniteAdelicLevel, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_integralFiniteAdeles₄.preimage (by fun_prop)⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro (isCompact_hasFiniteAdelicLevel one_pos) fun y hy => if_neg hy⟩
  by_cases c : HasFiniteAdelicLevel 1 y
  · filter_upwards [o.isOpen.mem_nhds c] with z hz; rw [if_pos hz, if_pos c]
  · filter_upwards [o.compl.isOpen.mem_nhds c] with z hz; rw [if_neg (show ¬HasFiniteAdelicLevel 1 z from hz), if_neg c]
variable (K ι) in
theorem inv_ex : ∃ κ : ℂ, κ ≠ 0 ∧ (∀ (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) x, κ * ArchimedeanFourierTransform₂ (ArchimedeanFourierTransform₂ a) x = a (-x)) ∧
    ∀ b : (ι → FiniteAdeles₄ K) → ℂ, FiniteSchwartzBruhat b → ∀ y, Ff (Ff b) y = κ * b (-y) := by
  have k : ∀ (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) b, FiniteSchwartzBruhat b → ∀ x y, ArchimedeanFourierTransform₂ (ArchimedeanFourierTransform₂ a) x * Ff (Ff b) y = a (-x) * b (-y) := fun a b hb x y => by
    have := congrFun (sb_of_schwartzBruhat_tensor a hb).inv fun i => (x i, y i)
    rwa [fourier_pure_tensor, fourier_pure_tensor] at this
  have k1 := fun a x => k a _ oneF x 0
  simp only [neg_zero, show HasFiniteAdelicLevel 1 (0 : ι → FiniteAdeles₄ K) from fun i => by simp [zero_mem], if_true, mul_one] at k1
  obtain ⟨f, -, f1, f2, -, f3⟩ := exists_contDiff_tsupport_subset (n := ⊤) (univ_mem (f := 𝓝 (0 : ArchimedeanRowVector K ι)))
  let a : SchwartzMap (ArchimedeanRowVector K ι) ℂ := (f1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp f2)
  have a0 : a (-0) = 1 := by rw [neg_zero]; exact (congrArg Complex.ofReal f3).trans Complex.ofReal_one
  have h := k1 a 0
  refine ⟨_, right_ne_zero_of_mul (h.trans_ne (a0.trans_ne one_ne_zero)), fun a x => (mul_comm _ _).trans (k1 a x), fun b hb y => ?_⟩
  have := k a b hb 0 y
  rw [a0] at h this
  linear_combination (Ff (Ff fun y : ι → FiniteAdeles₄ K => if HasFiniteAdelicLevel 1 y then (1 : ℂ) else 0) 0) * this - Ff (Ff b) y * h
theorem exists_continuous_rightInverse_FI : ∃ T : SchwartzMap (ArchimedeanRowVector K ι) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K ι) ℂ, ∀ a, ArchimedeanFourierTransform₂ (T a) = a := by
  obtain ⟨κ, -, h, -⟩ := inv_ex K ι
  refine ⟨FIs ∘L (κ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (.neg ℝ)), fun a => funext fun x => ?_⟩
  have := h (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (.neg ℝ) a) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul, ← coe_schwartzFourierTransform₂, map_smul]
  rw [← coe_schwartzFourierTransform₂, ← coe_schwartzFourierTransform₂] at this
  exact this.trans (by simp)
end RankinSelbergTheory.D
end
end
