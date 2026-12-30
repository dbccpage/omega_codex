import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.CharacterIsolation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

def Lam (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Ψ : V2 L → ℂ) : ℂ :=
  ∑' a : Lˣ, VoronoiWhittakerFunction C m Ψ (principalIdele₂ L a) - ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Ψ) (principalIdele₂ L a)
theorem d0_iff (C : UnitaryIdeleCharacterPair L) (Ψ : V2 L → ℂ) : D0 C Ψ ↔ ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure → Lam C m Ψ = 0 := by
  simp only [D0, Lam, sub_eq_zero]
def tT (t : IdeleGroup₃ L) (Ψ : V2 L → ℂ) : V2 L → ℂ := tr1 t (tr2 t⁻¹ Ψ)
def mu (C : UnitaryIdeleCharacterPair L) (t : IdeleGroup₃ L) : ℂ := (C.χ₁ t / C.χ₂ t : ℂ)
theorem chi_ne (χ : IdeleGroup₃ L →* ℂˣ) (t) : (χ t : ℂ) ≠ 0 := (χ t).ne_zero
theorem mu_ne (C : UnitaryIdeleCharacterPair L) (t : IdeleGroup₃ L) : mu C t ≠ 0 := div_ne_zero (chi_ne _ _) (chi_ne _ _)
theorem mu_mul (C : UnitaryIdeleCharacterPair L) (a b : IdeleGroup₃ L) : mu C (a * b) = mu C a * mu C b := by
  simp only [mu, map_mul, Units.val_mul]
  field_simp [chi_ne]
theorem wf_T (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (t x : IdeleGroup₃ L) (Ψ : V2 L → ℂ) :
    VoronoiWhittakerFunction C m (tT t Ψ) x = (mu C t)⁻¹ * VoronoiWhittakerFunction C m Ψ x := by
  simp only [VoronoiWhittakerFunction]
  have e : ∫ s, tT t Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] * (C.χ₁ s / C.χ₂ s : ℂ) ∂m =
      (mu C t)⁻¹ * ∫ s, Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] * (C.χ₁ s / C.χ₂ s : ℂ) ∂m := by
    rw [← integral_mul_right_eq_self (fun s => Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] * (C.χ₁ s / C.χ₂ s : ℂ)) t, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have a1 : tT t Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] = Ψ ![ideleToAdele (x * (s * t)), ideleToAdele (s * t)⁻¹] := by
      simp only [tT, tr1, tr2, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_mul, mul_assoc, _root_.mul_inv_rev, mul_comm t⁻¹ s⁻¹]
    have a2 : (C.χ₁ (s * t) / C.χ₂ (s * t) : ℂ) = mu C s * mu C t := mu_mul C s t
    beta_reduce
    rw [a1, a2, show (C.χ₁ s / C.χ₂ s : ℂ) = mu C s from rfl]
    have := mu_ne C t
    field_simp
  rw [e]; ring
theorem tr2_tr1 (a b : IdeleGroup₃ L) (F : V2 L → ℂ) : tr2 a (tr1 b F) = tr1 b (tr2 a F) := funext fun p => by
  simp [tr1, tr2]
theorem tr2_smul (a : IdeleGroup₃ L) (c : ℂ) (F : V2 L → ℂ) : tr2 a (c • F) = c • tr2 a F := rfl
theorem sw_tT_comm (t : IdeleGroup₃ L) (Ψ : V2 L → ℂ) : swappedFourierTransform (tT t Ψ) = tT t (swappedFourierTransform Ψ) := by
  have ht : abI t ≠ 0 := (ideleNorm_pos₂ t).ne'
  simp only [tT]
  rw [sw_tr1_eq_smul_tr2, sw_tr2_eq_smul_tr1, tr2_smul, tr2_tr1, inv_inv, ideleNorm_inv, smul_smul]
  have hc : (abI t : ℂ) ≠ 0 := by exact_mod_cast ht
  have : ((abI t : ℂ))⁻¹ * (((abI t)⁻¹ : ℝ) : ℂ)⁻¹ = 1 := by
    push_cast; field_simp
  rw [this, one_smul]
theorem lam_T (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (t : IdeleGroup₃ L) (Ψ : V2 L → ℂ) :
    Lam C m (tT t Ψ) = (mu C t)⁻¹ * Lam C m Ψ := by
  simp only [Lam, sw_tT_comm, wf_T, tsum_mul_left, mul_sub]
theorem wf_tr1 (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (r x : IdeleGroup₃ L) (hr : abI r = 1) (Ψ : V2 L → ℂ) :
    VoronoiWhittakerFunction C m (tr1 r Ψ) x = (C.χ₁ r : ℂ)⁻¹ * VoronoiWhittakerFunction C m Ψ (x * r) := by
  simp only [VoronoiWhittakerFunction, ideleNorm_mul₃, hr, mul_one]
  have e : ∀ s, tr1 r Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] = Ψ ![ideleToAdele (x * r * s), ideleToAdele s⁻¹] := fun s => by
    simp only [tr1, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_mul]
    rw [show x * s * r = x * r * s by ac_rfl]
  have ei : ∫ s, tr1 r Ψ ![ideleToAdele (x * s), ideleToAdele s⁻¹] * (C.χ₁ s / C.χ₂ s : ℂ) ∂m =
      ∫ s, Ψ ![ideleToAdele (x * r * s), ideleToAdele s⁻¹] * (C.χ₁ s / C.χ₂ s : ℂ) ∂m :=
    integral_congr_ae (.of_forall fun s => by simp only [e])
  rw [ei, map_mul C.χ₁ x r, Units.val_mul]
  have := chi_ne C.χ₁ r
  field_simp
theorem lam_rat (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (a : Lˣ) (Ψ : V2 L → ℂ) :
    Lam C m (tr1 (principalIdele₂ L a) Ψ) = (C.χ₁ (principalIdele₂ L a) : ℂ)⁻¹ * Lam C m Ψ := by
  set r := principalIdele₂ L a with hr
  have h1 : abI r = 1 := ideleNorm_principal_eq_one a
  have h1' : abI r⁻¹ = 1 := by rw [ideleNorm_inv, h1, inv_one]
  have sh : ∀ F : IdeleGroup₃ L → ℂ, ∑' b : Lˣ, F (principalIdele₂ L b * r) = ∑' b : Lˣ, F (principalIdele₂ L b) := fun F => by
    simpa [hr, map_mul] using (Equiv.mulRight a).tsum_eq (fun b : Lˣ => F (principalIdele₂ L b))
  have sh' : ∀ F : IdeleGroup₃ L → ℂ, ∑' b : Lˣ, F (principalIdele₂ L b * r⁻¹) = ∑' b : Lˣ, F (principalIdele₂ L b) := fun F => by
    simpa [hr, map_mul, map_inv] using (Equiv.mulRight a⁻¹).tsum_eq (fun b : Lˣ => F (principalIdele₂ L b))
  have e1 : swappedFourierTransform (tr1 r Ψ) = tr1 r⁻¹ (tT r (swappedFourierTransform Ψ)) := by
    rw [sw_tr1_eq_smul_tr2, h1]
    funext p
    have v : ideleToAdele r⁻¹ * ideleToAdele r = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp [tT, tr1, tr2, mul_assoc, v]
  have e2 : ∀ x, VoronoiWhittakerFunction C m (tr1 r⁻¹ (tT r (swappedFourierTransform Ψ))) x = (C.χ₁ r⁻¹ : ℂ)⁻¹ * ((mu C r)⁻¹ * VoronoiWhittakerFunction C m (swappedFourierTransform Ψ) (x * r⁻¹)) := fun x => by
    rw [wf_tr1 C m _ _ h1', wf_T]
  have c : (C.χ₁ r : ℂ) * C.χ₂ r = 1 := by
    have := C.rat a
    rw [← Units.val_mul, this, Units.val_one]
  simp only [Lam, e1, e2, wf_tr1 C m r _ h1, tsum_mul_left]
  rw [sh (VoronoiWhittakerFunction C m Ψ), sh' (VoronoiWhittakerFunction C m (swappedFourierTransform Ψ)), mul_sub]
  congr 1
  have e3 : (C.χ₁ r⁻¹ : ℂ)⁻¹ = C.χ₁ r := by simp
  rw [e3, mu, ← mul_assoc]
  congr 1
  have a1 := chi_ne C.χ₁ r
  have a2 := chi_ne C.χ₂ r
  field_simp
  linear_combination c
theorem lam_smul (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (c : ℂ) (Ψ : V2 L → ℂ) : Lam C m (c • Ψ) = c * Lam C m Ψ := by
  have w : ∀ (F : V2 L → ℂ) x, VoronoiWhittakerFunction C m (c • F) x = c * VoronoiWhittakerFunction C m F x := fun F x => by
    simp only [VoronoiWhittakerFunction, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]; ring
  simp only [Lam, swapFourier_smul, w, tsum_mul_left, mul_sub]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

theorem mu_cont (C : UnitaryIdeleCharacterPair L) : Continuous fun t : IdeleGroup₃ L => (C.χ₁ t / C.χ₂ t : ℂ) :=
  (Units.continuous_val.comp C.c₁).div (Units.continuous_val.comp C.c₂) fun t => chi_ne _ _
theorem mu_norm (C : UnitaryIdeleCharacterPair L) (t : IdeleGroup₃ L) : ‖(C.χ₁ t / C.χ₂ t : ℂ)‖ = 1 := by
  rw [norm_div, C.u₁, C.u₂, div_one]
theorem integrable_and_summable_voronoiWhittakerFunction (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {Φ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) :
    (∀ a, Integrable (fun t => Φ ![ideleToAdele (a * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ)) m) ∧
      Summable fun a : Lˣ => VoronoiWhittakerFunction C m Φ (principalIdele₂ L a) := by
  obtain ⟨cont, N, hN, hB⟩ := (schwartzTwoVariableClosure_holds L Φ h).2.2.1.1
  obtain ⟨k, c, hk⟩ := ws L C m N inferInstance hN 2 one_lt_two
  obtain ⟨A, hA⟩ := hB k
  obtain ⟨i1, s1, -, -, -⟩ := hk Φ A cont hA
  refine ⟨fun a => ?_, Summable.of_norm (by simpa using s1 1)⟩
  refine (i1 a).norm.mono' ((i1 a).1.mul (mu_cont C).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul, mu_norm, mul_one]
theorem swapFourier_add {Φ Ψ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Ψ) : swappedFourierTransform (Φ + Ψ) = swappedFourierTransform Φ + swappedFourierTransform Ψ := funext fun p => by
  rw [Pi.add_apply, swapFourier_apply, swapFourier_apply, swapFourier_apply, RankinSelbergTheory.adelicFourierTransform_add (schwartzTwoVariableClosure_holds L Φ h).2.2.1.1.int (schwartzTwoVariableClosure_holds L Ψ h').2.2.1.1.int]
  rfl
theorem wf_add (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {Φ Ψ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Ψ) (x : IdeleGroup₃ L) :
    VoronoiWhittakerFunction C m (Φ + Ψ) x = VoronoiWhittakerFunction C m Φ x + VoronoiWhittakerFunction C m Ψ x := by
  simp only [VoronoiWhittakerFunction, Pi.add_apply, add_mul]
  rw [integral_add ((integrable_and_summable_voronoiWhittakerFunction ws C m h).1 x) ((integrable_and_summable_voronoiWhittakerFunction ws C m h').1 x)]
  ring
theorem lam_add (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {Φ Ψ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Ψ) :
    Lam C m (Φ + Ψ) = Lam C m Φ + Lam C m Ψ := by
  have s := (schwartzTwoVariableClosure_holds L Φ h).1
  have s' := (schwartzTwoVariableClosure_holds L Ψ h').1
  simp only [Lam, swapFourier_add h h', wf_add ws C m h h', wf_add ws C m s s']
  rw [((integrable_and_summable_voronoiWhittakerFunction ws C m h).2).tsum_add ((integrable_and_summable_voronoiWhittakerFunction ws C m h').2), ((integrable_and_summable_voronoiWhittakerFunction ws C m s).2).tsum_add ((integrable_and_summable_voronoiWhittakerFunction ws C m s').2)]
  ring
theorem isAdelicSchwartzBruhat_smul (c : ℂ) {Φ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) : IsAdelicSchwartzBruhat (c • Φ) :=
  (Sch.fs h) (fun Φ => IsAdelicSchwartzBruhat (c • Φ)) (by simpa using isAdelicSchwartzBruhat_zero) fun a b Ψ hb ih => by
    have e : c • (pureTensor₃ a b + Ψ) = pureTensor₃ ((c • a : SchwartzMap _ ℂ)) b + c • Ψ := funext fun x => by
      simp [pureTensor₃, mul_add, mul_assoc]
    rw [e]
    exact isAdelicSchwartzBruhat_add (isAdelicSchwartzBruhat_tensor₂ _ hb) ih
theorem schwartz_locallyConstant_mul {B : (Fin 2 → FiniteAdeles₄ L) → ℂ} (hB : IsLocallyConstant B) {Φ : V2 L → ℂ} (h : IsAdelicSchwartzBruhat Φ) :
    IsAdelicSchwartzBruhat (fun p => B (fin p) * Φ p) :=
  (Sch.fs h) (fun Φ => IsAdelicSchwartzBruhat (fun p => B (fin p) * Φ p)) (by
      have : (fun p : V2 L => B (fin p) * (0 : V2 L → ℂ) p) = 0 := funext fun p => by simp
      rw [this]; exact isAdelicSchwartzBruhat_zero) fun a b Ψ hb ih => by
    have e : (fun p => B (fin p) * (pureTensor₃ a b + Ψ) p) = pureTensor₃ a (B * b) + fun p => B (fin p) * Ψ p := funext fun x => by
      simp only [pureTensor₃, Pi.add_apply, Pi.mul_apply]; ring
    rw [e]
    exact isAdelicSchwartzBruhat_add (isAdelicSchwartzBruhat_tensor₂ _ ⟨hB.mul hb.1, hb.2.mul_left⟩) ih
theorem lam_sum (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → V2 L → ℂ)
    (h : ∀ i ∈ s, IsAdelicSchwartzBruhat (F i)) : IsAdelicSchwartzBruhat (∑ i ∈ s, c i • F i) ∧ Lam C m (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i * Lam C m (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using isAdelicSchwartzBruhat_zero, ?_⟩
    simp [Lam, VoronoiWhittakerFunction, swappedFourierTransform, integral_zero]
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := isAdelicSchwartzBruhat_smul (c a) (h a (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨isAdelicSchwartzBruhat_add ha' i1, by rw [lam_add ws C m ha' i1, lam_smul, i2]⟩
def cuH (w : Pl L) : IdeleGroup₃ L →* (Fv L w)ˣ := (Units.map (ev w).toMonoidHom).comp (MonoidHom.snd _ _)
theorem ideleComponentHom_apply (w : Pl L) (x : IdeleGroup₃ L) : cuH w x = cu w x := rfl
theorem val_ideleComponent (w : Pl L) (x : IdeleGroup₃ L) : (cu w x).val = ev w x.2.val := rfl
theorem ideleComponent_localInclusion_self (w : Pl L) (x : (Fv L w)ˣ) : cu w (localIdeleEmbedding₂ w x) = x := Units.ext (by simp [val_ideleComponent, localIdeleEmbedding₂, ev_update_self])
theorem ideleComponent_localInclusion_of_ne {w v : Pl L} (h : w ≠ v) (x : (Fv L v)ˣ) : cu w (localIdeleEmbedding₂ v x) = 1 := Units.ext (by simp [val_ideleComponent, localIdeleEmbedding₂, ev_update_ne h])
theorem idele_ext_of_components {a b : IdeleGroup₃ L} (h1 : a.1 = b.1) (h2 : ∀ w, cu w a = cu w b) : a = b := by
  refine Prod.ext h1 (Units.ext ?_)
  refine DFunLike.ext _ _ fun w => ?_
  exact congrArg Units.val (h2 w)
def iS (S : Finset (Pl L)) (x : ∀ w : S, (Fv L w.1)ˣ) : IdeleGroup₃ L := ∏ w : S, localIdeleEmbedding₂ w.1 (x w)
theorem iS_fst (S : Finset (Pl L)) (x) : (iS S x).1 = 1 := by
  have : (iS S x).1 = ∏ w : S, (localIdeleEmbedding₂ w.1 (x w)).1 := by simp only [iS, Prod.fst_prod]
  rw [this]; exact Finset.prod_eq_one fun _ _ => rfl
theorem cu_iS_of_mem (S : Finset (Pl L)) (x) (w : S) : cu w.1 (iS S x) = x w := by
  rw [← ideleComponentHom_apply, iS, map_prod, Finset.prod_eq_single w]
  · exact ideleComponent_localInclusion_self _ _
  · intro b _ hb
    exact ideleComponent_localInclusion_of_ne (fun e => hb (Subtype.ext e.symm)) _
  · simp
theorem cu_iS_of_not_mem (S : Finset (Pl L)) (x) {w : Pl L} (h : w ∉ S) : cu w (iS S x) = 1 := by
  rw [← ideleComponentHom_apply, iS, map_prod]
  exact Finset.prod_eq_one fun b _ => ideleComponent_localInclusion_of_ne (fun e => h (by rw [e]; exact b.2)) _
theorem iS_mem (S : Finset (Pl L)) (x) : iS S x ∈ IdelesSupportedAt S :=
  ⟨iS_fst S x, fun w hw => by rw [← val_ideleComponent, cu_iS_of_not_mem S x hw, Units.val_one]⟩
theorem iS_mul (S : Finset (Pl L)) (x y) : iS S (x * y) = iS S x * iS S y := by
  simp only [iS, Pi.mul_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => localIdeleInclusion_mul _ _ _
theorem ofComponents_ideleComponent_eq {S : Finset (Pl L)} {a : IdeleGroup₃ L} (h : a ∈ IdelesSupportedAt S) : iS S (fun w => cu w.1 a) = a := by
  refine idele_ext_of_components (by rw [iS_fst]; exact h.1.symm) fun w => ?_
  by_cases hw : w ∈ S
  · exact cu_iS_of_mem S _ ⟨w, hw⟩
  · rw [cu_iS_of_not_mem S _ hw]; exact Units.ext (h.2 w hw).symm
theorem cv_vec_pair (w : Pl L) (x y : AdeleRingProduct L) (i : Fin 2) : cv w (![x, y] : V2 L) i = ![ev w x.2, ev w y.2] i := by
  fin_cases i <;> rfl
theorem vI_snd_eq_val (a : IdeleGroup₃ L) : (ideleToAdele a).2 = a.2.val := rfl
theorem vI_fst_eq_one {a : IdeleGroup₃ L} (h : a.1 = 1) : (ideleToAdele a).1 = 1 := by
  have : (ideleToAdele a).1 = (ideleToAdele (1 : IdeleGroup₃ L)).1 := by
    show ((fun w => ((a.1.1 w : ℝˣ) : ℝ)), fun w => ((a.1.2 w : ℂˣ) : ℂ)) = _
    rw [h]; rfl
  rw [this, map_one]; rfl
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

abbrev LocalPairsAtPlaces (S : Finset (Pl L)) := ∀ w : S, Fin 2 → Fv L w.1
abbrev PS (S : Finset (Pl L)) := ∀ w : S, (Fv L w.1)ˣ
def cS (S : Finset (Pl L)) (p : V2 L) : LocalPairsAtPlaces S := fun w => cv w.1 p
def ac {S : Finset (Pl L)} (u u' : PS S) (z : LocalPairsAtPlaces S) : LocalPairsAtPlaces S := fun w => ![z w 0 * (u w).val, z w 1 * (u' w).val]
def sc (a b : IdeleGroup₃ L) (p : V2 L) : V2 L := ![p 0 * ideleToAdele a, p 1 * ideleToAdele b]
theorem sc0 (a b : IdeleGroup₃ L) (p : V2 L) : sc a b p 0 = p 0 * ideleToAdele a := rfl
theorem sc1 (a b : IdeleGroup₃ L) (p : V2 L) : sc a b p 1 = p 1 * ideleToAdele b := rfl
theorem tr1_sc (t : IdeleGroup₃ L) (F : V2 L → ℂ) (p : V2 L) : tr1 t F p = F (sc t 1 p) := by
  simp [tr1, sc]
theorem tr2_sc (t : IdeleGroup₃ L) (F : V2 L → ℂ) (p : V2 L) : tr2 t F p = F (sc 1 t p) := by
  simp [tr2, sc]
theorem sc_sc (a b a' b' : IdeleGroup₃ L) (p : V2 L) : sc a b (sc a' b' p) = sc (a' * a) (b' * b) p := by
  simp [sc, mul_assoc]
theorem sc_one (p : V2 L) : sc 1 1 p = p := by
  funext i; fin_cases i <;> simp [sc]
theorem cv_sc_apply_zero (w : Pl L) (a b : IdeleGroup₃ L) (p : V2 L) : cv w (sc a b p) 0 = cv w p 0 * (cu w a).val := by
  show ev w ((p 0).2 * a.2.val) = _
  rw [map_mul]; rfl
theorem cv_sc_apply_one (w : Pl L) (a b : IdeleGroup₃ L) (p : V2 L) : cv w (sc a b p) 1 = cv w p 1 * (cu w b).val := by
  show ev w ((p 1).2 * b.2.val) = _
  rw [map_mul]; rfl
theorem cS_sc (S : Finset (Pl L)) (a b : IdeleGroup₃ L) (p : V2 L) :
    cS S (sc a b p) = ac (fun w => cu w.1 a) (fun w => cu w.1 b) (cS S p) := by
  funext w i
  fin_cases i
  · exact cv_sc_apply_zero _ _ _ _
  · exact cv_sc_apply_one _ _ _ _
theorem ac_one {S : Finset (Pl L)} (z : LocalPairsAtPlaces S) : ac 1 1 z = z := by
  funext w i; fin_cases i <;> simp [ac]
theorem ac_ac {S : Finset (Pl L)} (u u' v v' : PS S) (z : LocalPairsAtPlaces S) : ac u u' (ac v v' z) = ac (v * u) (v' * u') z := by
  funext w i; fin_cases i <;> simp [ac, mul_assoc]
theorem ac_cont {S : Finset (Pl L)} : Continuous fun q : (PS S × PS S) × LocalPairsAtPlaces S => ac q.1.1 q.1.2 q.2 := by
  refine continuous_pi fun w => continuous_pi fun i => ?_
  have hv : Continuous (Units.val : (Fv L w.1)ˣ → Fv L w.1) := Units.continuous_val
  have a : ∀ i : Fin 2, Continuous fun q : (PS S × PS S) × LocalPairsAtPlaces S => q.2 w i := fun i =>
    (continuous_apply i).comp ((continuous_apply w).comp continuous_snd)
  have b1 : Continuous fun q : (PS S × PS S) × LocalPairsAtPlaces S => q.1.1 w := (continuous_apply w).comp (continuous_fst.comp continuous_fst)
  have b2 : Continuous fun q : (PS S × PS S) × LocalPairsAtPlaces S => q.1.2 w := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
  fin_cases i
  · exact (a 0).mul (hv.comp b1)
  · exact (a 1).mul (hv.comp b2)
theorem inv_nhds {G X : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace X] (a : G → X → X)
    (ha : Continuous fun q : G × X => a q.1 q.2) (h1 : ∀ x, a 1 x = x) (hi : ∀ u x, a u⁻¹ (a u x) = x) {g : X → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ x, g (a u x) = g x := by
  have K : IsCompact (tsupport g) := hg.2
  have op : IsOpen {q : G × X | g (a q.1 q.2) = g q.2} := by
    have f1 : IsLocallyConstant fun q : G × X => g (a q.1 q.2) := hg.1.comp_continuous ha
    have f2 : IsLocallyConstant fun q : G × X => g q.2 := hg.1.comp_continuous continuous_snd
    have := (f1.sub f2).isOpen_fiber 0
    convert this using 1
    ext q
    simp [sub_eq_zero]
  obtain ⟨U, V, hU, hV, h1U, hKV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : G))) K op (by
    rintro ⟨u, x⟩ ⟨hu, -⟩
    have : u = 1 := hu
    subst this
    simp [h1])
  have hU1 : (1 : G) ∈ U := h1U rfl
  have hn : ∀ᶠ u in 𝓝 (1 : G), u ∈ U ∧ u⁻¹ ∈ U :=
    Filter.Eventually.and (hU.mem_nhds hU1) ((continuous_inv.tendsto' 1 1 inv_one).eventually (hU.mem_nhds hU1))
  filter_upwards [hn] with u hu x
  by_cases hx : x ∈ tsupport g
  · exact hUV (mk_mem_prod hu.1 (hKV hx))
  · have g0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [g0]
    by_contra hne
    have hk : a u x ∈ tsupport g := subset_tsupport _ hne
    have := hUV (mk_mem_prod hu.2 (hKV hk))
    simp only [mem_setOf_eq, hi] at this
    exact hne (this.symm.trans g0)
theorem nhds_eps {S : Finset (Pl L)} {E : Set (PS S)} (h : E ∈ 𝓝 (1 : PS S)) :
    ∃ ε > 0, ∀ u : PS S, (∀ w, ‖(u w).val - 1‖ < ε) → u ∈ E := by
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, t, ht, hsub⟩ := h
  have this : ∀ w : S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : (Fv L w.1)ˣ, ‖x.val - 1‖ < ε → x ∈ t w := fun w => by
    have h1 := ht w
    rw [Units.isEmbedding_val₀.nhds_eq_comap] at h1
    obtain ⟨B, hB, hs⟩ := h1
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hB
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x hx
    exact hs (hb (by simpa [dist_eq_norm] using hx.trans_le hε.2))
  obtain ⟨ε, hε, hp⟩ := ((eventually_all.2 this).and self_mem_nhdsWithin).exists
  exact ⟨ε, hp, fun u hu => hsub fun w _ => hε w _ (hu w)⟩
theorem inv_g {S : Finset (Pl L)} {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : ∃ ε > 0, ∀ u u' : PS S, (∀ w, ‖(u w).val - 1‖ < ε) →
    (∀ w, ‖(u' w).val - 1‖ < ε) → ∀ z, g (ac u u' z) = g z := by
  have h := inv_nhds (G := PS S × PS S) (fun q z => ac q.1 q.2 z) ac_cont (fun z => ac_one z)
    (fun q z => by
      rw [ac_ac]
      have e1 : q.1 * (q⁻¹).1 = 1 := mul_inv_cancel _
      have e2 : q.2 * (q⁻¹).2 = 1 := mul_inv_cancel _
      rw [e1, e2, ac_one]) hg
  rw [Filter.Eventually, Prod.one_eq_mk, nhds_prod_eq, Filter.mem_prod_iff] at h
  obtain ⟨U, hU, V, hV, hs⟩ := h
  obtain ⟨ε, e0, he⟩ := nhds_eps hU
  obtain ⟨ε', e0', he'⟩ := nhds_eps hV
  exact ⟨min ε ε', lt_min e0 e0', fun u u' h1 h2 z =>
    hs (mk_mem_prod (he u fun w => (h1 w).trans_le (min_le_left _ _)) (he' u' fun w => (h2 w).trans_le (min_le_right _ _))) z⟩
theorem bdd_g {S : Finset (Pl L)} {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : ∃ R : ℝ, ∀ z, g z ≠ 0 → ∀ w, ‖z w‖ ≤ R := by
  have K : IsCompact (tsupport g) := hg.2
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 K.isBounded
  exact ⟨R, fun z hz w => (norm_le_pi_norm z w).trans (hR z (subset_tsupport _ hz))⟩
theorem val_cu_ratI (w : Pl L) (a : Lˣ) : (cu w (principalIdele₂ L a)).val = ev w (algebraMap L (FiniteAdeles₄ L) a.val) := rfl
theorem wa (S : Finset (Pl L)) (t : IdeleGroup₃ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Lˣ, ∀ w : S, ‖(cu w.1 (t * (principalIdele₂ L a)⁻¹)).val - 1‖ < ε := by
  set δ := min (ε / 2) (1 / 2) with hδ
  have d0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hy : ∀ w : Pl L, ev w t.2.val ≠ 0 := fun w => (cu w t).ne_zero
  have hO : IsOpen (⋂ w ∈ S, {x : FiniteAdeles₄ L | ‖ev w x - ev w t.2.val‖ < δ * ‖ev w t.2.val‖}) :=
    isOpen_biInter_finset fun w _ => isOpen_lt (((ev_cont w).sub continuous_const).norm) continuous_const
  obtain ⟨a0, ha0⟩ := strongApproximation_finiteAdeles.exists_mem_open hO ⟨t.2.val, mem_iInter₂.2 fun w _ => by
    simp only [mem_setOf_eq, sub_self, norm_zero]
    exact mul_pos d0 (norm_pos_iff.2 (hy w))⟩
  have hmem : ∀ w ∈ S, ‖ev w (algebraMap L (FiniteAdeles₄ L) a0) - ev w t.2.val‖ < δ * ‖ev w t.2.val‖ := fun w hw => mem_iInter₂.1 ha0 w hw
  by_cases h0 : a0 = 0
  · refine ⟨1, fun w => ?_⟩
    have := hmem w.1 w.2
    rw [h0, map_zero, map_zero, zero_sub, norm_neg] at this
    have d1 : δ ≤ 1 / 2 := min_le_right _ _
    have := norm_pos_iff.2 (hy w.1)
    nlinarith
  · refine ⟨Units.mk0 a0 h0, fun w => ?_⟩
    have hm := hmem w.1 w.2
    set y := ev w.1 t.2.val with hyd
    set b := ev w.1 (algebraMap L (FiniteAdeles₄ L) a0) with hb
    have e : (cu w.1 (t * (principalIdele₂ L (Units.mk0 a0 h0))⁻¹)).val = y * b⁻¹ := by
      rw [← ideleComponentHom_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, ideleComponentHom_apply, ideleComponentHom_apply, val_cu_ratI]
      rfl
    have yp : 0 < ‖y‖ := norm_pos_iff.2 (hy w.1)
    have d1 : δ ≤ 1 / 2 := min_le_right _ _
    have d2 : δ ≤ ε / 2 := min_le_left _ _
    have tri : ‖y‖ ≤ ‖b‖ + ‖b - y‖ := by
      have := norm_sub_le b (b - y)
      simpa using this
    have bp : ‖y‖ / 2 ≤ ‖b‖ := by nlinarith
    have b0 : 0 < ‖b‖ := by linarith
    have bn : b ≠ 0 := norm_pos_iff.1 b0
    rw [e, show y * b⁻¹ - 1 = (y - b) / b by field_simp, norm_div, div_lt_iff₀ b0, norm_sub_rev]
    nlinarith
theorem isAdelicSchwartzBruhat_testFunction_mul {S : Finset (Pl L)} {Φ₀ Ψ : V2 L → ℂ} (h : IsPairTestFunctionAtPlaces S Φ₀) (hΨ : IsAdelicSchwartzBruhat Ψ) : IsAdelicSchwartzBruhat (Φ₀ * Ψ) := by
  obtain ⟨g, hg, e⟩ := h
  have hc : Continuous fun y : Fin 2 → FiniteAdeles₄ L => (fun (w : S) (i : Fin 2) => ev w.1 (y i) : LocalPairsAtPlaces S) :=
    continuous_pi fun w => continuous_pi fun i => (ev_cont w.1).comp (continuous_apply i)
  have := schwartz_locallyConstant_mul (hg.1.comp_continuous hc) hΨ
  convert this using 1
  funext p
  simp only [Pi.mul_apply, Function.comp, e]
  rfl
theorem away_sc {S : Finset (Pl L)} {Φ : V2 L → ℂ} (hΦ : Away S Φ) {a b : IdeleGroup₃ L} (ha : a ∈ IdelesSupportedAt S) (hb : b ∈ IdelesSupportedAt S) (p : V2 L) :
    Φ (sc a b p) = Φ p := by
  refine hΦ.1 _ _ (funext fun i => ?_) fun v hv => funext fun i => ?_
  · fin_cases i
    · show (p 0 * ideleToAdele a).1 = (p 0).1
      rw [Prod.fst_mul, vI_fst_eq_one ha.1, mul_one]
    · show (p 1 * ideleToAdele b).1 = (p 1).1
      rw [Prod.fst_mul, vI_fst_eq_one hb.1, mul_one]
  · fin_cases i
    · show cv v (sc a b p) 0 = cv v p 0
      rw [cv_sc_apply_zero, val_ideleComponent, ha.2 v hv, mul_one]
    · show cv v (sc a b p) 1 = cv v p 1
      rw [cv_sc_apply_one, val_ideleComponent, hb.2 v hv, mul_one]
theorem isAdelicSchwartzBruhat_mul_of_away {S : Finset (Pl L)} {Φ₀ Φ : V2 L → ℂ} (hL : IsPairTestFunctionAtPlaces S Φ₀) (hΦ : Away S Φ) : IsAdelicSchwartzBruhat (Φ₀ * Φ) := by
  obtain ⟨g, hg, e⟩ := id hL
  obtain ⟨R, hR⟩ := bdd_g hg
  have hN : ∀ w : S, ∃ N : ℕ, ‖(SymplecticTransfer.unif w.1).val‖ ^ N * max R 1 ≤ 1 := fun w => by
    have h1 : ‖(SymplecticTransfer.unif w.1).val‖ < 1 := by
      rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ _)
    have hp : 0 < max R 1 := lt_max_of_lt_right one_pos
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hp) h1
    exact ⟨N, by rw [← le_div_iff₀ hp |>.symm.symm] <;> simpa using (hN.le.trans (by simp))⟩
  choose N hN using hN
  set t := iS S (fun w => SymplecticTransfer.unif w.1 ^ N w) with ht
  have tm : t ∈ IdelesSupportedAt S := iS_mem _ _
  have hs : IsAdelicSchwartzBruhat fun p => tn S unitBallIndicator Φ (sc t t p) := by
    have h1 := ((schwartzTwoVariableClosure_holds L _ hΦ.2).2.1 t).1
    have h2 := ((schwartzTwoVariableClosure_holds L _ h1).2.1 t).2
    convert h2 using 1
    funext p
    rw [tr2_sc, tr1_sc, sc_sc, one_mul, mul_one]
  convert isAdelicSchwartzBruhat_testFunction_mul hL hs using 1
  funext p
  simp only [Pi.mul_apply]
  by_cases h0 : Φ₀ p = 0
  · simp [h0]
  congr 1
  simp only [tn]
  rw [away_sc hΦ tm tm, Finset.prod_eq_one, one_mul]
  intro v hv
  have hz : ‖cv v p‖ ≤ max R 1 := (hR (cS S p) (by rw [show g (cS S p) = Φ₀ p from (e p).symm]; exact h0) ⟨v, hv⟩).trans (le_max_left _ _)
  have hc := hN ⟨v, hv⟩
  have hu : (cu v t).val = (SymplecticTransfer.unif v ^ N ⟨v, hv⟩).val := by rw [cu_iS_of_mem S _ ⟨v, hv⟩]
  have nu : ‖(cu v t).val‖ = ‖(SymplecticTransfer.unif v).val‖ ^ N ⟨v, hv⟩ := by rw [hu, Units.val_pow_eq_pow_val, norm_pow]
  have b : ∀ i, ‖cv v (sc t t p) i‖ ≤ 1 := fun i => by
    have hi : ‖cv v p i‖ ≤ max R 1 := (norm_le_pi_norm _ i).trans hz
    have : ‖cv v (sc t t p) i‖ = ‖cv v p i‖ * ‖(cu v t).val‖ := by
      fin_cases i
      · show ‖cv v (sc t t p) 0‖ = ‖cv v p 0‖ * _
        rw [cv_sc_apply_zero, norm_mul]
      · show ‖cv v (sc t t p) 1‖ = ‖cv v p 1‖ * _
        rw [cv_sc_apply_one, norm_mul]
    rw [this, nu, mul_comm]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans hc
  simp only [unitBallIndicator]
  rw [if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 b)]
theorem away_tr1 {S : Finset (Pl L)} {Φ : V2 L → ℂ} {t : IdeleGroup₃ L} (ht : ∀ w ∈ S, cu w t = 1) (hΦ : Away S Φ) : Away S (tr1 t Φ) := by
  have hcv : ∀ (v : Pl L), v ∈ S → ∀ p : V2 L, cv v (sc t 1 p) = cv v p := fun v hv p => funext fun i => by
    fin_cases i
    · show cv v (sc t 1 p) 0 = cv v p 0
      rw [cv_sc_apply_zero, ht v hv]; simp
    · show cv v (sc t 1 p) 1 = cv v p 1
      rw [cv_sc_apply_one]; simp [val_ideleComponent]
  refine ⟨fun p q h1 h2 => ?_, ?_⟩
  · rw [tr1_sc, tr1_sc]
    refine hΦ.1 _ _ (funext fun i => ?_) fun v hv => funext fun i => ?_
    · have := congrFun h1 i
      fin_cases i
      · show (p 0 * ideleToAdele t).1 = (q 0 * ideleToAdele t).1
        rw [Prod.fst_mul, Prod.fst_mul]
        exact congrArg (· * _) this
      · show (p 1 * ideleToAdele 1).1 = (q 1 * ideleToAdele 1).1
        rw [map_one, mul_one, mul_one]; exact this
    · have := congrFun (h2 v hv) i
      fin_cases i
      · show cv v (sc t 1 p) 0 = cv v (sc t 1 q) 0
        rw [cv_sc_apply_zero, cv_sc_apply_zero]
        exact congrArg (· * _) this
      · show cv v (sc t 1 p) 1 = cv v (sc t 1 q) 1
        rw [cv_sc_apply_one, cv_sc_apply_one]
        exact congrArg (· * _) this
  · have := ((schwartzTwoVariableClosure_holds L _ hΦ.2).2.1 t).1
    convert this using 1
    funext p
    simp only [tn, tr1_sc]
    congr 1
    exact Finset.prod_congr rfl fun v hv => by rw [hcv v hv]
theorem pureAtInfinity_tr1 {Φ : V2 L → ℂ} (t : IdeleGroup₃ L) (h : PuI Φ) : PuI (tr1 t Φ) := by
  obtain ⟨P, Q, B, e⟩ := h
  let c : ArchimedeanCompletionProduct L := (ideleToAdele t).1
  let c' : ArchimedeanCompletionProduct L := (ideleToAdele t⁻¹).1
  have cc : c * c' = 1 := by
    have := vI_mul_vI_inv t
    exact congrArg Prod.fst this
  let E : ArchimedeanCompletionProduct L ≃L[ℝ] ArchimedeanCompletionProduct L := ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.mul ℝ (ArchimedeanCompletionProduct L)).flip c)
    ((ContinuousLinearMap.mul ℝ (ArchimedeanCompletionProduct L)).flip c')
    (fun x => by
      show x * c * c' = x
      rw [mul_assoc, cc, mul_one]) (fun x => by
      show x * c' * c = x
      rw [mul_assoc, mul_comm c' c, cc, mul_one])
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E P, Q, fun y => B ![y 0 * t.2.val, y 1], fun p => ?_⟩
  rw [tr1, e]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  congr 1
  funext i
  fin_cases i <;> rfl
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

theorem p1_of (ws : VoronoiSumProperties) {C : UnitaryIdeleCharacterPair L} {S : Finset (Pl L)} {Φ₀ : V2 L → ℂ} (hL : IsPairTestFunctionAtPlaces S Φ₀) (h0 : P0 C S Φ₀) : P1 C S Φ₀ := by
  intro Φ hΦ hP t
  obtain ⟨g, hg, e⟩ := id hL
  obtain ⟨ε, e0, he⟩ := inv_g hg
  obtain ⟨a, ha⟩ := wa S t e0
  set r := principalIdele₂ L a with hr
  set u := iS S (fun w => cu w.1 (t * r⁻¹)) with hu
  set t' := t * r⁻¹ * u⁻¹ with ht'
  have um : u ∈ IdelesSupportedAt S := iS_mem _ _
  have ht1 : ∀ w ∈ S, cu w t' = 1 := fun w hw => by
    rw [← ideleComponentHom_apply, ht', map_mul, map_inv, ideleComponentHom_apply, ideleComponentHom_apply, hu, cu_iS_of_mem S _ ⟨w, hw⟩, mul_inv_cancel]
  have tt : t = r * u * t' := by
    rw [ht', show r * u * (t * r⁻¹ * u⁻¹) = t * (r * r⁻¹) * (u * u⁻¹) by ac_rfl]; simp
  have hA := away_tr1 ht1 hΦ
  have hP' := pureAtInfinity_tr1 t' hP
  have main : tr1 t (Φ₀ * Φ) = tr1 r (Φ₀ * tr1 t' Φ) := funext fun p => by
    rw [tr1_sc, tr1_sc, Pi.mul_apply, Pi.mul_apply, tr1_sc]
    have e1 : sc t 1 p = sc u 1 (sc t' 1 (sc r 1 p)) := by
      rw [sc_sc, sc_sc, tt]; congr 1
      · ac_rfl
      · simp
    have e2 : Φ (sc t 1 p) = Φ (sc t' 1 (sc r 1 p)) := by
      rw [e1, away_sc hΦ um (one_mem _)]
    have e3 : Φ₀ (sc t 1 p) = Φ₀ (sc r 1 p) := by
      have le : ∀ p, Φ₀ p = g (cS S p) := e
      have c1 : (fun w : S => cu w.1 t') = 1 := funext fun w => ht1 w.1 w.2
      have c2 : (fun w : S => cu w.1 (1 : IdeleGroup₃ L)) = 1 := funext fun w => by
        rw [← ideleComponentHom_apply, map_one]; rfl
      rw [e1, le, le, cS_sc, cS_sc, c1, c2, ac_one]
      exact he _ 1 (fun w => by rw [hu, cu_iS_of_mem S _ w]; exact ha w) (fun w => by simpa using e0) _
    rw [e2, e3]
  rw [d0_iff]
  intro m hm
  rw [main, lam_rat, (d0_iff C _).1 (h0 _ hA hP') m hm, mul_zero]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

theorem continuous_ideleComponent₃ (w : Pl L) : Continuous (cu w : IdeleGroup₃ L → _) :=
  Continuous.units_map _ (ev_cont w) |>.comp continuous_snd
theorem ideleComponent_mul (w : Pl L) (x y : IdeleGroup₃ L) : cu w (x * y) = cu w x * cu w y := map_mul (cuH w) x y
theorem ideleComponent_inv (w : Pl L) (x : IdeleGroup₃ L) : cu w x⁻¹ = (cu w x)⁻¹ := map_inv (cuH w) x
theorem ideleComponent_one (w : Pl L) : cu w (1 : IdeleGroup₃ L) = 1 := map_one (cuH w)
theorem IS_closed (S : Finset (Pl L)) : IsClosed ((IdelesSupportedAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) := by
  have e : ((IdelesSupportedAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) = {x | x.1 = 1} ∩ ⋂ w : {w // w ∉ S}, {x | cu w.1 x = 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h => ⟨h.1, fun w => Units.ext (h.2 w.1 w.2)⟩, fun h => ⟨h.1, fun w hw => congrArg Units.val (h.2 ⟨w, hw⟩)⟩⟩
  rw [e]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_iInter fun w => isClosed_eq (continuous_ideleComponent₃ w.1) continuous_const)
theorem sIdeleUnits_eq_setOf (S : Finset (Pl L)) : SIdeleUnits S = {u : IdelesSupportedAt S | u.1.2 ∈ IntegralFiniteAdeleUnits L} := by
  ext u
  refine ⟨fun h => mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun h w _ => mem_integralFiniteAdeleUnits_iff.1 h w⟩
  by_cases hw : w ∈ S
  · exact h w hw
  · rw [u.2.2 w hw]; simp
theorem isOpen_sIdeleUnits (S : Finset (Pl L)) : IsOpen (SIdeleUnits S) := by
  rw [sIdeleUnits_eq_setOf]
  exact isOpen_integralFiniteAdeleUnits.preimage (continuous_snd.comp continuous_subtype_val)
theorem isCompact_sIdeleUnits (S : Finset (Pl L)) : IsCompact (SIdeleUnits S) := by
  have hK : IsCompact (({1} : Set ((RP L → ℝˣ) × (CP L → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits L : Set (FiniteAdeles₄ L)ˣ)) :=
    isCompact_singleton.prod isCompact_UO
  have := (IS_closed S).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have e : SIdeleUnits S = Subtype.val ⁻¹' (({1} : Set ((RP L → ℝˣ) × (CP L → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits L : Set (FiniteAdeles₄ L)ˣ)) := by
    rw [sIdeleUnits_eq_setOf]
    ext u
    exact ⟨fun h => ⟨u.2.1, h⟩, fun h => h.2⟩
  rw [e]
  exact this
instance IS_lc (S : Finset (Pl L)) : LocallyCompactSpace (IdelesSupportedAt S) :=
  (IS_closed S).isClosedEmbedding_subtypeVal.locallyCompactSpace
def SIdeleUnitSubgroup (S : Finset (Pl L)) : Subgroup (IdelesSupportedAt S) where
  carrier := SIdeleUnits S
  mul_mem' {a b} h h' := fun w hw => by
    have := val_ideleComponent w (a * b).1
    show ‖ev w (a * b).1.2.val‖ = 1
    rw [← val_ideleComponent, Subgroup.coe_mul, ideleComponent_mul, Units.val_mul, norm_mul, val_ideleComponent, val_ideleComponent, h w hw, h' w hw, one_mul]
  one_mem' := fun w hw => by
    show ‖ev w (1 : IdeleGroup₃ L).2.val‖ = 1
    rw [← val_ideleComponent, ideleComponent_one]; simp
  inv_mem' {a} h := fun w hw => by
    show ‖ev w (a⁻¹ : IdelesSupportedAt S).1.2.val‖ = 1
    rw [← val_ideleComponent, Subgroup.coe_inv, ideleComponent_inv, Units.val_inv_eq_inv_val, norm_inv, val_ideleComponent, h w hw, inv_one]
theorem int_fin {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] (V : Subgroup G) (hV : IsOpen (V : Set G)) (hfin : m V ≠ ⊤) {ι : Type} (s : Finset ι) (r : ι → G)
    (hr : ∀ i ∈ s, ∀ j ∈ s, (r i)⁻¹ * r j ∈ V → i = j) (f : G → ℂ) (hf : ∀ x, ∀ v ∈ V, f (x * v) = f x)
    (hs : ∀ x, f x ≠ 0 → ∃ i ∈ s, (r i)⁻¹ * x ∈ V) : ∫ x, f x ∂m = ((m V).toReal : ℂ) * ∑ i ∈ s, f (r i) := by
  set A : ι → Set G := fun i => (fun x => (r i)⁻¹ * x) ⁻¹' (V : Set G) with hA
  have mA : ∀ i, MeasurableSet (A i) := fun i => (hV.preimage (continuous_const.mul continuous_id)).measurableSet
  have vA : ∀ i, m (A i) = m V := fun i => measure_preimage_mul m (r i)⁻¹ _
  have inA : ∀ i x, x ∈ A i → f (r i) = f x := fun i x hx => by
    have := hf (r i) _ hx
    rwa [mul_inv_cancel_left, eq_comm] at this
  have e : f = fun x => ∑ i ∈ s, (A i).indicator (fun _ => f (r i)) x := funext fun x => by
    by_cases h : ∃ i ∈ s, x ∈ A i
    · obtain ⟨i, hi, hx⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hx, inA i x hx]
      · intro j hj hji
        refine Set.indicator_of_notMem (fun hxj => hji ?_) _
        refine hr j hj i hi ?_
        have e2 : (r j)⁻¹ * r i = ((r j)⁻¹ * x) * ((r i)⁻¹ * x)⁻¹ := by group
        rw [e2]
        exact V.mul_mem hxj (V.inv_mem hx)
      · exact fun h => (h hi).elim
    · push Not at h
      have f0 : f x = 0 := by
        by_contra hne
        obtain ⟨i, hi, hx⟩ := hs x hne
        exact h i hi hx
      rw [f0, Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (h j hj) _]
  have ii : ∀ i, Integrable ((A i).indicator fun _ => f (r i)) m := fun i => by
    refine (integrable_indicator_iff (mA i)).2 (integrableOn_const ?_)
    rw [vA]; exact hfin
  conv_lhs => rw [e]
  rw [integral_finsetSum s fun i _ => ii i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (mA i)]
  simp [Measure.real, vA]
section quot
variable {S : Finset (Pl L)} (V : Subgroup (IdelesSupportedAt S))
abbrev UnitGroupQuotient := ↥(SIdeleUnitSubgroup S) ⧸ V.subgroupOf (SIdeleUnitSubgroup S)
def rp (q : UnitGroupQuotient V) : IdelesSupportedAt S := (Quotient.out q : SIdeleUnitSubgroup S).1
theorem cosetRepresentative_mem_unitGroup (q : UnitGroupQuotient V) : rp V q ∈ SIdeleUnitSubgroup S := (Quotient.out q : SIdeleUnitSubgroup S).2
theorem inv_mul_cosetRepresentative_mk_mem (x : SIdeleUnitSubgroup S) : (x.1)⁻¹ * rp V (QuotientGroup.mk x : UnitGroupQuotient V) ∈ V := by
  have : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : UnitGroupQuotient V)) : UnitGroupQuotient V) = QuotientGroup.mk x := QuotientGroup.out_eq' _
  have := QuotientGroup.eq.1 this.symm
  rw [Subgroup.mem_subgroupOf] at this
  simpa [rp] using this
theorem eq_of_inv_mul_cosetRepresentative_mem {q q' : UnitGroupQuotient V} (h : (rp V q)⁻¹ * rp V q' ∈ V) : q = q' := by
  have e : (QuotientGroup.mk (Quotient.out q) : UnitGroupQuotient V) = QuotientGroup.mk (Quotient.out q') :=
    QuotientGroup.eq.2 (by rw [Subgroup.mem_subgroupOf]; simpa [rp] using h)
  simpa [QuotientGroup.out_eq'] using e
def sQ [Fintype (UnitGroupQuotient V)] (F : IdelesSupportedAt S → ℂ) : ℂ := ∑ q : UnitGroupQuotient V, F (rp V q)
theorem of_inv {F : IdelesSupportedAt S → ℂ} (hF : ∀ x, ∀ v ∈ V, F (x * v) = F x) {x y : IdelesSupportedAt S} (h : x⁻¹ * y ∈ V) : F y = F x := by
  have := hF x _ h
  rwa [mul_inv_cancel_left] at this
theorem sQ_shift [Fintype (UnitGroupQuotient V)] {F : IdelesSupportedAt S → ℂ} (hF : ∀ x, ∀ v ∈ V, F (x * v) = F x) (y : SIdeleUnitSubgroup S) :
    sQ V (fun x => F (x * y.1)) = sQ V F := by
  simp only [sQ]
  rw [← Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk y : UnitGroupQuotient V)) (fun q => F (rp V q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.coe_mulRight]
  symm
  have h0 : (QuotientGroup.mk (⟨rp V q, cosetRepresentative_mem_unitGroup V q⟩ * y) : UnitGroupQuotient V) = q * QuotientGroup.mk y := by
    rw [QuotientGroup.mk_mul]; congr 1; exact QuotientGroup.out_eq' q
  have := inv_mul_cosetRepresentative_mk_mem V (⟨rp V q, cosetRepresentative_mem_unitGroup V q⟩ * y)
  rw [h0] at this
  exact of_inv V hF this
theorem sQ_inv [Fintype (UnitGroupQuotient V)] {F : IdelesSupportedAt S → ℂ} (hF : ∀ x, ∀ v ∈ V, F (x * v) = F x) :
    sQ V (fun x => F x⁻¹) = sQ V F := by
  simp only [sQ]
  rw [← Equiv.sum_comp (Equiv.inv (UnitGroupQuotient V)) (fun q => F (rp V q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.inv_apply]
  symm
  have h0 : (QuotientGroup.mk (⟨rp V q, cosetRepresentative_mem_unitGroup V q⟩⁻¹) : UnitGroupQuotient V) = q⁻¹ := by
    rw [QuotientGroup.mk_inv]; congr 1; exact QuotientGroup.out_eq' q
  have := inv_mul_cosetRepresentative_mk_mem V (⟨rp V q, cosetRepresentative_mem_unitGroup V q⟩⁻¹)
  rw [h0] at this
  exact of_inv V hF this
theorem exists_cosetRepresentative_inv_mul_mem (hV : V ≤ SIdeleUnitSubgroup S) {x : IdelesSupportedAt S} (hx : x ∈ SIdeleUnitSubgroup S) : ∃ q : UnitGroupQuotient V, (rp V q)⁻¹ * x ∈ V := by
  refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_⟩
  have := V.inv_mem (inv_mul_cosetRepresentative_mk_mem V ⟨x, hx⟩)
  simpa [mul_comm] using this
theorem fin_Q (hV : IsOpen (V : Set (IdelesSupportedAt S))) : Finite (UnitGroupQuotient V) := by
  haveI : CompactSpace (SIdeleUnitSubgroup S) := isCompact_iff_compactSpace.1 (isCompact_sIdeleUnits S)
  exact Subgroup.quotient_finite_of_isOpen _ (hV.preimage continuous_subtype_val)
end quot
theorem ker_open (w : Pl L) (η : (Fv L w)ˣ →* ℂˣ) (hc : Continuous η) (hu : ∀ x, ‖(η x : ℂ)‖ = 1) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < δ → η x = 1 := by
  have hc' : Continuous fun x : (Fv L w)ˣ => (η x : ℂ) := Units.continuous_val.comp hc
  have h1 : {x : (Fv L w)ˣ | ‖(η x : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : (Fv L w)ˣ) :=
    (isOpen_lt (hc'.sub continuous_const).norm continuous_const).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at h1
  obtain ⟨B, hB, hs⟩ := h1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x hx => ?_⟩
  have x1 : ‖x.val‖ = 1 := by
    have l1 : ‖x.val - 1‖ < 1 := hx.trans_le (min_le_right _ _)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x.val - 1) (y := 1) (by rw [norm_one]; exact l1.ne)
    rw [sub_add_cancel, norm_one, max_eq_right l1.le] at this
    exact this
  have pw : ∀ k : ℕ, ‖(x ^ k).val - 1‖ < δ := fun k => by
    have d : ‖x.val - 1‖ < δ := hx.trans_le (min_le_left _ _)
    induction k with
    | zero => simpa using hδ
    | succ k ih =>
      have e : (x ^ (k + 1)).val - 1 = (x ^ k).val * (x.val - 1) + ((x ^ k).val - 1) := by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_succ]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
      rw [norm_mul, Units.val_pow_eq_pow_val, norm_pow, x1, one_pow, one_mul]
      exact d
  refine Units.ext (AdelicSymplecticBasics.no_small (hu x) fun k => ?_)
  have : (x ^ k) ∈ {x : (Fv L w)ˣ | ‖(η x : ℂ) - 1‖ < 1} := hs (hb (by simpa [dist_eq_norm] using pw k))
  simpa [map_pow] using this
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

def fm (w : Pl L) (η : (Fv L w)ˣ →* ℂˣ) (k : ℤ) (x : Fv L w) : ℂ :=
  if h : x ≠ 0 ∧ ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ k then (η (Units.mk0 x h.1 / SymplecticTransfer.unif w ^ k) : ℂ) else 0
theorem qp (w : Pl L) : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
theorem norm_ϖ (w : Pl L) (k : ℤ) : ‖(SymplecticTransfer.unif w ^ k).val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k := by
  rw [SymplecticTransfer.norm_unif_zpow, _root_.inv_zpow']
theorem shellCharacter_mul_uniformizer_zpow (w : Pl L) (η) (k j : ℤ) (x : Fv L w) : fm w η k (x * (SymplecticTransfer.unif w ^ j).val) = fm w η (k - j) x := by
  have q0 := (qp w).ne'
  have c : ‖x * (SymplecticTransfer.unif w ^ j).val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k ↔ ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ (k - j) := by
    rw [norm_mul, norm_ϖ, zpow_sub₀ (inv_ne_zero q0), eq_div_iff (zpow_ne_zero _ (inv_ne_zero q0))]
  have n : x * (SymplecticTransfer.unif w ^ j).val ≠ 0 ↔ x ≠ 0 := ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h (Units.ne_zero _)⟩
  by_cases h : x ≠ 0 ∧ ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ (k - j)
  · have h' : x * (SymplecticTransfer.unif w ^ j).val ≠ 0 ∧ ‖x * (SymplecticTransfer.unif w ^ j).val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k := ⟨n.2 h.1, c.2 h.2⟩
    rw [fm, fm, dif_pos h, dif_pos h']
    congr 2
    refine Units.ext ?_
    rw [_root_.zpow_sub]
    simp only [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val]
    have a1 : (SymplecticTransfer.unif w ^ j).val ≠ 0 := Units.ne_zero _
    have a2 : (SymplecticTransfer.unif w ^ k).val ≠ 0 := Units.ne_zero _
    generalize (SymplecticTransfer.unif w ^ j).val = A at *
    generalize (SymplecticTransfer.unif w ^ k).val = B at *
    field_simp
  · have h' : ¬ (x * (SymplecticTransfer.unif w ^ j).val ≠ 0 ∧ ‖x * (SymplecticTransfer.unif w ^ j).val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k) := fun e => h ⟨n.1 e.1, c.1 e.2⟩
    rw [fm, fm, dif_neg h, dif_neg h']
theorem shellCharacter_mul_unit (w : Pl L) (η) (k : ℤ) (x : Fv L w) (u : (Fv L w)ˣ) (hu : ‖u.val‖ = 1) :
    fm w η k (x * u.val) = (η u : ℂ) * fm w η k x := by
  have n : x * u.val ≠ 0 ↔ x ≠ 0 := ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h (Units.ne_zero _)⟩
  have c : ‖x * u.val‖ = ‖x‖ := by rw [norm_mul, hu, mul_one]
  by_cases h : x ≠ 0 ∧ ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ k
  · have h' : x * u.val ≠ 0 ∧ ‖x * u.val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k := ⟨n.2 h.1, c.trans h.2⟩
    rw [fm, fm, dif_pos h, dif_pos h', ← Units.val_mul, ← map_mul]
    congr 2
    refine Units.ext ?_
    simp only [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mul]
    ring
  · have h' : ¬ (x * u.val ≠ 0 ∧ ‖x * u.val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k) := fun e => h ⟨n.1 e.1, c.symm.trans e.2⟩
    rw [fm, fm, dif_neg h, dif_neg h', mul_zero]
theorem norm_eq_one_of_norm_sub_one_lt_one₉ {w : Pl L} {x : Fv L w} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact this
theorem isLocallyConstant_shellCharacter (w : Pl L) (η : (Fv L w)ˣ →* ℂˣ) (hc : Continuous η) (hu : ∀ x, ‖(η x : ℂ)‖ = 1) (k : ℤ) : IsLocallyConstant (fm w η k) := by
  obtain ⟨δ, d0, d1, hd⟩ := ker_open w η hc hu
  have rp0 : 0 < (SymplecticTransfer.qv w)⁻¹ ^ k := zpow_pos (inv_pos.2 (qp w)) k
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases h : ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ k
  · have x0 : x ≠ 0 := fun e => by rw [e, norm_zero] at h; exact rp0.ne h
    have xp : 0 < ‖x‖ := norm_pos_iff.2 x0
    refine ⟨Metric.ball x (δ * ‖x‖), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), fun y hy => ?_⟩
    have hy' : ‖y - x‖ < δ * ‖x‖ := by simpa [dist_eq_norm] using hy
    set r : Fv L w := y / x with hr
    have r1 : ‖r - 1‖ < δ := by
      rw [show r - 1 = (y - x) / x by rw [hr]; field_simp, norm_div, div_lt_iff₀ xp]
      exact hy'
    have rn : ‖r‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₉ (r1.trans_le d1)
    have r0 : r ≠ 0 := fun e => by rw [e, norm_zero] at rn; exact zero_ne_one rn
    have e : y = x * (Units.mk0 r r0).val := by rw [Units.val_mk0, hr]; field_simp
    rw [e, shellCharacter_mul_unit w η k x _ (by simpa using rn), hd _ (by simpa using r1)]
    simp
  · have hO : IsOpen {y : Fv L w | ‖y‖ = (SymplecticTransfer.qv w)⁻¹ ^ k}ᶜ := (isClosed_eq continuous_norm continuous_const).isOpen_compl
    have z : ∀ y : Fv L w, ‖y‖ ≠ (SymplecticTransfer.qv w)⁻¹ ^ k → fm w η k y = 0 := fun y hy => by
      rw [fm, dif_neg fun e => hy e.2]
    exact ⟨_, hO, h, fun y hy => by rw [z y hy, z x h]⟩
theorem shellCharacter_eq_zero_of_norm_ne {w : Pl L} {η k} {x : Fv L w} (h : ‖x‖ ≠ (SymplecticTransfer.qv w)⁻¹ ^ k) : fm w η k x = 0 := by
  rw [fm, dif_neg fun e => h e.2]
def ValuationMonomial {S : Finset (Pl L)} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (m m' : S → ℤ) (z : LocalPairsAtPlaces S) : ℂ :=
  ∏ w : S, fm w.1 (ξ w.1) (m w) (z w 0) * fm w.1 (ξ w.1) (m' w) (z w 1)
theorem lc_prod {X ι : Type} [TopologicalSpace X] (s : Finset ι) (F : ι → X → ℂ) (h : ∀ i ∈ s, IsLocallyConstant (F i)) :
    IsLocallyConstant fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem LCC_Mo_of_ramified {S : Finset (Pl L)} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) (m m' : S → ℤ) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (ValuationMonomial ξ m m') := by
  refine ⟨lc_prod _ _ fun w _ => ?_, ?_⟩
  · have r := hξ w.1 w.2
    have a0 : Continuous fun z : LocalPairsAtPlaces S => z w 0 := (continuous_apply 0).comp (continuous_apply w)
    have a1 : Continuous fun z : LocalPairsAtPlaces S => z w 1 := (continuous_apply 1).comp (continuous_apply w)
    exact ((isLocallyConstant_shellCharacter w.1 _ r.1 r.2.1 _).comp_continuous a0).mul ((isLocallyConstant_shellCharacter w.1 _ r.1 r.2.1 _).comp_continuous a1)
  · refine HasCompactSupport.intro (K := Set.pi univ fun w : S => Set.pi univ fun i : Fin 2 =>
      Metric.closedBall (0 : Fv L w.1) (![(SymplecticTransfer.qv w.1)⁻¹ ^ m w, (SymplecticTransfer.qv w.1)⁻¹ ^ m' w] i))
      (isCompact_univ_pi fun w => isCompact_univ_pi fun i => isCompact_closedBall _ _) fun z hz => ?_
    simp only [Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hz
    obtain ⟨w, i, hi⟩ := hz
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    have hi' : ¬ ‖z w i‖ ≤ ![(SymplecticTransfer.qv w.1)⁻¹ ^ m w, (SymplecticTransfer.qv w.1)⁻¹ ^ m' w] i := by simpa using hi
    fin_cases i
    · rw [shellCharacter_eq_zero_of_norm_ne (x := z w 0) (fun e => hi' (by simpa using e.le)), zero_mul]
    · rw [shellCharacter_eq_zero_of_norm_ne (x := z w 1) (fun e => hi' (by simpa using e.le)), mul_zero]
theorem testFunction_eq_sum_valuationMonomial {S : Finset (Pl L)} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (c : (S → ℤ) →₀ ℂ) (p : V2 L) :
    shellTestFunction S ξ c p = c.sum fun n a => a * ValuationMonomial ξ n 0 (cS S p) := by
  refine Finsupp.sum_congr fun n _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [cS, Pi.zero_apply]
  by_cases h : ‖cv w.1 p 0‖ = (SymplecticTransfer.qv w.1)⁻¹ ^ n w ∧ cv w.1 p 0 ≠ 0 ∧ ‖cv w.1 p 1‖ = 1 ∧ cv w.1 p 1 ≠ 0
  · rw [dif_pos h, fm, fm, dif_pos ⟨h.2.1, h.1⟩, dif_pos ⟨h.2.2.2, by simpa using h.2.2.1⟩]
    simp
  · rw [dif_neg h]
    by_cases a : cv w.1 p 0 ≠ 0 ∧ ‖cv w.1 p 0‖ = (SymplecticTransfer.qv w.1)⁻¹ ^ n w
    · have b : ¬ (cv w.1 p 1 ≠ 0 ∧ ‖cv w.1 p 1‖ = (SymplecticTransfer.qv w.1)⁻¹ ^ (0 : ℤ)) := fun b =>
        h ⟨a.2, a.1, by simpa using b.2, b.1⟩
      rw [fm, fm, dif_neg b, mul_zero]
    · rw [fm, dif_neg a, zero_mul]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

def ca (S : Finset (Pl L)) (a : IdeleGroup₃ L) : PS S := fun w => cu w.1 a
theorem componentsAt_mul (S : Finset (Pl L)) (a b : IdeleGroup₃ L) : ca S (a * b) = ca S a * ca S b := funext fun w => ideleComponent_mul _ _ _
theorem componentsAt_one (S : Finset (Pl L)) : ca S (1 : IdeleGroup₃ L) = 1 := funext fun w => ideleComponent_one _
theorem componentsAt_inv (S : Finset (Pl L)) (a : IdeleGroup₃ L) : ca S a⁻¹ = (ca S a)⁻¹ := funext fun w => ideleComponent_inv _ _
variable {S : Finset (Pl L)}
def Vst (g : LocalPairsAtPlaces S → ℂ) (χ : IdeleGroup₃ L →* ℂˣ) : Subgroup (IdelesSupportedAt S) where
  carrier := {v | v ∈ SIdeleUnitSubgroup S ∧ (∀ z, g (ac (ca S v.1) 1 z) = g z) ∧ (∀ z, g (ac 1 (ca S v.1) z) = g z) ∧ χ v.1 = 1}
  mul_mem' {a b} ha hb := ⟨(SIdeleUnitSubgroup S).mul_mem ha.1 hb.1, fun z => by
      rw [Subgroup.coe_mul, componentsAt_mul, ← hb.2.1 z, ← ha.2.1 (ac (ca S b.1) 1 z), ac_ac, mul_one, mul_comm],
    fun z => by
      rw [Subgroup.coe_mul, componentsAt_mul, ← hb.2.2.1 z, ← ha.2.2.1 (ac 1 (ca S b.1) z), ac_ac, mul_one, mul_comm],
    by rw [Subgroup.coe_mul, map_mul, ha.2.2.2, hb.2.2.2, mul_one]⟩
  one_mem' := ⟨one_mem _, fun z => by simp [componentsAt_one, ac_one], fun z => by simp [componentsAt_one, ac_one], by simp⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun z => by
      have := ha.2.1 (ac (ca S (a⁻¹ : IdelesSupportedAt S).1) 1 z)
      rw [ac_ac, Subgroup.coe_inv, componentsAt_inv, inv_mul_cancel, mul_one, ac_one] at this
      rw [Subgroup.coe_inv, componentsAt_inv]
      exact this.symm,
    fun z => by
      have := ha.2.2.1 (ac 1 (ca S (a⁻¹ : IdelesSupportedAt S).1) z)
      rw [ac_ac, Subgroup.coe_inv, componentsAt_inv, inv_mul_cancel, mul_one, ac_one] at this
      rw [Subgroup.coe_inv, componentsAt_inv]
      exact this.symm,
    by rw [Subgroup.coe_inv, map_inv, ha.2.2.2, inv_one]⟩
theorem Vst_le (g : LocalPairsAtPlaces S → ℂ) (χ) : Vst g χ ≤ SIdeleUnitSubgroup S := fun _ h => h.1
theorem fin_min {ι : Type} [Finite ι] (δ : ι → ℝ) (h : ∀ i, 0 < δ i) : ∃ ε > 0, ∀ i, ε ≤ δ i := by
  rcases isEmpty_or_nonempty ι with e | e
  · exact ⟨1, one_pos, fun i => (e.false i).elim⟩
  · obtain ⟨i₀, hi⟩ := Finite.exists_min δ
    exact ⟨δ i₀, h i₀, hi⟩
theorem Vst_open {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) {χ : IdeleGroup₃ L →* ℂˣ}
    (hχ : ∃ ε > 0, ∀ a : IdelesSupportedAt S, (∀ w : S, ‖(cu w.1 a.1).val - 1‖ < ε) → χ a.1 = 1) : IsOpen (Vst g χ : Set (IdelesSupportedAt S)) := by
  obtain ⟨ε₁, p₁, h₁⟩ := hχ
  obtain ⟨ε₂, p₂, h₂⟩ := inv_g hg
  set ε := min (min ε₁ ε₂) 1 with hε
  have p : 0 < ε := lt_min (lt_min p₁ p₂) one_pos
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ 1 := min_le_right _ _
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hW : IsOpen (⋂ w : S, {a : IdelesSupportedAt S | ‖(cu w.1 a.1).val - 1‖ < ε}) := isOpen_iInter_of_finite fun w =>
    isOpen_lt (((Units.continuous_val.comp (continuous_ideleComponent₃ w.1)).comp continuous_subtype_val).sub continuous_const).norm continuous_const
  refine Filter.mem_of_superset (hW.mem_nhds (mem_iInter.2 fun w => ?_)) fun a ha => ?_
  · simp [ideleComponent_one, p]
  · have ha' : ∀ w : S, ‖(cu w.1 a.1).val - 1‖ < ε := fun w => mem_iInter.1 ha w
    have c1 : ∀ w : S, ‖(ca S a.1 w).val - 1‖ < ε₂ := fun w => (ha' w).trans_le l2
    have o1 : ∀ w : S, ‖((1 : PS S) w).val - 1‖ < ε₂ := fun w => by simpa using p₂
    exact ⟨fun w hw => norm_eq_one_of_norm_sub_one_lt_one₉ (x := (cu w a.1).val) ((ha' ⟨w, hw⟩).trans_le l3), h₂ _ _ c1 o1, h₂ _ _ o1 c1,
      h₁ a fun w => (ha' w).trans_le l1⟩
def gE (g : LocalPairsAtPlaces S → ℂ) (χ : IdeleGroup₃ L →* ℂˣ) (z : LocalPairsAtPlaces S) (p q : IdelesSupportedAt S) : ℂ :=
  (χ p.1 : ℂ) * (χ q.1 : ℂ) * g (ac (ca S p.1) (ca S q.1) z)
theorem gE_r {g : LocalPairsAtPlaces S → ℂ} {χ} (z p q) {x : IdelesSupportedAt S} (hx : x ∈ Vst g χ) : gE g χ z p (q * x) = gE g χ z p q := by
  simp only [gE, Subgroup.coe_mul, map_mul, hx.2.2.2, componentsAt_mul, Units.val_mul, Units.val_one, mul_one]
  congr 1
  have := hx.2.2.1 (ac (ca S p.1) (ca S q.1) z)
  rwa [ac_ac, mul_one] at this
theorem gE_l {g : LocalPairsAtPlaces S → ℂ} {χ} (z q p) {x : IdelesSupportedAt S} (hx : x ∈ Vst g χ) : gE g χ z (p * x) q = gE g χ z p q := by
  simp only [gE, Subgroup.coe_mul, map_mul, hx.2.2.2, componentsAt_mul, Units.val_mul, Units.val_one, mul_one]
  congr 1
  have := hx.2.1 (ac (ca S p.1) (ca S q.1) z)
  rwa [ac_ac, mul_one] at this
section
variable (g : LocalPairsAtPlaces S → ℂ) (χ : IdeleGroup₃ L →* ℂˣ) [Fintype (UnitGroupQuotient (Vst g χ))]
def hh (z : LocalPairsAtPlaces S) : ℂ := sQ (Vst g χ) fun p => sQ (Vst g χ) fun q => gE g χ z p q
variable {g χ}
theorem unitAverage_act_eq_inv_mul (v v' : SIdeleUnitSubgroup S) (z : LocalPairsAtPlaces S) :
    hh g χ (ac (ca S v.1.1) (ca S v'.1.1) z) = (χ v.1.1 : ℂ)⁻¹ * (χ v'.1.1 : ℂ)⁻¹ * hh g χ z := by
  have e : ∀ p q, gE g χ (ac (ca S v.1.1) (ca S v'.1.1) z) p q = (χ v.1.1 : ℂ)⁻¹ * (χ v'.1.1 : ℂ)⁻¹ * gE g χ z (p * v.1) (q * v'.1) := fun p q => by
    have a1 := chi_ne χ v.1.1
    have a2 := chi_ne χ v'.1.1
    simp only [gE, Subgroup.coe_mul, map_mul, componentsAt_mul, Units.val_mul, ac_ac]
    rw [mul_comm (ca S v.1.1), mul_comm (ca S v'.1.1)]
    field_simp
  simp only [hh, e]
  have inner : ∀ p, sQ (Vst g χ) (fun q => (χ v.1.1 : ℂ)⁻¹ * (χ v'.1.1 : ℂ)⁻¹ * gE g χ z (p * v.1) (q * v'.1)) =
      (χ v.1.1 : ℂ)⁻¹ * (χ v'.1.1 : ℂ)⁻¹ * sQ (Vst g χ) (fun q => gE g χ z (p * v.1) q) := fun p => by
    rw [← sQ_shift (Vst g χ) (F := fun q => gE g χ z (p * v.1) q) (fun x y hy => gE_r z _ x hy) v']
    simp only [sQ, Finset.mul_sum]
  simp only [inner]
  have hF : ∀ x, ∀ y ∈ Vst g χ, sQ (Vst g χ) (fun q => gE g χ z (x * y) q) = sQ (Vst g χ) fun q => gE g χ z x q := fun x y hy => by
    simp only [sQ]
    exact Finset.sum_congr rfl fun q _ => gE_l z _ x hy
  rw [← sQ_shift (Vst g χ) (F := fun p => sQ (Vst g χ) fun q => gE g χ z p q) hF v]
  simp only [sQ, Finset.mul_sum]
end
theorem locallyConstantCompactSupport_add {X : Type} [TopologicalSpace X] {f g : X → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem LCC_const_mul {X : Type} [TopologicalSpace X] {f : X → ℂ} (c : ℂ) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => c * f x :=
  ⟨(IsLocallyConstant.const c).mul hf.1, hf.2.mul_left⟩
theorem locallyConstantCompactSupport_sum {X ι : Type} [TopologicalSpace X] (s : Finset ι) (F : ι → X → ℂ) (h : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F i)) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact locallyConstantCompactSupport_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem ac_c (u u' : PS S) : Continuous (ac u u') :=
  ac_cont.comp (f := fun z : LocalPairsAtPlaces S => ((u, u'), z)) (continuous_const.prodMk continuous_id)
def acH (u u' : PS S) : LocalPairsAtPlaces S ≃ₜ LocalPairsAtPlaces S where
  toFun := ac u u'
  invFun := ac u⁻¹ u'⁻¹
  left_inv z := by
    show ac u⁻¹ u'⁻¹ (ac u u' z) = z
    rw [ac_ac, mul_inv_cancel, mul_inv_cancel, ac_one]
  right_inv z := by
    show ac u u' (ac u⁻¹ u'⁻¹ z) = z
    rw [ac_ac, inv_mul_cancel, inv_mul_cancel, ac_one]
  continuous_toFun := ac_c _ _
  continuous_invFun := ac_c _ _
theorem locallyConstantCompactSupport_comp_act {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (u u' : PS S) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun z => g (ac u u' z) :=
  ⟨hg.1.comp_continuous (acH u u').continuous, hg.2.comp_homeomorph (acH u u')⟩
theorem LCC_hh_of_LCC {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (χ : IdeleGroup₃ L →* ℂˣ) [Fintype (UnitGroupQuotient (Vst g χ))] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hh g χ) := by
  refine locallyConstantCompactSupport_sum _ _ fun p _ => locallyConstantCompactSupport_sum _ _ fun q _ => ?_
  exact LCC_const_mul _ (locallyConstantCompactSupport_comp_act hg _ _)
theorem uniformly_locallyConstant_of_compactSupport {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : ∃ δ > 0, ∀ z z' : LocalPairsAtPlaces S, (∀ w i, ‖z w i - z' w i‖ < δ) → g z = g z' := by
  have h := inv_nhds (G := Multiplicative (LocalPairsAtPlaces S)) (fun u x => Multiplicative.toAdd u + x)
    ((continuous_toAdd.comp continuous_fst).add continuous_snd) (fun x => by simp)
    (fun u x => by simp) hg
  have h' : {u : LocalPairsAtPlaces S | ∀ x, g (u + x) = g x} ∈ 𝓝 (0 : LocalPairsAtPlaces S) := h
  obtain ⟨δ, d0, hd⟩ := Metric.mem_nhds_iff.1 h'
  refine ⟨δ, d0, fun z z' hz => ?_⟩
  have : z - z' ∈ Metric.ball (0 : LocalPairsAtPlaces S) δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff d0]
    exact fun w => (pi_norm_lt_iff d0).2 fun i => hz w i
  have := hd this z'
  rwa [sub_add_cancel] at this
def zw (m m' : S → ℤ) : LocalPairsAtPlaces S := fun w => ![(SymplecticTransfer.unif w.1 ^ m w).val, (SymplecticTransfer.unif w.1 ^ m' w).val]
theorem int_bd {q : ℝ} (hq : 1 < q) (R : ℝ) : ∃ N : ℕ, ∀ k : ℤ, q ^ k ≤ R → k ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hq
  refine ⟨N, fun k hk => ?_⟩
  by_contra h
  push Not at h
  have := zpow_lt_zpow_right₀ hq h
  rw [zpow_natCast] at this
  linarith
theorem box_of {h : LocalPairsAtPlaces S → ℂ} (hl : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h) (hz : ∀ z w i, z w i = 0 → h z = 0) :
    ∃ N : ℕ, ∀ m m' : S → ℤ, h (zw m m') ≠ 0 → ∀ w, |m w| ≤ N ∧ |m' w| ≤ N := by
  obtain ⟨R, hR⟩ := bdd_g hl
  obtain ⟨δ, d0, hd⟩ := uniformly_locallyConstant_of_compactSupport hl
  have lo : ∀ z : LocalPairsAtPlaces S, h z ≠ 0 → ∀ w i, δ ≤ ‖z w i‖ := fun z hne w i => by
    by_contra hlt
    push Not at hlt
    refine hne ?_
    set z' : LocalPairsAtPlaces S := Function.update z w (Function.update (z w) i 0) with hz'
    have e0 : z' w i = 0 := by simp [hz']
    rw [hd z z' (fun w' i' => ?_), hz z' w i e0]
    by_cases e1 : w' = w
    · subst e1
      by_cases e2 : i' = i
      · subst e2; simpa [hz'] using hlt
      · simpa [hz', e2] using d0
    · simpa [hz', e1] using d0
  have up : ∀ z : LocalPairsAtPlaces S, h z ≠ 0 → ∀ w i, ‖z w i‖ ≤ R := fun z hne w i =>
    (norm_le_pi_norm _ i).trans (hR z hne w)
  choose N₁ h₁ using fun w : S => int_bd (SymplecticTransfer.one_lt_residueCard₇ w.1) R
  choose N₂ h₂ using fun w : S => int_bd (SymplecticTransfer.one_lt_residueCard₇ w.1) δ⁻¹
  refine ⟨∑ w, (N₁ w + N₂ w), fun m m' hne w => ?_⟩
  have bN : (N₁ w + N₂ w : ℕ) ≤ ∑ w, (N₁ w + N₂ w) := Finset.single_le_sum (f := fun w => N₁ w + N₂ w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  have bN' : ((N₁ w : ℤ) + N₂ w) ≤ ((∑ w, (N₁ w + N₂ w) : ℕ) : ℤ) := by exact_mod_cast bN
  have key : ∀ (i : Fin 2) (k : ℤ), ‖zw m m' w i‖ = ‖(SymplecticTransfer.unif w.1 ^ k).val‖ → |k| ≤ ((∑ w, (N₁ w + N₂ w) : ℕ) : ℤ) := fun i k e => by
    have a := up _ hne w i
    have b := lo _ hne w i
    rw [e, SymplecticTransfer.norm_unif_zpow] at a b
    have c1 := h₁ w (-k) a
    have c2 : k ≤ N₂ w := h₂ w k (by
      rw [_root_.zpow_neg] at b
      have := SymplecticTransfer.residueCard_pos₃ w.1
      exact (le_inv_comm₀ d0 (zpow_pos this k)).1 b)
    rw [abs_le]
    constructor <;> omega
  exact ⟨key 0 _ rfl, key 1 _ rfl⟩
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
def xH (S : Finset (Pl L)) (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) : IdeleGroup₃ L →* ℂˣ where
  toFun u := ∏ w ∈ S, (ξ w (cu w u))⁻¹
  map_one' := by simp [ideleComponent_one]
  map_mul' a b := by simp only [ideleComponent_mul, map_mul, mul_inv, Finset.prod_mul_distrib]
theorem xH_iS_eq_inv_prod (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (u : PS S) : xH S ξ (iS S u) = (∏ w : S, ξ w.1 (u w))⁻¹ := by
  show ∏ w ∈ S, (ξ w (cu w (iS S u)))⁻¹ = _
  rw [← Finset.prod_coe_sort, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [cu_iS_of_mem]
theorem ca_iS_eq_self (u : PS S) : ca S (iS S u) = u := funext fun w => cu_iS_of_mem S u w
def uG (u : PS S) (h : ∀ w, ‖(u w).val‖ = 1) : SIdeleUnitSubgroup S := ⟨⟨iS S u, iS_mem S u⟩, fun w hw => by
  have := h ⟨w, hw⟩
  rw [← cu_iS_of_mem S u ⟨w, hw⟩] at this
  exact this⟩
theorem hh_ac_eq_prod_mul {g : LocalPairsAtPlaces S → ℂ} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) [Fintype (UnitGroupQuotient (Vst g (xH S ξ)))] (u u' : PS S) (h : ∀ w, ‖(u w).val‖ = 1)
    (h' : ∀ w, ‖(u' w).val‖ = 1) (z : LocalPairsAtPlaces S) :
    hh g (xH S ξ) (ac u u' z) = ((∏ w : S, ξ w.1 (u w) : ℂˣ) : ℂ) * ((∏ w : S, ξ w.1 (u' w) : ℂˣ) : ℂ) * hh g (xH S ξ) z := by
  have := unitAverage_act_eq_inv_mul (g := g) (χ := xH S ξ) (uG u h) (uG u' h') z
  simp only [uG, ca_iS_eq_self, xH_iS_eq_inv_prod] at this
  rw [this]
  simp
theorem unitAverage_eq_zero_of_ramified {g : LocalPairsAtPlaces S → ℂ} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) [Fintype (UnitGroupQuotient (Vst g (xH S ξ)))] (z : LocalPairsAtPlaces S) (w : S) (i : Fin 2)
    (hz : z w i = 0) : hh g (xH S ξ) z = 0 := by
  obtain ⟨-, -, x, hx, hne⟩ := hξ w.1 w.2
  set u : PS S := Function.update 1 w x with hu
  have un : ∀ w', ‖(u w').val‖ = 1 := fun w' => by
    by_cases e : w' = w
    · subst e; simpa [hu] using hx
    · simp [hu, e]
  have pr : (∏ w' : S, ξ w'.1 (u w')) = ξ w.1 x := by
    rw [Finset.prod_eq_single w]
    · simp [hu]
    · intro b _ hb; simp [hu, hb]
    · simp
  have p1 : (∏ w' : S, ξ w'.1 ((1 : PS S) w')) = 1 := by simp
  have on : ∀ w', ‖((1 : PS S) w').val‖ = 1 := fun w' => by simp
  have c : ((ξ w.1 x : ℂˣ) : ℂ) ≠ 1 := fun e => hne (Units.ext e)
  have fin : ∀ a : ℂ, a = (ξ w.1 x : ℂ) * a → a = 0 := fun a e => by
    by_contra h0
    exact c (mul_right_cancel₀ h0 (by rw [one_mul]; exact e.symm))
  fin_cases i
  · have e : ac u 1 z = z := by
      funext w' i
      by_cases e : w' = w
      · subst e
        fin_cases i
        · have hz' : z w' 0 = 0 := hz
          simp [ac, hz']
        · simp [ac, hu]
      · fin_cases i <;> simp [ac, hu, e]
    have := hh_ac_eq_prod_mul (g := g) ξ u 1 un on z
    rw [e, pr, p1] at this
    exact fin _ (by simpa using this)
  · have e : ac 1 u z = z := by
      funext w' i
      by_cases e : w' = w
      · subst e
        fin_cases i
        · simp [ac, hu]
        · have hz' : z w' 1 = 0 := hz
          simp [ac, hz']
      · fin_cases i <;> simp [ac, hu, e]
    have := hh_ac_eq_prod_mul (g := g) ξ 1 u on un z
    rw [e, pr, p1] at this
    exact fin _ (by simpa using this)
def IntegerBox (S : Finset (Pl L)) (N : ℕ) : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
theorem mem_integerBox_iff {N : ℕ} {m : S → ℤ} : m ∈ IntegerBox S N ↔ ∀ w, |m w| ≤ N := by
  simp only [IntegerBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
theorem inv_residueCard_zpow_injective (w : Pl L) {a b : ℤ} (h : (SymplecticTransfer.qv w)⁻¹ ^ a = (SymplecticTransfer.qv w)⁻¹ ^ b) : a = b :=
  zpow_right_injective₀ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)).ne h
theorem exists_val {w : Pl L} {x : Fv L w} (h : x ≠ 0) : ∃ k : ℤ, ‖x‖ = (SymplecticTransfer.qv w)⁻¹ ^ k := by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow h
  exact ⟨-k, by rw [hk, _root_.inv_zpow', neg_neg]⟩
theorem exp_of {h : LocalPairsAtPlaces S → ℂ} (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ)
    (iso : ∀ u u' : PS S, (∀ w, ‖(u w).val‖ = 1) → (∀ w, ‖(u' w).val‖ = 1) → ∀ z, h (ac u u' z) =
      ((∏ w : S, ξ w.1 (u w) : ℂˣ) : ℂ) * ((∏ w : S, ξ w.1 (u' w) : ℂˣ) : ℂ) * h z)
    (hz : ∀ z w i, z w i = 0 → h z = 0) {N : ℕ} (hN : ∀ m m' : S → ℤ, h (zw m m') ≠ 0 → ∀ w, |m w| ≤ N ∧ |m' w| ≤ N) (z : LocalPairsAtPlaces S) :
    h z = ∑ k ∈ IntegerBox S N, ∑ k' ∈ IntegerBox S N, h (zw k k') * ValuationMonomial ξ k k' z := by
  by_cases hz0 : ∀ w i, z w i ≠ 0
  · choose m hm using fun w : S => exists_val (hz0 w 0)
    choose m' hm' using fun w : S => exists_val (hz0 w 1)
    set u : PS S := fun w => Units.mk0 _ (hz0 w 0) / SymplecticTransfer.unif w.1 ^ m w with hu
    set u' : PS S := fun w => Units.mk0 _ (hz0 w 1) / SymplecticTransfer.unif w.1 ^ m' w with hu'
    have un : ∀ w, ‖(u w).val‖ = 1 := fun w => by
      simp only [hu, Units.val_div_eq_div_val, Units.val_mk0, norm_div, hm, norm_ϖ]
      exact div_self (zpow_pos (inv_pos.2 (qp _)) _).ne'
    have un' : ∀ w, ‖(u' w).val‖ = 1 := fun w => by
      simp only [hu', Units.val_div_eq_div_val, Units.val_mk0, norm_div, hm', norm_ϖ]
      exact div_self (zpow_pos (inv_pos.2 (qp _)) _).ne'
    have ez : z = ac u u' (zw m m') := by
      funext w i
      have a1 : (SymplecticTransfer.unif w.1 ^ m w).val ≠ 0 := Units.ne_zero _
      have a2 : (SymplecticTransfer.unif w.1 ^ m' w).val ≠ 0 := Units.ne_zero _
      fin_cases i
      · show z w 0 = (SymplecticTransfer.unif w.1 ^ m w).val * (u w).val
        simp only [hu, Units.val_div_eq_div_val, Units.val_mk0]
        field_simp
      · show z w 1 = (SymplecticTransfer.unif w.1 ^ m' w).val * (u' w).val
        simp only [hu', Units.val_div_eq_div_val, Units.val_mk0]
        field_simp
    have M1 : ValuationMonomial ξ m m' z = ((∏ w : S, ξ w.1 (u w) : ℂˣ) : ℂ) * ((∏ w : S, ξ w.1 (u' w) : ℂˣ) : ℂ) := by
      rw [Units.coe_prod, Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [fm, fm, dif_pos ⟨hz0 w 0, hm w⟩, dif_pos ⟨hz0 w 1, hm' w⟩]
    have M0 : ∀ k k', (k, k') ≠ (m, m') → ValuationMonomial ξ k k' z = 0 := fun k k' hk => by
      by_cases e : k = m
      · have e' : k' ≠ m' := fun e' => hk (by rw [e, e'])
        obtain ⟨w, hw⟩ := Function.ne_iff.1 e'
        refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
        rw [shellCharacter_eq_zero_of_norm_ne (x := z w 1) (fun c => hw (inv_residueCard_zpow_injective w.1 (c.symm.trans (hm' w)))), mul_zero]
      · obtain ⟨w, hw⟩ := Function.ne_iff.1 e
        refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
        rw [shellCharacter_eq_zero_of_norm_ne (x := z w 0) (fun c => hw (inv_residueCard_zpow_injective w.1 (c.symm.trans (hm w)))), zero_mul]
    have e1 : h z = h (zw m m') * ValuationMonomial ξ m m' z := by
      conv_lhs => rw [ez]
      rw [iso u u' un un', M1]; ring
    rw [e1]
    by_cases hb : m ∈ IntegerBox S N ∧ m' ∈ IntegerBox S N
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single m']
      · intro k' _ hk
        rw [M0 m k' (fun e => hk (congrArg Prod.snd e)), mul_zero]
      · exact fun c => (c hb.2).elim
      · intro k _ hk
        exact Finset.sum_eq_zero fun k' _ => by rw [M0 k k' (fun e => hk (congrArg Prod.fst e)), mul_zero]
      · exact fun c => (c hb.1).elim
    · have h0 : h (zw m m') = 0 := by
        by_contra hne
        exact hb ⟨mem_integerBox_iff.2 fun w => (hN m m' hne w).1, mem_integerBox_iff.2 fun w => (hN m m' hne w).2⟩
      rw [h0, zero_mul]
      refine (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun k' hk' => ?_).symm
      by_cases e : (k, k') = (m, m')
      · have ek : k = m := congrArg Prod.fst e
        have ek' : k' = m' := congrArg Prod.snd e
        rw [ek, ek', h0, zero_mul]
      · rw [M0 k k' e, mul_zero]
  · push Not at hz0
    obtain ⟨w, i, e⟩ := hz0
    rw [hz z w i e]
    refine (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun k' hk' => ?_).symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w) ?_)
    have q0 : ∀ k : ℤ, (0 : ℝ) ≠ (SymplecticTransfer.qv w.1)⁻¹ ^ k := fun k => (zpow_pos (inv_pos.2 (qp _)) k).ne
    fin_cases i
    · have e' : z w 0 = 0 := e
      rw [shellCharacter_eq_zero_of_norm_ne (x := z w 0) (by rw [e', norm_zero]; exact q0 _), zero_mul]
    · have e' : z w 1 = 0 := e
      rw [shellCharacter_eq_zero_of_norm_ne (x := z w 1) (by rw [e', norm_zero]; exact q0 _), mul_zero]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
theorem tT_sc (t : IdeleGroup₃ L) (Ψ : V2 L → ℂ) (p : V2 L) : tT t Ψ p = Ψ (sc t t⁻¹ p) := by
  rw [tT, tr1_sc, tr2_sc, sc_sc, mul_one, one_mul]
def pw (S : Finset (Pl L)) (n : S → ℤ) : IdeleGroup₃ L := iS S fun w => SymplecticTransfer.unif w.1 ^ n w
theorem power_mem_aux (n : S → ℤ) : pw S n ∈ IdelesSupportedAt S := iS_mem _ _
theorem componentsAt_uniformizerPow (n : S → ℤ) (w : S) : ca S (pw S n) w = SymplecticTransfer.unif w.1 ^ n w := cu_iS_of_mem S _ w
theorem Mo_ac_eq_Mo_add (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (m m' : S → ℤ) (z : LocalPairsAtPlaces S) :
    ValuationMonomial ξ m m' (ac (ca S (pw S (-m'))) (ca S (pw S (-m'))⁻¹) z) = ValuationMonomial ξ (m + m') 0 z := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have e0 : ac (ca S (pw S (-m'))) (ca S (pw S (-m'))⁻¹) z w 0 = z w 0 * (SymplecticTransfer.unif w.1 ^ (-m' w)).val := by
    show z w 0 * (ca S (pw S (-m')) w).val = _
    rw [componentsAt_uniformizerPow]; rfl
  have e1 : ac (ca S (pw S (-m'))) (ca S (pw S (-m'))⁻¹) z w 1 = z w 1 * (SymplecticTransfer.unif w.1 ^ (m' w)).val := by
    show z w 1 * (ca S (pw S (-m'))⁻¹ w).val = _
    rw [componentsAt_inv, Pi.inv_apply, componentsAt_uniformizerPow, Pi.neg_apply, _root_.zpow_neg, inv_inv]
  rw [e0, e1, shellCharacter_mul_uniformizer_zpow, shellCharacter_mul_uniformizer_zpow]
  simp
def ValuationMonomialMul (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (m m' : S → ℤ) (Φ : V2 L → ℂ) : V2 L → ℂ := (fun p => ValuationMonomial ξ m m' (cS S p)) * Φ
theorem tT_MF_eq_MF_add (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (m m' : S → ℤ) {Φ : V2 L → ℂ} (hΦ : Away S Φ) :
    tT (pw S (-m')) (ValuationMonomialMul ξ m m' Φ) = ValuationMonomialMul ξ (m + m') 0 Φ := funext fun p => by
  rw [tT_sc]
  simp only [ValuationMonomialMul, Pi.mul_apply]
  rw [away_sc hΦ (power_mem_aux _) (inv_mem (power_mem_aux _)), cS_sc]
  have : (fun w : S => cu w.1 (pw S (-m'))⁻¹) = (ca S (pw S (-m')))⁻¹ := componentsAt_inv S _
  rw [this]
  exact congrArg (· * Φ p) (Mo_ac_eq_Mo_add ξ m m' _)
theorem isPairTestFunctionAtPlaces_valuationMonomial (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) (m m' : S → ℤ) : IsPairTestFunctionAtPlaces S fun p => ValuationMonomial ξ m m' (cS S p) :=
  ⟨ValuationMonomial ξ m m', LCC_Mo_of_ramified ξ hξ m m', fun p => rfl⟩
theorem schwartz_MF (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) (m m' : S → ℤ) {Φ : V2 L → ℂ} (hΦ : Away S Φ) : IsAdelicSchwartzBruhat (ValuationMonomialMul ξ m m' Φ) :=
  isAdelicSchwartzBruhat_mul_of_away (isPairTestFunctionAtPlaces_valuationMonomial ξ hξ m m') hΦ
theorem voronoiDefect_monomial_eq_mul (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (k k' : S → ℤ) {Φ : V2 L → ℂ} (hΦ : Away S Φ) :
    Lam C m (ValuationMonomialMul ξ k k' Φ) = mu C (pw S (-k')) * Lam C m (ValuationMonomialMul ξ (k + k') 0 Φ) := by
  rw [← tT_MF_eq_MF_add ξ k k' hΦ, lam_T, ← mul_assoc, mul_inv_cancel₀ (mu_ne _ _), one_mul]
def cf (h : LocalPairsAtPlaces S → ℂ) (C : UnitaryIdeleCharacterPair L) (N : ℕ) : (S → ℤ) →₀ ℂ :=
  ∑ k ∈ IntegerBox S N ×ˢ IntegerBox S N, Finsupp.single (k.1 + k.2) (h (zw k.1 k.2) * mu C (pw S (-k.2)))
theorem testFunction_mul_eq_sum_integerBox (h : LocalPairsAtPlaces S → ℂ) (C : UnitaryIdeleCharacterPair L) (N : ℕ) (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (Φ : V2 L → ℂ) :
    shellTestFunction S ξ (cf h C N) * Φ = ∑ k ∈ IntegerBox S N ×ˢ IntegerBox S N, (h (zw k.1 k.2) * mu C (pw S (-k.2))) • ValuationMonomialMul ξ (k.1 + k.2) 0 Φ := funext fun p => by
  have e : ∀ c : (S → ℤ) →₀ ℂ, (c.sum fun n a => a * ValuationMonomial ξ n 0 (cS S p)) =
      Finsupp.linearCombination ℂ (fun n => ValuationMonomial ξ n 0 (cS S p)) c := fun c => by
    rw [Finsupp.linearCombination_apply]; rfl
  rw [Pi.mul_apply, testFunction_eq_sum_valuationMonomial, e, cf, map_sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.linearCombination_single]
  simp only [ValuationMonomialMul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring
theorem loc_sc {Φ₀ : V2 L → ℂ} (hL : IsPairTestFunctionAtPlaces S Φ₀) (a b : IdeleGroup₃ L) : IsPairTestFunctionAtPlaces S fun p => Φ₀ (sc a b p) := by
  obtain ⟨g, hg, e⟩ := hL
  exact ⟨_, locallyConstantCompactSupport_comp_act hg (ca S a) (ca S b), fun p => (e _).trans (congrArg g (cS_sc S a b p))⟩
theorem lam_avg (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {Φ₀ Φ : V2 L → ℂ} (hL : IsPairTestFunctionAtPlaces S Φ₀) (h1 : P1 C S Φ₀) (hΦ : Away S Φ) (hP : PuI Φ)
    {a b : IdeleGroup₃ L} (ha : a ∈ IdelesSupportedAt S) (hb : b ∈ IdelesSupportedAt S) : Lam C m ((fun p => Φ₀ (sc a b p)) * Φ) = 0 := by
  have e : (fun p => Φ₀ (sc a b p)) * Φ = tT b⁻¹ (tr1 (a * b) (Φ₀ * Φ)) := funext fun p => by
    rw [tT_sc, tr1_sc, sc_sc, Pi.mul_apply, Pi.mul_apply, inv_inv, mul_one]
    have : b⁻¹ * (a * b) = a := by rw [mul_comm a b, inv_mul_cancel_left]
    rw [this, away_sc hΦ ha hb]
  rw [e, lam_T, (d0_iff C _).1 (h1 Φ hΦ hP (a * b)) m inferInstance, mul_zero]
theorem lam_mean (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {g : LocalPairsAtPlaces S → ℂ} {Φ₀ Φ : V2 L → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (e : ∀ p, Φ₀ p = g (cS S p))
    (h1 : P1 C S Φ₀) (hΦ : Away S Φ) (hP : PuI Φ) (χ : IdeleGroup₃ L →* ℂˣ) [Fintype (UnitGroupQuotient (Vst g χ))] :
    Lam C m ((fun p => hh g χ (cS S p)) * Φ) = 0 := by
  have hL : IsPairTestFunctionAtPlaces S Φ₀ := ⟨g, hg, e⟩
  have e1 : (fun p => hh g χ (cS S p)) * Φ = ∑ k ∈ (Finset.univ : Finset (UnitGroupQuotient (Vst g χ))) ×ˢ (Finset.univ : Finset (UnitGroupQuotient (Vst g χ))),
      ((χ (rp _ k.1).1 : ℂ) * (χ (rp _ k.2).1 : ℂ)) • ((fun p => Φ₀ (sc (rp _ k.1).1 (rp _ k.2).1 p)) * Φ) := funext fun p => by
    rw [Finset.sum_apply, Finset.sum_product, Pi.mul_apply]
    simp only [hh, sQ, gE, Finset.sum_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [e, cS_sc, mul_assoc]; rfl
  have sc' := fun k : UnitGroupQuotient (Vst g χ) × UnitGroupQuotient (Vst g χ) => isAdelicSchwartzBruhat_mul_of_away (loc_sc hL (rp _ k.1).1 (rp _ k.2).1) hΦ
  rw [e1, (lam_sum ws C m _ _ _ fun k _ => sc' k).2]
  exact Finset.sum_eq_zero fun k _ => by
    rw [lam_avg C m hL h1 hΦ hP (rp _ k.1).2 (rp _ k.2).2, mul_zero]
theorem p0_phi (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) {g : LocalPairsAtPlaces S → ℂ} {Φ₀ : V2 L → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (e : ∀ p, Φ₀ p = g (cS S p)) (h1 : P1 C S Φ₀)
    (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) [Fintype (UnitGroupQuotient (Vst g (xH S ξ)))] {N : ℕ}
    (hN : ∀ m m' : S → ℤ, hh g (xH S ξ) (zw m m') ≠ 0 → ∀ w, |m w| ≤ N ∧ |m' w| ≤ N) :
    P0 C S (shellTestFunction S ξ (cf (hh g (xH S ξ)) C N)) := by
  intro Φ hΦ hP
  rw [d0_iff]
  intro m hm
  have A := lam_mean ws C m hg e h1 hΦ hP (xH S ξ)
  have B : (fun p => hh g (xH S ξ) (cS S p)) * Φ = ∑ k ∈ IntegerBox S N ×ˢ IntegerBox S N, hh g (xH S ξ) (zw k.1 k.2) • ValuationMonomialMul ξ k.1 k.2 Φ := funext fun p => by
    rw [Pi.mul_apply, exp_of ξ (fun u u' a b z => hh_ac_eq_prod_mul ξ u u' a b z) (fun z w i hz => unitAverage_eq_zero_of_ramified ξ hξ z w i hz) hN (cS S p),
      Finset.sum_apply, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ValuationMonomialMul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [B, (lam_sum ws C m _ _ _ fun k _ => schwartz_MF ξ hξ k.1 k.2 hΦ).2] at A
  rw [testFunction_mul_eq_sum_integerBox, (lam_sum ws C m _ _ _ fun k _ => schwartz_MF ξ hξ _ _ hΦ).2, ← A]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [voronoiDefect_monomial_eq_mul C m ξ k.1 k.2 hΦ]
  ring
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
def pG (n : S → ℤ) : IdelesSupportedAt S := ⟨pw S n, power_mem_aux n⟩
theorem pG_add_eq_mul (a b : S → ℤ) : pG (a + b) = pG a * pG b := Subtype.ext (by
  show iS S _ = iS S _ * iS S _
  rw [← iS_mul]; congr 1; funext w
  simp [_root_.zpow_add])
theorem cu_pG_eq_unif_zpow (n : S → ℤ) (w : S) : cu w.1 (pG n).1 = SymplecticTransfer.unif w.1 ^ n w := cu_iS_of_mem S _ w
def idelePairComponents (x y : IdeleGroup₃ L) : LocalPairsAtPlaces S := fun w => ![(cu w.1 x).val, (cu w.1 y).val]
theorem cS_mk (x y : IdeleGroup₃ L) : cS S (![ideleToAdele x, ideleToAdele y] : V2 L) = idelePairComponents x y := by
  funext w i; fin_cases i <;> rfl
theorem act_componentPair_eq_componentPair_mul (a b x y : IdeleGroup₃ L) : ac (ca S a) (ca S b) (idelePairComponents x y) = idelePairComponents (x * a) (y * b) := by
  funext w i
  fin_cases i
  · show (cu w.1 x).val * (cu w.1 a).val = (cu w.1 (x * a)).val
    rw [ideleComponent_mul, Units.val_mul]
  · show (cu w.1 y).val * (cu w.1 b).val = (cu w.1 (y * b)).val
    rw [ideleComponent_mul, Units.val_mul]
theorem characters_eq_one_of_mem_UG (C : UnitaryIdeleCharacterPair L) {v : IdelesSupportedAt S} (hv : v ∈ SIdeleUnitSubgroup S) : C.χ₁ v.1 = 1 ∧ C.χ₂ v.1 = 1 := by
  have e : v.1 = iS S (ca S v.1) := (ofComponents_ideleComponent_eq v.2).symm
  have n : ∀ w : S, ‖(ca S v.1 w).val‖ = 1 := fun w => hv w.1 w.2
  rw [e]
  exact ⟨map_prod C.χ₁ _ _ |>.trans (Finset.prod_eq_one fun w _ => (C.unr w.1 _ (n w)).1),
    map_prod C.χ₂ _ _ |>.trans (Finset.prod_eq_one fun w _ => (C.unr w.1 _ (n w)).2)⟩
theorem mu_eq_one_of_mem_unitGroup (C : UnitaryIdeleCharacterPair L) {v : IdelesSupportedAt S} (hv : v ∈ SIdeleUnitSubgroup S) : mu C v.1 = 1 := by
  simp [mu, (characters_eq_one_of_mem_UG C hv).1, (characters_eq_one_of_mem_UG C hv).2]
theorem mem_unitGroup_iff_norm_eq_one {t : IdelesSupportedAt S} : t ∈ SIdeleUnitSubgroup S ↔ ∀ w : S, ‖(cu w.1 t.1).val‖ = 1 :=
  ⟨fun h w => h w.1 w.2, fun h w hw => h ⟨w, hw⟩⟩
theorem val_dec (t : IdelesSupportedAt S) : ∃ n : S → ℤ, (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S := by
  choose n hn using fun w : S => exists_val (Units.ne_zero (cu w.1 t.1))
  refine ⟨n, mem_unitGroup_iff_norm_eq_one.2 fun w => ?_⟩
  rw [Subgroup.coe_mul, ideleComponent_mul, Subgroup.coe_inv, ideleComponent_inv, cu_pG_eq_unif_zpow, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_ϖ, hn]
  exact inv_mul_cancel₀ (zpow_pos (inv_pos.2 (qp _)) _).ne'
theorem eq_zero_of_pG_mem_UG {n : S → ℤ} (h : pG n ∈ SIdeleUnitSubgroup S) : n = 0 := funext fun w => by
  have := mem_unitGroup_iff_norm_eq_one.1 h w
  rw [cu_pG_eq_unif_zpow, norm_ϖ] at this
  exact inv_residueCard_zpow_injective w.1 (by rw [this]; simp)
theorem norm_of_dec {n : S → ℤ} {t : IdelesSupportedAt S} (h : (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S) (w : S) : ‖(cu w.1 t.1).val‖ = (SymplecticTransfer.qv w.1)⁻¹ ^ n w := by
  have := mem_unitGroup_iff_norm_eq_one.1 h w
  rw [Subgroup.coe_mul, ideleComponent_mul, Subgroup.coe_inv, ideleComponent_inv, cu_pG_eq_unif_zpow, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_ϖ] at this
  have q := (zpow_pos (inv_pos.2 (qp w.1)) (n w)).ne'
  exact ((inv_mul_eq_one₀ q).1 this).symm
theorem rep_inj {V : Subgroup (IdelesSupportedAt S)} (hV : V ≤ SIdeleUnitSubgroup S) {n n' : S → ℤ} {q q' : UnitGroupQuotient V}
    (h : (pG n * rp V q)⁻¹ * (pG n' * rp V q') ∈ V) : n = n' ∧ q = q' := by
  have h1 := hV h
  have e : pG (n' + -n) = ((pG n * rp V q)⁻¹ * (pG n' * rp V q')) * ((rp V q') ⁻¹ * rp V q) := by
    have : pG (-n) = (pG n)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pG_add_eq_mul, neg_add_cancel]
      have i1 : iS S (1 : PS S) = 1 := by
        have := iS_mul S (1 : PS S) 1
        rw [mul_one] at this
        exact left_eq_mul.1 this
      exact Subtype.ext (by
        show iS S _ = 1
        rw [← i1]; congr 1)
    rw [pG_add_eq_mul, this]
    generalize pG n = a
    generalize pG n' = b
    generalize rp V q = c
    generalize rp V q' = d
    calc b * a⁻¹ = (a * c)⁻¹ * (b * c) := by
          rw [mul_comm b a⁻¹, _root_.mul_inv_rev, mul_comm b c, mul_comm c⁻¹ a⁻¹]; group
      _ = (a * c)⁻¹ * (b * d) * (d⁻¹ * c) := by group
  have h2 : pG (n' + -n) ∈ SIdeleUnitSubgroup S := by
    rw [e]; exact (SIdeleUnitSubgroup S).mul_mem h1 ((SIdeleUnitSubgroup S).mul_mem ((SIdeleUnitSubgroup S).inv_mem (cosetRepresentative_mem_unitGroup V q')) (cosetRepresentative_mem_unitGroup V q))
  have h3 : n = n' := by
    have := eq_zero_of_pG_mem_UG h2
    exact (add_neg_eq_zero.1 this).symm
  subst h3
  refine ⟨rfl, eq_of_inv_mul_cosetRepresentative_mem V ?_⟩
  have e2 : (rp V q)⁻¹ * rp V q' = (pG n * rp V q)⁻¹ * (pG n * rp V q') := by group
  rw [e2]; exact h
theorem V_ac {g : LocalPairsAtPlaces S → ℂ} {χ} {v v' : IdelesSupportedAt S} (hv : v ∈ Vst g χ) (hv' : v' ∈ Vst g χ) (z : LocalPairsAtPlaces S) :
    g (ac (ca S v.1) (ca S v'.1) z) = g z := by
  have := hv.2.1 (ac 1 (ca S v'.1) z)
  rw [ac_ac, one_mul, mul_one] at this
  rw [this, hv'.2.2.1]
section
variable {g : LocalPairsAtPlaces S → ℂ} {χ : IdeleGroup₃ L →* ℂˣ} {Φ₀ : V2 L → ℂ}
theorem WL_mul_of_mem_Vst (C : UnitaryIdeleCharacterPair L) (m : Measure (IdelesSupportedAt S)) (e : ∀ p, Φ₀ p = g (cS S p)) (a : IdeleGroup₃ L) {v : IdelesSupportedAt S} (hv : v ∈ Vst g χ) :
    WL C S m Φ₀ (a * v.1) = WL C S m Φ₀ a := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [e, cS_mk]
  congr 1
  have := hv.2.1 (idelePairComponents (a * t.1) t.1⁻¹)
  rw [← this]
  show g (idelePairComponents _ _) = g (ac _ 1 _)
  have e1 : (1 : PS S) = ca S (1 : IdeleGroup₃ L) := (componentsAt_one S).symm
  rw [e1, act_componentPair_eq_componentPair_mul, mul_one]
  congr 2
  ac_rfl
theorem localWhittaker_eq_sum_cosets (C : UnitaryIdeleCharacterPair L) (m : Measure (IdelesSupportedAt S)) [m.IsHaarMeasure] (e : ∀ p, Φ₀ p = g (cS S p)) (hO : IsOpen (Vst g χ : Set (IdelesSupportedAt S)))
    [Fintype (UnitGroupQuotient (Vst g χ))] (a : IdeleGroup₃ L) (B : Finset (S → ℤ))
    (hB : ∀ n (t : IdelesSupportedAt S), (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S → g (idelePairComponents (a * t.1) t.1⁻¹) ≠ 0 → n ∈ B) :
    WL C S m Φ₀ a = ((m (Vst g χ)).toReal : ℂ) * ∑ n ∈ B, ∑ q : UnitGroupQuotient (Vst g χ),
      g (idelePairComponents (a * (pG n * rp _ q).1) (pG n * rp _ q).1⁻¹) * mu C (pw S n) := by
  have hle := Vst_le g χ
  have hfin : m (Vst g χ) ≠ ⊤ := ((measure_mono hle).trans_lt (isCompact_sIdeleUnits S).measure_lt_top).ne
  have := int_fin m (Vst g χ) hO hfin (B ×ˢ (Finset.univ : Finset (UnitGroupQuotient (Vst g χ)))) (fun k => pG k.1 * rp _ k.2)
    (fun i _ j _ h => Prod.ext (rep_inj hle h).1 (rep_inj hle h).2)
    (fun t => Φ₀ ![ideleToAdele (a * t.1), ideleToAdele t.1⁻¹] * (C.χ₁ t.1 / C.χ₂ t.1 : ℂ)) (fun t v hv => by
      simp only [e, cS_mk]
      have hm : (C.χ₁ (t * v).1 / C.χ₂ (t * v).1 : ℂ) = (C.χ₁ t.1 / C.χ₂ t.1 : ℂ) := by
        have := mu_mul C t.1 v.1
        rw [mu_eq_one_of_mem_unitGroup C (hle hv), mul_one] at this
        exact this
      rw [hm]
      congr 1
      have := V_ac hv ((Vst g χ).inv_mem hv) (idelePairComponents (a * t.1) t.1⁻¹)
      rw [Subgroup.coe_inv, act_componentPair_eq_componentPair_mul] at this
      rw [← this, Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc, mul_comm v.1⁻¹]) (fun t ht => by
      obtain ⟨n, hn⟩ := val_dec t
      have h0 : g (idelePairComponents (a * t.1) t.1⁻¹) ≠ 0 := fun c => ht (by simp only [e, cS_mk, c, zero_mul])
      obtain ⟨q, hq⟩ := exists_cosetRepresentative_inv_mul_mem _ hle hn
      refine ⟨(n, q), Finset.mem_product.2 ⟨hB n t hn h0, Finset.mem_univ _⟩, ?_⟩
      have e2 : (pG n * rp _ q)⁻¹ * t = (rp _ q)⁻¹ * ((pG n)⁻¹ * t) := by group
      rw [e2]; exact hq)
  show ∫ t : IdelesSupportedAt S, Φ₀ ![ideleToAdele (a * t.1), ideleToAdele t.1⁻¹] * (C.χ₁ t.1 / C.χ₂ t.1 : ℂ) ∂m = _
  rw [this, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [e, cS_mk]
  congr 1
  have := mu_mul C (pG n).1 (rp _ q).1
  rw [mu_eq_one_of_mem_unitGroup C (cosetRepresentative_mem_unitGroup _ q), mul_one] at this
  exact this
end
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
section
variable {g : LocalPairsAtPlaces S → ℂ} {χ : IdeleGroup₃ L →* ℂˣ} {Φ₀ : V2 L → ℂ}
theorem swap_eq [Fintype (UnitGroupQuotient (Vst g χ))] (z : LocalPairsAtPlaces S) :
    ∑ p : UnitGroupQuotient (Vst g χ), ∑ q : UnitGroupQuotient (Vst g χ), (χ (rp _ p).1 : ℂ) * g (ac (ca S (rp _ p * rp _ q).1) (ca S (rp _ q).1⁻¹) z) = hh g χ z := by
  rw [Finset.sum_comm]
  have hD : ∀ x, ∀ v ∈ Vst g χ, sQ (Vst g χ) (fun p => gE g χ z p (x * v)) = sQ (Vst g χ) fun p => gE g χ z p x := fun x v hv => by
    simp only [sQ]
    exact Finset.sum_congr rfl fun q _ => gE_r z _ x hv
  have e1 : hh g χ z = sQ (Vst g χ) fun y => sQ (Vst g χ) fun p => gE g χ z p y⁻¹ := by
    rw [sQ_inv (Vst g χ) (F := fun y => sQ (Vst g χ) fun p => gE g χ z p y) hD]
    simp only [hh, sQ]
    exact Finset.sum_comm
  rw [e1]
  refine Finset.sum_congr rfl fun q _ => ?_
  have := sQ_shift (Vst g χ) (F := fun p => gE g χ z p (rp _ q)⁻¹) (fun x v hv => gE_l z _ x hv) ⟨rp _ q, cosetRepresentative_mem_unitGroup _ q⟩
  show _ = sQ (Vst g χ) fun p => gE g χ z p (rp _ q)⁻¹
  rw [← this]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [gE, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have := chi_ne χ (rp _ q).1
  field_simp
theorem nz_form (C : UnitaryIdeleCharacterPair L) (m : Measure (IdelesSupportedAt S)) [m.IsHaarMeasure] (e : ∀ p, Φ₀ p = g (cS S p)) (hO : IsOpen (Vst g χ : Set (IdelesSupportedAt S)))
    [Fintype (UnitGroupQuotient (Vst g χ))] (a₀ : IdeleGroup₃ L) (B : Finset (S → ℤ))
    (hB : ∀ n (t p : IdelesSupportedAt S), p ∈ SIdeleUnitSubgroup S → (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S → g (idelePairComponents (a₀ * p.1 * t.1) t.1⁻¹) ≠ 0 → n ∈ B) :
    ∫ u in SIdeleUnits S, WL C S m Φ₀ (a₀ * u.1) * (χ u.1 : ℂ) ∂m = ((m (Vst g χ)).toReal : ℂ) * ((m (Vst g χ)).toReal : ℂ) *
      ∑ n ∈ B, mu C (pw S n) * hh g χ (idelePairComponents (a₀ * pw S n) (pw S n)⁻¹) := by
  have hle := Vst_le g χ
  have hfin : m (Vst g χ) ≠ ⊤ := ((measure_mono hle).trans_lt (isCompact_sIdeleUnits S).measure_lt_top).ne
  set F : IdelesSupportedAt S → ℂ := fun u => WL C S m Φ₀ (a₀ * u.1) * (χ u.1 : ℂ) with hF
  have Finv : ∀ x, ∀ v ∈ Vst g χ, F (x * v) = F x := fun x v hv => by
    simp only [hF, Subgroup.coe_mul, map_mul, hv.2.2.2, mul_one, ← mul_assoc]
    rw [WL_mul_of_mem_Vst C m e _ hv]
  have I1 := int_fin m (Vst g χ) hO hfin (Finset.univ : Finset (UnitGroupQuotient (Vst g χ))) (rp _) (fun i _ j _ h => eq_of_inv_mul_cosetRepresentative_mem _ h)
    ((SIdeleUnits S).indicator F) (fun x v hv => by
      have hm : x * v ∈ SIdeleUnits S ↔ x ∈ SIdeleUnits S := (SIdeleUnitSubgroup S).mul_mem_cancel_right (hle hv)
      by_cases hx : x ∈ SIdeleUnits S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.2 hx), Finv x v hv]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun c => hx (hm.1 c))]) (fun x hx => by
      have hxm : x ∈ SIdeleUnitSubgroup S := by
        by_contra c
        exact hx (Set.indicator_of_notMem c _)
      obtain ⟨q, hq⟩ := exists_cosetRepresentative_inv_mul_mem _ hle hxm
      exact ⟨q, Finset.mem_univ _, hq⟩)
  rw [← integral_indicator (isOpen_sIdeleUnits S).measurableSet, I1]
  have I2 : ∀ p : UnitGroupQuotient (Vst g χ), (SIdeleUnits S).indicator F (rp _ p) = ((m (Vst g χ)).toReal : ℂ) * ∑ n ∈ B,
      (mu C (pw S n) * ∑ q : UnitGroupQuotient (Vst g χ), (χ (rp _ p).1 : ℂ) * g (ac (ca S (rp _ p * rp _ q).1) (ca S (rp _ q).1⁻¹) (idelePairComponents (a₀ * pw S n) (pw S n)⁻¹))) := fun p => by
    rw [Set.indicator_of_mem (show rp _ p ∈ SIdeleUnits S from cosetRepresentative_mem_unitGroup _ p)]
    simp only [hF]
    rw [localWhittaker_eq_sum_cosets C m e hO (a₀ * (rp _ p).1) B (fun n t h h' => hB n t (rp _ p) (cosetRepresentative_mem_unitGroup _ p) h h'), mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [act_componentPair_eq_componentPair_mul]
    have e1 : a₀ * (rp _ p).1 * (pG n * rp _ q).1 = a₀ * pw S n * (rp _ p * rp _ q).1 := by
      simp only [Subgroup.coe_mul]
      show a₀ * (rp _ p).1 * (pw S n * (rp _ q).1) = a₀ * pw S n * ((rp _ p).1 * (rp _ q).1)
      ac_rfl
    have e2 : (pG n * rp _ q).1⁻¹ = (pw S n)⁻¹ * (rp _ q).1⁻¹ := by
      simp only [Subgroup.coe_mul]
      show (pw S n * (rp _ q).1)⁻¹ = _
      rw [mul_inv]
    rw [e1, e2]; ring
  simp only [I2]
  rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← swap_eq, Finset.mul_sum]
end
theorem supp_bd {g : LocalPairsAtPlaces S → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (a₀ : IdeleGroup₃ L) : ∃ N : ℕ, ∀ n (t p : IdelesSupportedAt S), p ∈ SIdeleUnitSubgroup S → (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S →
    g (idelePairComponents (a₀ * p.1 * t.1) t.1⁻¹) ≠ 0 → ∀ w, |n w| ≤ N := by
  obtain ⟨R, hR⟩ := bdd_g hg
  choose N₁ h₁ using fun w : S => int_bd (SymplecticTransfer.one_lt_residueCard₇ w.1) R
  choose N₂ h₂ using fun w : S => int_bd (SymplecticTransfer.one_lt_residueCard₇ w.1) (R / ‖(cu w.1 a₀).val‖)
  refine ⟨∑ w, (N₁ w + N₂ w), fun n t p hp ht hne w => ?_⟩
  have bN : (N₁ w + N₂ w : ℕ) ≤ ∑ w, (N₁ w + N₂ w) := Finset.single_le_sum (f := fun w => N₁ w + N₂ w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  have bN' : ((N₁ w : ℤ) + N₂ w) ≤ ((∑ w, (N₁ w + N₂ w) : ℕ) : ℤ) := by exact_mod_cast bN
  have hz := hR _ hne w
  have nt := norm_of_dec ht w
  have np : ‖(cu w.1 p.1).val‖ = 1 := mem_unitGroup_iff_norm_eq_one.1 hp w
  have q0 := SymplecticTransfer.residueCard_pos₃ w.1
  have a0 : 0 < ‖(cu w.1 a₀).val‖ := norm_pos_iff.2 (Units.ne_zero _)
  have b1 : SymplecticTransfer.qv w.1 ^ n w ≤ R := by
    have := (norm_le_pi_norm _ (1 : Fin 2)).trans hz
    have e : idelePairComponents (S := S) (a₀ * p.1 * t.1) t.1⁻¹ w 1 = (cu w.1 t.1⁻¹).val := rfl
    rw [e, ideleComponent_inv, Units.val_inv_eq_inv_val, norm_inv, nt, _root_.inv_zpow', _root_.zpow_neg, inv_inv] at this
    exact this
  have b2 : SymplecticTransfer.qv w.1 ^ (-n w) ≤ R / ‖(cu w.1 a₀).val‖ := by
    have := (norm_le_pi_norm _ (0 : Fin 2)).trans hz
    have e : idelePairComponents (S := S) (a₀ * p.1 * t.1) t.1⁻¹ w 0 = (cu w.1 (a₀ * p.1 * t.1)).val := rfl
    rw [e, ideleComponent_mul, ideleComponent_mul, Units.val_mul, Units.val_mul, norm_mul, norm_mul, np, nt, mul_one, _root_.inv_zpow'] at this
    rw [le_div_iff₀ a0, mul_comm]
    exact this
  have c1 := h₁ w _ b1
  have c2 := h₂ w _ b2
  rw [abs_le]
  constructor <;> omega
theorem uniformizerPair_eq_componentPair (k k' : S → ℤ) : zw k k' = idelePairComponents (pw S k) (pw S k') := by
  funext w i
  fin_cases i
  · show (SymplecticTransfer.unif w.1 ^ k w).val = (cu w.1 (pw S k)).val
    rw [show cu w.1 (pw S k) = _ from componentsAt_uniformizerPow k w]
  · show (SymplecticTransfer.unif w.1 ^ k' w).val = (cu w.1 (pw S k')).val
    rw [show cu w.1 (pw S k') = _ from componentsAt_uniformizerPow k' w]
theorem coeff_eq_sum_integerBox (h : LocalPairsAtPlaces S → ℂ) (C : UnitaryIdeleCharacterPair L) (N : ℕ) (hN : ∀ m m' : S → ℤ, h (zw m m') ≠ 0 → ∀ w, |m w| ≤ N ∧ |m' w| ≤ N) (n₀ : S → ℤ) :
    cf h C N n₀ = ∑ n ∈ IntegerBox S N, mu C (pw S n) * h (zw (n₀ + n) (-n)) := by
  have e : ∀ k' ∈ IntegerBox S N, ∑ k ∈ IntegerBox S N, (if k + k' = n₀ then h (zw k k') * mu C (pw S (-k')) else 0) =
      h (zw (n₀ - k') k') * mu C (pw S (-k')) := fun k' hk' => by
    by_cases hb : n₀ - k' ∈ IntegerBox S N
    · rw [Finset.sum_eq_single (n₀ - k')]
      · simp
      · intro b _ hb'
        rw [if_neg fun c => hb' (by rw [← c]; simp)]
      · exact fun c => (c hb).elim
    · have h0 : h (zw (n₀ - k') k') = 0 := by
        by_contra c
        exact hb (mem_integerBox_iff.2 fun w => (hN _ _ c w).1)
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg fun c => hb (by rw [← c]; simpa using hk)]
  simp only [cf, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_product_right]
  rw [Finset.sum_congr rfl e]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun k hk => ?_) (fun k hk => ?_) (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k _ => ?_)
  · exact mem_integerBox_iff.2 fun w => by simpa using mem_integerBox_iff.1 hk w
  · exact mem_integerBox_iff.2 fun w => by simpa using mem_integerBox_iff.1 hk w
  · rw [neg_neg, sub_eq_add_neg, mul_comm]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
theorem pG_neg_eq_inv (n : S → ℤ) : pG (-n) = (pG n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pG_add_eq_mul, neg_add_cancel]
  have i1 : iS S (1 : PS S) = 1 := by
    have := iS_mul S (1 : PS S) 1
    rw [mul_one] at this
    exact left_eq_mul.1 this
  exact Subtype.ext (by
    show iS S _ = 1
    rw [← i1]; congr 1)
theorem uniformizerPow_add₅ (a b : S → ℤ) : pw S (a + b) = pw S a * pw S b := congrArg Subtype.val (pG_add_eq_mul a b)
theorem uniformizerPow_neg (a : S → ℤ) : pw S (-a) = (pw S a)⁻¹ := congrArg Subtype.val (pG_neg_eq_inv a)
theorem loc_phi (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hξ : ∀ w ∈ S, Ram (ξ w)) (c : (S → ℤ) →₀ ℂ) : IsPairTestFunctionAtPlaces S (shellTestFunction S ξ c) :=
  ⟨fun z => c.sum fun n a => a * ValuationMonomial ξ n 0 z, locallyConstantCompactSupport_sum c.support _ fun n _ => LCC_const_mul _ (LCC_Mo_of_ramified ξ hξ _ _), fun p => testFunction_eq_sum_valuationMonomial ξ c p⟩
theorem prj (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) {Φ₀ : V2 L → ℂ} (a₀ : IdelesSupportedAt S) (ξ : ∀ w : Pl L, (Fv L w)ˣ →* ℂˣ) (hL : IsPairTestFunctionAtPlaces S Φ₀) (h0 : P0 C S Φ₀)
    (hξ : ∀ w ∈ S, Ram (ξ w)) (hz : NzM C S Φ₀ a₀ (fun u => ∏ w ∈ S, ((ξ w (cu w u))⁻¹ : ℂˣ))) : ∃ c ≠ 0, P1 C S (shellTestFunction S ξ c) := by
  obtain ⟨g, hg, e⟩ := id hL
  have e' : ∀ p, Φ₀ p = g (cS S p) := e
  have h1 := p1_of ws hL h0
  have hχ : ∃ ε > 0, ∀ a : IdelesSupportedAt S, (∀ w : S, ‖(cu w.1 a.1).val - 1‖ < ε) → xH S ξ a.1 = 1 := by
    choose δ d0 d1 hd using fun w : S => ker_open w.1 (ξ w.1) (hξ _ w.2).1 (hξ _ w.2).2.1
    obtain ⟨ε, e0, he⟩ := fin_min δ d0
    refine ⟨ε, e0, fun a ha => ?_⟩
    show ∏ w ∈ S, (ξ w (cu w a.1))⁻¹ = 1
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_eq_one fun w _ => by rw [hd w _ ((ha w).trans_le (he w)), inv_one]
  have hO := Vst_open hg hχ
  haveI := fin_Q _ hO
  letI := Fintype.ofFinite (UnitGroupQuotient (Vst g (xH S ξ)))
  obtain ⟨N₁, h₁⟩ := box_of (LCC_hh_of_LCC hg (xH S ξ)) (fun z w i hz => unitAverage_eq_zero_of_ramified ξ hξ z w i hz)
  obtain ⟨N₂, h₂⟩ := supp_bd hg a₀.1
  have hN : ∀ m m' : S → ℤ, hh g (xH S ξ) (zw m m') ≠ 0 → ∀ w, |m w| ≤ (N₁ + N₂ : ℕ) ∧ |m' w| ≤ (N₁ + N₂ : ℕ) := fun m m' h w => by
    obtain ⟨a, b⟩ := h₁ m m' h w
    push_cast
    constructor <;> omega
  have hB : ∀ n (t p : IdelesSupportedAt S), p ∈ SIdeleUnitSubgroup S → (pG n)⁻¹ * t ∈ SIdeleUnitSubgroup S → g (idelePairComponents (a₀.1 * p.1 * t.1) t.1⁻¹) ≠ 0 → n ∈ IntegerBox S (N₁ + N₂) := fun n t p hp ht hne =>
    mem_integerBox_iff.2 fun w => by
      have := h₂ n t p hp ht hne w
      push_cast
      omega
  refine ⟨cf (hh g (xH S ξ)) C (N₁ + N₂), fun c => ?_, p1_of ws (loc_phi ξ hξ _) (p0_phi ws C hg e' h1 ξ hξ hN)⟩
  let m : Measure (IdelesSupportedAt S) := Measure.haar
  have nz := hz m inferInstance
  have ex : ∀ u : IdeleGroup₃ L, (xH S ξ u : ℂ) = ∏ w ∈ S, (((ξ w (cu w u))⁻¹ : ℂˣ) : ℂ) := fun u => Units.coe_prod _ _
  have nz' : ∫ u in SIdeleUnits S, WL C S m Φ₀ (a₀.1 * u.1) * (xH S ξ u.1 : ℂ) ∂m ≠ 0 := by
    simp only [ex]; exact nz
  rw [nz_form C m e' hO a₀.1 _ hB] at nz'
  obtain ⟨n₀, hn₀⟩ := val_dec a₀
  set u : SIdeleUnitSubgroup S := ⟨(pG n₀)⁻¹ * a₀, hn₀⟩ with hu
  have ea : a₀.1 = pw S n₀ * u.1.1 := by
    have : a₀ = pG n₀ * u.1 := by simp [hu]
    exact congrArg Subtype.val this
  have hzn : ∀ n, hh g (xH S ξ) (idelePairComponents (a₀.1 * pw S n) (pw S n)⁻¹) = (xH S ξ u.1.1 : ℂ)⁻¹ * hh g (xH S ξ) (zw (n₀ + n) (-n)) := fun n => by
    have e1 : idelePairComponents (S := S) (a₀.1 * pw S n) (pw S n)⁻¹ = ac (ca S u.1.1) (ca S ((1 : SIdeleUnitSubgroup S).1.1)) (zw (n₀ + n) (-n)) := by
      rw [uniformizerPair_eq_componentPair, act_componentPair_eq_componentPair_mul, uniformizerPow_add₅, uniformizerPow_neg, ea]
      congr 1
      · show _ = pw S n₀ * pw S n * u.1.1
        ac_rfl
      · show _ = (pw S n)⁻¹ * 1
        rw [mul_one]
    rw [e1, unitAverage_act_eq_inv_mul]
    simp
  apply nz'
  have hs : ∑ n ∈ IntegerBox S (N₁ + N₂), mu C (pw S n) * hh g (xH S ξ) (idelePairComponents (a₀.1 * pw S n) (pw S n)⁻¹) = 0 := by
    have := coeff_eq_sum_integerBox _ C _ hN n₀
    rw [c, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [hzn]
    have e2 : ∀ n, mu C (pw S n) * ((xH S ξ u.1.1 : ℂ)⁻¹ * hh g (xH S ξ) (zw (n₀ + n) (-n))) =
        (xH S ξ u.1.1 : ℂ)⁻¹ * (mu C (pw S n) * hh g (xH S ξ) (zw (n₀ + n) (-n))) := fun n => by ring
    simp only [e2]
    rw [← Finset.mul_sum, ← this, mul_zero]
  rw [hs, mul_zero]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

open scoped NNReal
variable {S : Finset (Pl L)}
def IdelesTrivialAt (S : Finset (Pl L)) : Subgroup (IdeleGroup₃ L) where
  carrier := {x | ∀ w ∈ S, cu w x = 1}
  mul_mem' {a b} h h' := fun w hw => by rw [ideleComponent_mul, h w hw, h' w hw, one_mul]
  one_mem' := fun w _ => ideleComponent_one w
  inv_mem' {a} h := fun w hw => by rw [ideleComponent_inv, h w hw, inv_one]
theorem isClosed_JS (S : Finset (Pl L)) : IsClosed ((IdelesTrivialAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) := by
  have e : ((IdelesTrivialAt S : Subgroup (IdeleGroup₃ L)) : Set (IdeleGroup₃ L)) = ⋂ w : S, {x | cu w.1 x = 1} := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h w => h w.1 w.2, fun h w hw => h ⟨w, hw⟩⟩
  rw [e]
  exact isClosed_iInter fun w => isClosed_eq (continuous_ideleComponent₃ w.1) continuous_const
instance LocallyCompactSpace_idelesTrivialAt (S : Finset (Pl L)) : LocallyCompactSpace (IdelesTrivialAt S) :=
  (isClosed_JS S).isClosedEmbedding_subtypeVal.locallyCompactSpace
def sP (S : Finset (Pl L)) (x : IdeleGroup₃ L) : IdeleGroup₃ L := iS S (ca S x)
theorem continuous_sPart (S : Finset (Pl L)) : Continuous (sP S : IdeleGroup₃ L → IdeleGroup₃ L) :=
  continuous_finsetProd _ fun w _ => (continuous_localIdeleInclusion w.1).comp (continuous_ideleComponent₃ w.1)
theorem sP_mem_IS (x : IdeleGroup₃ L) : sP S x ∈ IdelesSupportedAt S := iS_mem _ _
theorem ca_sP_eq_ca (x : IdeleGroup₃ L) : ca S (sP S x) = ca S x := ca_iS_eq_self _
theorem div_mem (x : IdeleGroup₃ L) : x * (sP S x)⁻¹ ∈ IdelesTrivialAt S := fun w hw => by
  have : cu w (sP S x) = cu w x := congrFun (ca_sP_eq_ca (S := S) x) ⟨w, hw⟩
  rw [ideleComponent_mul, ideleComponent_inv, this, mul_inv_cancel]
theorem sPart_mul_of_mem_idelesTrivialAt {a b : IdeleGroup₃ L} (ha : a ∈ IdelesSupportedAt S) (hb : b ∈ IdelesTrivialAt S) : sP S (a * b) = a := by
  have e : ca S (a * b) = ca S a := by
    rw [componentsAt_mul]
    have : ca S b = 1 := funext fun w => hb w.1 w.2
    rw [this, mul_one]
  rw [sP, e]
  exact ofComponents_ideleComponent_eq ha
def IdelePairSplitting (S : Finset (Pl L)) : ((IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S)) ≃* (IdeleGroup₃ L × IdeleGroup₃ L) where
  toFun z := (z.1.1.1 * z.2.1.1, z.1.2.1 * z.2.2.1)
  invFun x := ((⟨sP S x.1, sP_mem_IS _⟩, ⟨sP S x.2, sP_mem_IS _⟩), (⟨_, div_mem x.1⟩, ⟨_, div_mem x.2⟩))
  left_inv z := by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ := z
    have h1 := sPart_mul_of_mem_idelesTrivialAt a.2 b.2
    have h2 := sPart_mul_of_mem_idelesTrivialAt a'.2 b'.2
    refine Prod.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · show a.1 * b.1 * (sP S (a.1 * b.1))⁻¹ = b.1
      rw [h1, mul_comm a.1, mul_inv_cancel_right]
    · show a'.1 * b'.1 * (sP S (a'.1 * b'.1))⁻¹ = b'.1
      rw [h2, mul_comm a'.1, mul_inv_cancel_right]
  right_inv x := by
    refine Prod.ext ?_ ?_
    · show sP S x.1 * (x.1 * (sP S x.1)⁻¹) = x.1
      rw [mul_comm, inv_mul_cancel_right]
    · show sP S x.2 * (x.2 * (sP S x.2)⁻¹) = x.2
      rw [mul_comm, inv_mul_cancel_right]
  map_mul' z z' := by
    refine Prod.ext ?_ ?_
    · show z.1.1.1 * z'.1.1.1 * (z.2.1.1 * z'.2.1.1) = z.1.1.1 * z.2.1.1 * (z'.1.1.1 * z'.2.1.1)
      ac_rfl
    · show z.1.2.1 * z'.1.2.1 * (z.2.2.1 * z'.2.2.1) = z.1.2.1 * z.2.2.1 * (z'.1.2.1 * z'.2.2.1)
      ac_rfl
theorem continuous_idelePairMap : Continuous (IdelePairSplitting S : _ → IdeleGroup₃ L × IdeleGroup₃ L) := by
  have a1 : Continuous fun z : (IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S) => z.1.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have a2 : Continuous fun z : (IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S) => z.1.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have b1 : Continuous fun z : (IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S) => z.2.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have b2 : Continuous fun z : (IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S) => z.2.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (a1.mul b1).prodMk (a2.mul b2)
theorem continuous_Dm_symm : Continuous ((IdelePairSplitting S).symm : IdeleGroup₃ L × IdeleGroup₃ L → _) := by
  have c1 : Continuous fun x : IdeleGroup₃ L × IdeleGroup₃ L => sP S x.1 := (continuous_sPart S).comp continuous_fst
  have c2 : Continuous fun x : IdeleGroup₃ L × IdeleGroup₃ L => sP S x.2 := (continuous_sPart S).comp continuous_snd
  refine Continuous.prodMk (Continuous.prodMk (c1.subtype_mk _) (c2.subtype_mk _)) (Continuous.prodMk ?_ ?_)
  · exact (continuous_fst.mul c1.inv).subtype_mk _
  · exact (continuous_snd.mul c2.inv).subtype_mk _
def IdelePairSplitHomeomorph (S : Finset (Pl L)) : ((IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S)) ≃ₜ (IdeleGroup₃ L × IdeleGroup₃ L) :=
  { (IdelePairSplitting S).toEquiv with continuous_toFun := continuous_idelePairMap, continuous_invFun := continuous_Dm_symm }
instance mm1 (S : Finset (Pl L)) : MeasurableMul (IdelesSupportedAt S × IdelesSupportedAt S) :=
  ⟨fun c => (continuous_const.mul continuous_id).measurable, fun c => (continuous_id.mul continuous_const).measurable⟩
instance mm2 (S : Finset (Pl L)) : MeasurableMul (IdelesTrivialAt S × IdelesTrivialAt S) :=
  ⟨fun c => (continuous_const.mul continuous_id).measurable, fun c => (continuous_id.mul continuous_const).measurable⟩
instance mm3 (S : Finset (Pl L)) : MeasurableMul ((IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S)) :=
  ⟨fun c => (continuous_const.mul continuous_id).measurable, fun c => (continuous_id.mul continuous_const).measurable⟩
instance mm4 : MeasurableMul (IdeleGroup₃ L × IdeleGroup₃ L) :=
  ⟨fun c => (continuous_const.mul continuous_id).measurable, fun c => (continuous_id.mul continuous_const).measurable⟩
theorem fact (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (m₂ : Measure (IdelesSupportedAt S × IdelesSupportedAt S)) (m₃ : Measure (IdelesTrivialAt S × IdelesTrivialAt S)) [m₂.IsHaarMeasure] [m₃.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (f : IdeleGroup₃ L × IdeleGroup₃ L → ℂ) (F₁ : IdelesSupportedAt S × IdelesSupportedAt S → ℂ) (F₂ : IdelesTrivialAt S × IdelesTrivialAt S → ℂ),
      (∀ a a' b b', f (a.1 * b.1, a'.1 * b'.1) = F₁ (a, a') * F₂ (b, b')) →
      ∫ x, f x ∂m.prod m = (c : ℂ) * ((∫ z, F₁ z ∂m₂) * ∫ z, F₂ z ∂m₃) ∧
      (Integrable f (m.prod m) → Integrable (fun z : (IdelesSupportedAt S × IdelesSupportedAt S) × (IdelesTrivialAt S × IdelesTrivialAt S) => F₁ z.1 * F₂ z.2) (m₂.prod m₃)) := by
  haveI : SigmaFinite m₂ := inferInstance
  haveI : SigmaFinite m₃ := inferInstance
  haveI : SigmaFinite m := inferInstance
  haveI hM : (m₂.prod m₃).IsHaarMeasure := Measure.prod.instIsHaarMeasure m₂ m₃
  haveI hD : (Measure.map (IdelePairSplitting S) (m₂.prod m₃)).IsHaarMeasure := MulEquiv.isHaarMeasure_map _ (IdelePairSplitting S) continuous_idelePairMap continuous_Dm_symm
  haveI : (m.prod m).IsHaarMeasure := Measure.prod.instIsHaarMeasure m m
  have hE := (IdelePairSplitHomeomorph S).measurableEmbedding
  have eq := Measure.isMulLeftInvariant_eq_smul (m.prod m) (Measure.map (IdelePairSplitting S) (m₂.prod m₃))
  set c := Measure.haarScalarFactor (m.prod m) (Measure.map (IdelePairSplitting S) (m₂.prod m₃)) with hc
  have c0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  refine ⟨c, c0, fun f F₁ F₂ hf => ?_⟩
  have comp : ∀ z, f (IdelePairSplitHomeomorph S z) = F₁ z.1 * F₂ z.2 := fun z => hf z.1.1 z.1.2 z.2.1 z.2.2
  constructor
  · rw [eq, integral_smul_nnreal_measure]
    have : ∫ x, f x ∂Measure.map (IdelePairSplitting S) (m₂.prod m₃) = ∫ z, f (IdelePairSplitHomeomorph S z) ∂m₂.prod m₃ := hE.integral_map f
    rw [this]
    simp only [comp]
    rw [integral_prod_mul (fun z => F₁ z) (fun z => F₂ z)]
    rfl
  · intro hI
    rw [eq] at hI
    have h1 : Integrable f (Measure.map (IdelePairSplitting S) (m₂.prod m₃)) :=
      (integrable_smul_measure (c := (c : ENNReal)) (by simpa using c0) ENNReal.coe_ne_top).1 hI
    have h2 := (hE.integrable_map_iff (g := f) (μ := m₂.prod m₃)).1 h1
    refine h2.congr (.of_forall fun z => comp z)
theorem int_l {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X → ℂ} {h : Y → ℂ}
    (hI : Integrable (fun z : X × Y => f z.1 * h z.2) (μ.prod ν)) (hn : ν {y | h y ≠ 0} ≠ 0) : Integrable f μ := by
  have a := hI.prod_left_ae
  obtain ⟨y, hy, hy'⟩ : ∃ y, h y ≠ 0 ∧ Integrable (fun x => f x * h y) μ := by
    by_contra c
    push Not at c
    refine hn (measure_mono_null (t := {y | ¬ Integrable (fun x => f x * h y) μ}) (fun y hy => c y hy) a)
  have := hy'.mul_const (h y)⁻¹
  refine this.congr (.of_forall fun x => ?_)
  simp only []
  field_simp
theorem int_r {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X → ℂ} {h : Y → ℂ}
    (hI : Integrable (fun z : X × Y => f z.1 * h z.2) (μ.prod ν)) (hn : μ {y | f y ≠ 0} ≠ 0) : Integrable h ν := by
  have a := hI.prod_right_ae
  obtain ⟨x, hx, hx'⟩ : ∃ x, f x ≠ 0 ∧ Integrable (fun y => f x * h y) ν := by
    by_contra c
    push Not at c
    refine hn (measure_mono_null (t := {y | ¬ Integrable (fun z => f y * h z) ν}) (fun y hy => c y hy) a)
  have := hx'.const_mul (f x)⁻¹
  refine this.congr (.of_forall fun y => ?_)
  simp only []
  field_simp
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
def abH : IdeleGroup₃ L →* ℝ := ⟨⟨abI, ideleNorm_one₂⟩, ideleNorm_mul₃⟩
theorem ideleNorm_eq_prod_norm_components (c : IdelesSupportedAt S) : abI c.1 = ∏ w : S, ‖(cu w.1 c.1).val‖ := by
  have ee : iS S (ca S c.1) = c.1 := ofComponents_ideleComponent_eq c.2
  have e : abI c.1 = abH (iS S (ca S c.1)) := by rw [ee]; rfl
  rw [e, iS, map_prod]
  exact Finset.prod_congr rfl fun w _ => ideleNorm_localIdeleInclusion w.1 _
theorem prod_one_of {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 < f i) (h1 : ∀ i, f i ≤ 1) (e : ∏ i, f i = 1) (i : ι) : f i = 1 := by
  by_contra hne
  have lt : f i < 1 := lt_of_le_of_ne (h1 i) hne
  have := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  have b : ∏ x ∈ Finset.univ.erase i, f x ≤ 1 := Finset.prod_le_one₀ (fun j _ => (h0 j).le) fun j _ => h1 j
  nlinarith [h0 i]
section
variable (C : UnitaryIdeleCharacterPair L) (m₁ : Measure (IdelesSupportedAt S)) [m₁.IsHaarMeasure] (α β : IdeleGroup₃ L →* ℂˣ) (Φ₀ : V2 L → ℂ)
def F1 (σ : ℝ) (z : IdelesSupportedAt S × IdelesSupportedAt S) : ℂ :=
  Φ₀ ![ideleToAdele z.1.1, ideleToAdele z.2.1] * ((α z.1.1 : ℂ) * (β z.2.1 : ℂ) * ((abI (z.1.1 * z.2.1) ^ σ : ℝ) : ℂ))
def CharacterTimesLocalFunction (c : IdelesSupportedAt S) : ℂ := (α c.1 : ℂ) * WL C S m₁ Φ₀ c.1
theorem integral_prod_eq_integral_characterTimesLocalFunction (hαβ : ∀ t, (α t : ℂ) * (β t : ℂ)⁻¹ = (C.χ₁ t / C.χ₂ t : ℂ)) {σ : ℝ} (hI : Integrable (F1 α β Φ₀ σ) (m₁.prod m₁)) :
    Integrable (fun c => CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ σ : ℝ) : ℂ)) m₁ ∧
      ∫ z, F1 α β Φ₀ σ z ∂m₁.prod m₁ = ∫ c, CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ σ : ℝ) : ℂ) ∂m₁ := by
  have MP := measurePreserving_mul_prod_inv m₁ m₁
  have hG : Integrable (fun z : IdelesSupportedAt S × IdelesSupportedAt S => F1 α β Φ₀ σ (z.2 * z.1, z.1⁻¹)) (m₁.prod m₁) := MP.integrable_comp_of_integrable hI
  have eqI : ∫ z, F1 α β Φ₀ σ z ∂m₁.prod m₁ = ∫ z, F1 α β Φ₀ σ (z.2 * z.1, z.1⁻¹) ∂m₁.prod m₁ := by
    conv_lhs => rw [← MP.map_eq]
    exact integral_map MP.measurable.aemeasurable (by rw [MP.map_eq]; exact hI.1)
  have inner : ∀ c : IdelesSupportedAt S, ∫ t : IdelesSupportedAt S, F1 α β Φ₀ σ (c * t, t⁻¹) ∂m₁ = CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ σ : ℝ) : ℂ) := fun c => by
    simp only [CharacterTimesLocalFunction, WL]
    rw [mul_comm (α c.1 : ℂ), mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [F1, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Units.val_mul, map_inv, Units.val_inv_eq_inv_val, mul_inv_cancel_right]
    rw [← hαβ t.1]
    ring
  have e2 : (fun c : IdelesSupportedAt S => ∫ t : IdelesSupportedAt S, F1 α β Φ₀ σ (c * t, t⁻¹) ∂m₁) = fun c => CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ σ : ℝ) : ℂ) := funext inner
  constructor
  · rw [← e2]; exact hG.integral_prod_right
  · rw [eqI, integral_prod_symm _ hG]
    exact integral_congr_ae (.of_forall inner)
theorem norm_Aw_eq_norm_WL (hα : ∀ a, ‖(α a : ℂ)‖ = 1) (c : IdelesSupportedAt S) : ‖CharacterTimesLocalFunction C m₁ α Φ₀ c‖ = ‖WL C S m₁ Φ₀ c.1‖ := by
  rw [CharacterTimesLocalFunction, norm_mul, hα, one_mul]
variable (a₀ : IdelesSupportedAt S)
def rr (c : IdelesSupportedAt S) : ℝ := abI c.1 / abI a₀.1
theorem normRatio_pos (c : IdelesSupportedAt S) : 0 < rr a₀ c := div_pos (ideleNorm_pos₂ _) (ideleNorm_pos₂ _)
theorem continuous_normRatio : Continuous (rr (S := S) a₀) := (continuous_ideleNorm₃.comp continuous_subtype_val).div_const _
theorem normRatio_le_one {c : IdelesSupportedAt S} (h : ∀ w ∈ S, ‖(cu w c.1).val‖ ≤ ‖(cu w a₀.1).val‖) : rr a₀ c ≤ 1 := by
  rw [rr, div_le_one (ideleNorm_pos₂ _), ideleNorm_eq_prod_norm_components, ideleNorm_eq_prod_norm_components]
  exact Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) fun w _ => h w.1 w.2
theorem inv_mul_mem_sIdeleUnits_of_normRatio_eq_one {c : IdelesSupportedAt S} (h : ∀ w ∈ S, ‖(cu w c.1).val‖ ≤ ‖(cu w a₀.1).val‖) (e : rr a₀ c = 1) : a₀⁻¹ * c ∈ SIdeleUnits S := by
  have hp : ∀ w : S, 0 < ‖(cu w.1 a₀.1).val‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
  have hq : ∀ w : S, 0 < ‖(cu w.1 c.1).val‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
  rw [rr, ideleNorm_eq_prod_norm_components, ideleNorm_eq_prod_norm_components, ← Finset.prod_div_distrib] at e
  have := prod_one_of _ (fun w => div_pos (hq w) (hp w)) (fun w => (div_le_one (hp w)).2 (h w.1 w.2)) e
  refine mem_unitGroup_iff_norm_eq_one.2 fun w => ?_
  have h1 := this w
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ideleComponent_mul, ideleComponent_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, mul_comm, ← div_eq_mul_inv]
  exact h1
theorem normRatio_eq_one_of_mem_sIdeleUnits {c : IdelesSupportedAt S} (h : a₀⁻¹ * c ∈ SIdeleUnits S) : rr a₀ c = 1 := by
  have e : c = a₀ * (a₀⁻¹ * c) := by simp
  have := ideleNorm_eq_prod_norm_components (a₀⁻¹ * c)
  have h1 : abI (a₀⁻¹ * c).1 = 1 := by
    rw [this]
    exact Finset.prod_eq_one fun w _ => mem_unitGroup_iff_norm_eq_one.1 h w
  rw [rr, e, Subgroup.coe_mul, ideleNorm_mul₃, h1, mul_one, div_self (ideleNorm_pos₂ _).ne']
variable {α Φ₀ a₀}
theorem shell (hα : ∀ a, ‖(α a : ℂ)‖ = 1) (hsup : ∀ c : IdelesSupportedAt S, WL C S m₁ Φ₀ c.1 ≠ 0 → ∀ w ∈ S, ‖(cu w c.1).val‖ ≤ ‖(cu w a₀.1).val‖)
    (hI : Integrable (fun c => CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ (2 : ℝ) : ℝ) : ℂ)) m₁) :
    Tendsto (fun n : ℕ => ∫ c, CharacterTimesLocalFunction C m₁ α Φ₀ c * (((rr a₀ c) ^ (n + 2) : ℝ) : ℂ) ∂m₁) atTop
      (𝓝 (∫ c, CharacterTimesLocalFunction C m₁ α Φ₀ c * (if a₀⁻¹ * c ∈ SIdeleUnits S then 1 else 0) ∂m₁)) := by
  have ap : ∀ c : IdelesSupportedAt S, 0 < abI c.1 := fun c => ideleNorm_pos₂ _
  have cA : Continuous fun c : IdelesSupportedAt S => abI c.1 := continuous_ideleNorm₃.comp continuous_subtype_val
  have mA : AEStronglyMeasurable (CharacterTimesLocalFunction C m₁ α Φ₀) m₁ := by
    have c2 : Continuous fun c : IdelesSupportedAt S => (((abI c.1 ^ (2 : ℝ) : ℝ) : ℂ))⁻¹ :=
      (Complex.continuous_ofReal.comp (cA.rpow_const fun c => Or.inl (ap c).ne')).inv₀ fun c => by
        simpa using (Real.rpow_pos_of_pos (ap c) 2).ne'
    refine (hI.1.mul c2.aestronglyMeasurable).congr (.of_forall fun c => ?_)
    have : ((abI c.1 ^ (2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (ap c) 2).ne'
    simp only [Pi.mul_apply]
    field_simp
  have hb : Integrable (fun c => ‖CharacterTimesLocalFunction C m₁ α Φ₀ c‖ * (rr a₀ c) ^ 2) m₁ := by
    have := hI.norm.mul_const ((abI a₀.1 ^ (2 : ℝ))⁻¹)
    refine this.congr (.of_forall fun c => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (ap c) 2), rr, div_pow]
    rw [Real.rpow_two, Real.rpow_two]
    field_simp
  refine tendsto_integral_of_dominated_convergence (fun c => ‖CharacterTimesLocalFunction C m₁ α Φ₀ c‖ * (rr a₀ c) ^ 2) (fun n => ?_) hb (fun n => .of_forall fun c => ?_) (.of_forall fun c => ?_)
  · exact mA.mul (Complex.continuous_ofReal.comp ((continuous_normRatio a₀).pow _)).aestronglyMeasurable
  · by_cases hc : WL C S m₁ Φ₀ c.1 = 0
    · have : CharacterTimesLocalFunction C m₁ α Φ₀ c = 0 := by rw [CharacterTimesLocalFunction, hc, mul_zero]
      simp [this]
    · have l := normRatio_le_one a₀ (hsup c hc)
      have p := normRatio_pos a₀ c
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos p _), pow_add, mul_comm (rr a₀ c ^ n)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ p.le l)
  · by_cases hc : WL C S m₁ Φ₀ c.1 = 0
    · have : CharacterTimesLocalFunction C m₁ α Φ₀ c = 0 := by rw [CharacterTimesLocalFunction, hc, mul_zero]
      simp [this]
    · have l := normRatio_le_one a₀ (hsup c hc)
      have p := normRatio_pos a₀ c
      by_cases e : a₀⁻¹ * c ∈ SIdeleUnits S
      · have := normRatio_eq_one_of_mem_sIdeleUnits a₀ e
        simp [this, e]
      · have ne : rr a₀ c ≠ 1 := fun h => e (inv_mul_mem_sIdeleUnits_of_normRatio_eq_one a₀ (hsup c hc) h)
        have lt : rr a₀ c < 1 := lt_of_le_of_ne l ne
        rw [if_neg e, mul_zero]
        have t := tendsto_pow_atTop_nhds_zero_of_lt_one p.le lt
        have t2 : Tendsto (fun n : ℕ => rr a₀ c ^ (n + 2)) atTop (𝓝 0) := t.comp (tendsto_add_atTop_nat 2)
        have t3 := (Complex.continuous_ofReal.tendsto _).comp t2
        simpa using t3.const_mul (CharacterTimesLocalFunction C m₁ α Φ₀ c)
theorem shell_val {ξ : IdeleGroup₃ L → ℂ} (hu : ∀ u : IdelesSupportedAt S, u ∈ SIdeleUnits S → (α u.1 : ℂ) = ξ u.1) :
    ∫ c, CharacterTimesLocalFunction C m₁ α Φ₀ c * (if a₀⁻¹ * c ∈ SIdeleUnits S then 1 else 0) ∂m₁ =
      (α a₀.1 : ℂ) * ∫ u in SIdeleUnits S, WL C S m₁ Φ₀ (a₀.1 * u.1) * ξ u.1 ∂m₁ := by
  rw [← integral_mul_left_eq_self _ a₀, ← integral_indicator (isOpen_sIdeleUnits S).measurableSet, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [inv_mul_cancel_left]
  by_cases h : u ∈ SIdeleUnits S
  · rw [if_pos h, Set.indicator_of_mem h, mul_one, CharacterTimesLocalFunction, Subgroup.coe_mul, map_mul, Units.val_mul, hu u h]
    ring
  · rw [if_neg h, Set.indicator_of_notMem h]; simp
end
end CyclicBaseChange.E.VoronoiDefect
end
end
