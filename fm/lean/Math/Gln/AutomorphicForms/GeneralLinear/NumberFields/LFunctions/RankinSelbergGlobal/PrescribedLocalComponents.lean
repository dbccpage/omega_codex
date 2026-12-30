import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Pairs.Global
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN LocalTorusSeries FactorsOverPlaces cu IsTrivialAtInfinityAndOn₂ iteratedLocalOperators)
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (mv LocalFactorRemainder ph)

variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {S : Finset (Pl K)}

def HasSomeLevel₂ (φ : G K n → ℂ) : Prop := ∀ᶠ x in 𝓝 (1 : G K n), glInfiniteComponent x = 1 → ∀ g, φ (g * x) = φ g
theorem near_inf {T M} {y : G K n} (h : Near T 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem hasLevel_of_level_univ {φ : G K n → ℂ} {M} (h : Lev Set.univ M φ) : HasSomeLevel₂ φ := by
  filter_upwards [(adelicAnalysis_aux_three_holds K n).opn 1 M one_pos] with x hx e g using h x g ⟨by simp [e], hx.2⟩
theorem HasSomeLevel₂.ex {φ : G K n → ℂ} (h : HasSomeLevel₂ φ) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ :=
  let ⟨_, M, e, hM, H⟩ := (adelicAnalysis_aux_three_holds K n).nhd' _ h
  ⟨M, hM, fun y g hy => H y ⟨hy.1.trans e.le, hy.2⟩ (near_inf hy) g⟩
theorem HasSomeLevel₂.right {φ : G K n → ℂ} (h : HasSomeLevel₂ φ) (y : G K n) : HasSomeLevel₂ fun g => φ (g * y) := by
  have c : Tendsto (fun x : G K n => y⁻¹ * x * y) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [c.eventually h] with x hx e g
  simpa [mul_assoc] using hx (by simp [e]) (g * y)
theorem HasSomeLevel₂.act {φ : G K n → ℂ} (h : HasSomeLevel₂ φ) (μ : G K n →₀ ℂ) : HasSomeLevel₂ (act μ φ) := by
  filter_upwards [(eventually_all_finset μ.support).2 fun y _ => h.right y] with x hx e g
  exact Finset.sum_congr rfl fun y hy => congrArg _ (hx y hy e g)
theorem mul_archEmbedding_comm {y : G K n} (h : glInfiniteComponent y = 1) (x) : y * jE x = jE x * y :=
  (adelicAnalysis_aux_three_holds K n).ext _ _ (by simp [h]) fun v => by simp [((adelicAnalysis_aux_three_holds K n).jE x).2]
theorem map_weyl {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (le : m ≤ n) : GeneralLinearGroup.map f (weylUnit R le) = weylUnit R' le := by
  ext i j; simp [weylUnit, partialLongWeylElement, apply_ite f]
theorem longWeylElement_eq_weylUnit {R : Type} [CommRing R] : ConverseTheoremPreliminaries.wl n = weylUnit R n.zero_le := by
  ext i j
  simp only [ConverseTheoremPreliminaries.wl, weylUnit, partialLongWeylElement, submatrix_apply, one_apply, of_apply, Fin.ext_iff, Fin.revPerm_apply, Fin.val_rev, Equiv.refl_apply]
  congr 1; have := i.2; apply propext; omega
theorem mem_Kl_one_of_mem_KO {u : Pl K} {k : GLv u n} (h : k ∈ KO u n) : k ∈ PrincipalCongruenceSubgroup₉ u n 1 := ⟨h, fun a b => by
  have := (((adelic_analysis_basis_statement K).nrm u (k.val a b)).2.2 (-(1 : Matrix (Fin n) (Fin n) (kv u)) a b)).2
  rw [Matrix.sub_apply, sub_eq_add_neg, norm_one]
  exact this.trans (max_le ((mem_integralGL_iff_norm_det_eq_one.1 h).1 a b) (by rw [norm_neg]; exact (mem_integralGL_iff_norm_det_eq_one.1 (KO u n).one_mem).1 a b))⟩

def IsIntegralOffPlaces (S : Finset (Pl K)) (h : G K n) : Prop := ∀ u ∉ S, gv u h ∈ KO u n
theorem split {P κ : G K n → ℂ} {w} (c : Continuous P) (hK : ∀ u ∉ S, ∀ k ∈ KO u n, ∀ g, P (g * finitePlaceEmbedding u k) = P g) (F : FactorsOverPlaces S P w κ) {h : G K n} (hh : IsIntegralOffPlaces S h) :
    P h = (∏ u ∈ S, w u (gv u h)) * κ (jE (glInfiniteComponent h)) := by
  have C := adelicAnalysis_aux_three_holds K n
  obtain ⟨z, z1, z2, z3, z4⟩ := mv adelicAnalysis_aux_three_holds S (jE (glInfiniteComponent h)) fun u => gv u h
  have L : Lev (S : Set (Pl K))ᶜ 1 P := C.lev _ _ _ c fun u hu => (s_LocalZetaFunction_levelIffLocalLevel K u _ _ _).2 fun k hk => hK u hu k hk.1
  have e : ∀ u ∈ S, gv u ((jE (glInfiniteComponent h) * z)⁻¹ * h) = 1 := fun u hu => by rw [map_mul, map_inv, z1 u hu, inv_mul_cancel]
  have := L ((jE (glInfiniteComponent h) * z)⁻¹ * h) (jE (glInfiniteComponent h) * z) ⟨by simp [z3, (C.jE _).1], fun u hu => e u (by simpa using hu), fun u => by
    have : gv u ((jE (glInfiniteComponent h) * z)⁻¹ * h) ∈ KO u n := by
      by_cases hu : u ∈ S
      · rw [e u hu]; exact one_mem _
      · simpa [z2 u hu, (C.jE _).2] using hh u hu
    exact ⟨this, fun a b => by rw [Units.val_one, map_one]; exact (mem_Kl_one_of_mem_KO this).2 a b⟩⟩
  rw [mul_inv_cancel_left] at this
  rw [this, F.1, z4 κ F.2, Finset.prod_congr rfl fun u hu => by rw [z1 u hu]]
theorem character_mul_exp_split_places {χ : (Ad K)ˣ →* ℂ} (hχ : IsChar χ) (hu : ∀ u ∉ S, ∃ z, IsUnramifiedWithValueAt χ u z) (s : ℂ) {h : G K n} (hh : IsIntegralOffPlaces S h) :
    χ (GeneralLinearGroup.det h) * exp (s * lnd h) = (∏ u ∈ S, cu χ u (GeneralLinearGroup.det (gv u h)) * exp (s * Real.log ‖(gv u h).val.det‖)) *
      (χ (GeneralLinearGroup.det (jE (glInfiniteComponent h) : G K n)) * exp (s * lnd (jE (glInfiniteComponent h) : G K n))) := by
  have M := ZetaIntegralOneSide.multiplicative_ph (m := n) reduction_theory_aux_two reductionTheory_matrix_holds adelic_analysis_logarithm_statement hχ (s + 1 / 2)
  have J : ∀ u (x : GLv u n), ph χ (s + 1 / 2) (finitePlaceEmbedding u x : G K n) = cu χ u (GeneralLinearGroup.det x) * exp (s * Real.log ‖x.val.det‖) := fun u x => by
    have := (GeneralLinearGroup.det x).ne_zero
    rw [ZetaIntegralOneSide.ph_jFin_eq_cu_mul_norm_det_cpow adelic_analysis_basis_statement adelicAnalysis_aux_three_holds reductionTheory_matrix_holds adelic_analysis_logarithm_statement, cpow_def_of_ne_zero (by simpa using this), ← ofReal_log (norm_nonneg _), add_sub_cancel_right, mul_comm s]; rfl
  have := split (S := S) (w := fun u x => ph χ (s + 1 / 2) (finitePlaceEmbedding u x : G K n)) M.cont (fun u hu' k hk g => by
    obtain ⟨z, hz⟩ := hu u hu'
    have e := (mem_integralGL_iff_norm_det_eq_one.1 hk).2
    have := hz (GeneralLinearGroup.det k) 0 ((((adelic_analysis_basis_statement K).nrm u _).2.1 0).2 (by simpa using e))
    rw [M.mul, J, e, cu, this]; simp) ⟨ZetaIntegralOneSide.eq_prod_local_mul_remainder M S, ZetaIntegralOneSide.remainder_mul_localEmbedding M S adelicAnalysis_aux_three_holds⟩ hh
  simp only [J, LocalFactorRemainder, ((adelicAnalysis_aux_three_holds K n).jE _).2, map_one, M.one, Finset.prod_const_one, div_one] at this
  simpa only [ph, add_sub_cancel_right] using this

theorem coe_rightTranslate₂ (y : G K n) (φ : AdelicBoundedContinuous K n) : ⇑(RightTranslationOperator₂ y φ) = fun g => φ (g * y) := funext fun g => (smooth_vectors_aux_one K n).app y g φ
def sumRightTranslate (μ : G K n →₀ ℂ) : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n := μ.sum fun y c => c • RightTranslationOperator₂ y
theorem coe_sumRightTranslate (μ : G K n →₀ ℂ) (φ : AdelicBoundedContinuous K n) : ⇑(sumRightTranslate μ φ) = act μ φ := by
  ext g; simp [sumRightTranslate, act, Finsupp.sum, (smooth_vectors_aux_one K n).app]
def twistL {θ : (Ad K)ˣ →* ℂ} (h : IsChar θ) : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n := (ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous K n)).flip
  (.ofNormedAddCommGroup (fun g => θ (GeneralLinearGroup.det g)) (h.cont.comp ZetaIntegralOneSide.det_cont) 1 fun _ => (h.abs _).le)
theorem coe_twistL {θ : (Ad K)ˣ →* ℂ} (h : IsChar θ) (φ : AdelicBoundedContinuous K n) : ⇑(twistL h φ) = fun g => φ g * θ (GeneralLinearGroup.det g) := rfl
variable [AdeleTopologyProperties K]
def sharpL (le : m ≤ n) : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n := BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨fun x => transposeInverse₃ x * weylUnit _ le, (everyPlace_unim_holds K n).2.1.mul_const _⟩
theorem coe_sharpL (le : m ≤ n) (φ : AdelicBoundedContinuous K n) : ⇑(sharpL le φ) = fun x => φ (transposeInverse₃ x * weylUnit _ le) := rfl
theorem coe_sharpL' (le : m ≤ n) (φ : AdelicBoundedContinuous K n) : ⇑(sharpL le φ) = ⇑(RightTranslationOperator₂ (weylUnit _ le) φ) ∘ transposeInverse₃ := by rw [coe_sharpL, coe_rightTranslate₂]; rfl

def Nice (φ : AdelicBoundedContinuous K n) : Prop := IsSmoothVector₃ φ ∧ HasSomeLevel₂ φ
theorem character_det_archEmbedding_eq_one {θ : (Ad K)ˣ →* ℂ} (h : IsTrivialAtInfinityAndOn₂ ∅ θ) (y) : θ (GeneralLinearGroup.det (jE y : G K n)) = 1 := h _ fun u _ => by
  have := congrArg (fun g : GLv u n => g.val.det) (((adelicAnalysis_aux_three_holds K n).jE y).2 u)
  simpa [gv, RingHom.map_det] using this
namespace Nice
variable {φ : AdelicBoundedContinuous K n} (h : Nice φ)
include h
theorem sum {μ : G K n →₀ ℂ} (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) : Nice (sumRightTranslate μ φ) := by
  refine ⟨((smooth_vectors_aux_one K n).sm _ _ (fun y => ?_) h.1).1, coe_sumRightTranslate μ φ ▸ h.2.act μ⟩
  ext ψ g
  simp only [mul_apply_eq_comp, coe_sumRightTranslate, (smooth_vectors_aux_one K n).app, act]
  exact Finset.sum_congr rfl fun x hx => by simp only [mul_assoc, mul_archEmbedding_comm (hμ x hx)]
theorem twist {θ : (Ad K)ˣ →* ℂ} (hθ : IsChar θ) (t : IsTrivialAtInfinityAndOn₂ ∅ θ) : Nice (twistL hθ φ) := by
  refine ⟨((smooth_vectors_aux_one K n).sm _ _ (fun y => ?_) h.1).1, ?_⟩
  · ext ψ g
    simp only [mul_apply_eq_comp, coe_twistL, (smooth_vectors_aux_one K n).app, map_mul, character_det_archEmbedding_eq_one t, mul_one]
  · obtain ⟨M, -, hM⟩ := (s_IwahoriForms_St_chU K θ hθ).2 n
    filter_upwards [h.2, hasLevel_of_level_univ hM] with x a b e g
    simp only [coe_twistL, a e g, b e g]
theorem right (y : G K n) : Nice (RightTranslationOperator₂ y φ) := by
  have R := smooth_vectors_aux_one K n
  refine ⟨?_, coe_rightTranslate₂ y φ ▸ h.2.right y⟩
  have e : glInfiniteComponent (y * (jE (glInfiniteComponent y))⁻¹) = 1 := by simp [((adelicAnalysis_aux_three_holds K n).jE _).1]
  have s : IsSmoothVector₃ (RightTranslationOperator₂ (jE (glInfiniteComponent y)) φ) := by
    refine (ContDiffOn.comp (f := fun x => x * (glInfiniteComponent y).val) h.1 (contDiffOn_id.mul contDiffOn_const) fun x hx => IsUnit.mul hx (glInfiniteComponent y).isUnit).congr ?_
    rintro _ ⟨x, rfl⟩
    rw [Function.comp_apply, ← Units.val_mul, Growth.DerivativeWords.orb_unit, Growth.DerivativeWords.orb_unit, map_mul, R.mul.2, mul_apply_eq_comp]
  have := (R.sm (RightTranslationOperator₂ (y * (jE (glInfiniteComponent y))⁻¹)) _ (fun x => by rw [← R.mul.2, ← R.mul.2, mul_archEmbedding_comm e]) s).1
  rwa [← mul_apply_eq_comp, ← R.mul.2, inv_mul_cancel_right] at this
theorem sharp (le : m ≤ n) : Nice (sharpL le φ) := by
  obtain ⟨M, -, hM⟩ := (h.right (weylUnit _ le)).2.ex
  exact ⟨s_ArchimedeanParameters_St_smD K n _ _ (congrFun (coe_sharpL' le φ)) (h.right (weylUnit _ le)).1, coe_sharpL' le φ ▸ hasLevel_of_level_univ (s_ArchimedeanConverse_levelOfDualFunction K n M _ hM)⟩
end Nice

structure Good (c : K) (S : Finset (Pl K)) (a : Sys K) (W : ∀ u : Pl K, GLv u n → ℂ) (φ : AdelicBoundedContinuous K n) (β : GL (Fin n) (EE K) → ℂ) : Prop where
  cu : IsCuspidalFunction₂ φ
  sat : ∀ u ∉ S, Sat u φ (a u)
  fac : ∀ h, IsIntegralOffPlaces S h → co c 0 φ h = (∏ u ∈ S, W u (gv u h)) * β (glInfiniteComponent h)
theorem co_cont (c : K) (p : ℕ) (φ : AdelicBoundedContinuous K n) : Continuous (co c p φ) := let ⟨L, _, h⟩ := (s_Rw_St_co1 K n c).clm p; h φ ▸ (L φ).continuous
variable {c : K} {a : Sys K} {W : ∀ u : Pl K, GLv u n → ℂ} {φ : AdelicBoundedContinuous K n} {β : GL (Fin n) (EE K) → ℂ}
theorem Good.congr (h : Good c S a W φ β) {a' W'} (ha : ∀ u ∉ S, a u = a' u) (hW : ∀ u ∈ S, W u = W' u) : Good c S a' W' φ β :=
  ⟨h.cu, fun u hu => ha u hu ▸ h.sat u hu, fun g hg => by rw [h.fac g hg, Finset.prod_congr rfl fun u hu => by rw [hW u hu]]⟩
theorem exists_act (S : Finset (Pl K)) (ν : ∀ u : Pl K, GLv u n →₀ ℂ) : ∃ T : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n, ∀ φ : AdelicBoundedContinuous K n, ⇑(T φ) = iteratedLocalOperators S ν φ ∧ (Nice φ → Nice (T φ)) ∧
    ∀ c η a W κ, In η S a φ → FactorsOverPlaces S (co c 0 φ) W κ → (∀ u ∈ S, W u 1 = 1) → Good c S a (fun u => act (ν u) (W u)) (T φ) fun y => co c 0 φ (jE y) := by
  obtain ⟨⟨μ, h1, h2⟩, -, h3⟩ := s_GammaMultiplicativity_St_actL K n S ν
  refine ⟨sumRightTranslate μ, fun φ => ?_⟩
  have e : ⇑(sumRightTranslate μ φ) = iteratedLocalOperators S ν φ := by rw [h2, coe_sumRightTranslate]
  refine ⟨e, fun h => h.sum fun y hy => (h1 y hy).1, fun c η a W κ I F W1 => ?_⟩
  obtain ⟨⟨V, -, hV⟩, h4⟩ := smooth_vectors_aux_two K n η S ∅ a 1 fun u hu => (I.2.2 u hu).1
  have : sumRightTranslate μ φ ∈ V := by
    rw [sumRightTranslate, Finsupp.sum, _root_.sum_apply]
    exact V.sum_mem fun y hy => V.smul_mem _ ((hV _).2 ⟨(h4 φ).1 y (h1 y hy).2 I, (adelicAnalysis_aux_three_holds K n).lev _ _ _ (RightTranslationOperator₂ y φ).continuous (by simp)⟩)
  have I' := ((hV _).1 this).1
  refine ⟨I'.1, I'.2.2, fun h hh => ?_⟩
  rw [split (co_cont c 0 _) (fun u hu => (s_Rw_St_co5 K n c _ 0 u _ (I'.2.2 u hu)).2.1) (e ▸ h3 c φ W κ φ.continuous F) hh, F.1 (jE _),
    Finset.prod_eq_one (s := S) (f := fun u => W u _) fun u hu => by rw [((adelicAnalysis_aux_three_holds K n).jE _).2, W1 u hu], one_mul]
theorem Good.twist (h : Good c S a W φ β) {θ : (Ad K)ˣ →* ℂ} (hθ : IsChar θ) (t : IsTrivialAtInfinityAndOn₂ ∅ θ) {z : Pl K → ℂ} (hz : ∀ u ∉ S, IsUnramifiedWithValueAt θ u (z u)) :
    Good c S (fun u => (a u).map (· * z u)) (fun u => twist (GammaMultiplicativity.cu θ u) (W u)) (twistL hθ φ) β := by
  have M := reductionTheory_matrix_holds
  refine ⟨⟨fun γ g hγ => ?_, fun i i0 hi g => ?_⟩, fun u hu => (s_IwahoriForms_St_twF K n _ θ hθ).2 u _ _ (h.sat u hu) (hz u hu), fun g hg => ?_⟩
  · have : θ (GeneralLinearGroup.det (rat γ : G K n)) = 1 := by
      rw [← hθ.triv (GeneralLinearGroup.det γ)]; congr 1; ext1; simp [rat, RingHom.map_det]
    simp only [coe_twistL, h.cu.1 γ g hγ, map_mul, this, one_mul]
  · have : ∀ x : Blk n i → Ad K, GeneralLinearGroup.det (uni x : G K n) = 1 := IwahoriTwistedForm.det_uni
    have e := h.cu.2 i i0 hi g
    simp only [coe_twistL, map_mul, this, one_mul, avg, integral_mul_const] at e ⊢
    rw [e, zero_mul]
  · have := character_mul_exp_split_places hθ (fun u hu => ⟨_, hz u hu⟩) 0 hg
    simp only [zero_mul, exp_zero, mul_one, character_det_archEmbedding_eq_one t] at this
    refine (ZetaIntegralOneSide.co_tw M c φ θ 0 g).trans ?_
    simp only [h.fac g hg, this, Pairs.twist, Finset.prod_mul_distrib]; ring
theorem Good.sharp (h : Good (-c) S a W φ β) (le : m ≤ n) (ha : ∀ u ∉ S, ∀ z ∈ a u, ‖z‖ = 1) :
    Good c S (fun u => (a u).map conj) (fun u => sharp m (W u)) (sharpL le φ) fun y => β (weylUnit _ n.zero_le * transposeInverse₃ y * weylUnit _ le) := by
  have C := adelicAnalysis_aux_three_holds K n
  have cu := UnequalRankTestFamily.cuspidal_rightTranslate (smooth_vectors_aux_one K n) (weylUnit _ le) φ h.cu
  have w : ∀ u {l} (le : l ≤ n), gv u (weylUnit (Ad K) le) = weylUnit _ le := fun u _ le => map_weyl _ le
  refine ⟨coe_sharpL' le φ ▸ s_GodementJacquet_St_iota K n _ (RightTranslationOperator₂ _ φ).continuous cu, fun u hu => ?_, fun g hg => ?_⟩
  · have s := CuspFormAdmissibility₂.sat_tr C u (weylUnit _ le * finitePlaceEmbedding u (weylUnit _ le)) (by rw [map_mul, w, (C.jF u _).2.1, weylUnit_mul_self]) φ _ (h.sat u hu)
    simp only [← mul_assoc, (h.sat u hu).2.1 _ (weylUnit_mem_KO le)] at s
    have := s_GammaMultiplicativity_dualSatakeParametersInverse K n u _ _ s fun m => by simpa using ha u hu 0 m
    rw [Multiset.map_congr rfl fun z hz => inv_eq_conj (ha u hu z hz)] at this
    rwa [coe_sharpL', coe_rightTranslate₂]
  · rw [coe_sharpL', (s_GammaMultiplicativity_whittakerOfDualFunction K n c _ (RightTranslationOperator₂ (weylUnit _ le) φ).continuous cu.1 g).1, coe_rightTranslate₂, (s_Rw_St_co1 K n (-c)).rt 0 φ, longWeylElement_eq_weylUnit, h.fac _ fun u hu => by
      simpa only [map_mul, w, SmoothedTranslates.localComponent_inverseTranspose] using mul_mem (mul_mem (weylUnit_mem_KO _) (transposeInv_mem_KO (hg u hu))) (weylUnit_mem_KO le)]
    simp only [map_mul, w, SmoothedTranslates.localComponent_inverseTranspose, SmoothedTranslates.archComponent_inverseTranspose, sharp_eq le]
    rw [show glInfiniteComponent (weylUnit (Ad K) le) = _ from map_weyl _ _, show glInfiniteComponent (weylUnit (Ad K) n.zero_le) = _ from map_weyl _ _]

end GeneralLinearForms.Pairs.Global
