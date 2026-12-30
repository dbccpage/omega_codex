import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.AdmissibleSemisimple
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open scoped ComplexConjugate
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP CP IdeleGroup₃ reE Hecke)
open IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.OneDimensionalForms
open QuaternionJacquetLanglands.UnitarySmoothSemisimple QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.FixedVectorFiniteness
section gen
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}
theorem lineConst (c : Γ →* ℂˣ) (h : (fun g => (c g : ℂ)) ∈ FormsOfOpenLevel Δ ℂ) :
    Const Δ (Submodule.span ℂ {fun g => (c g : ℂ)}) := by
  have h0 : (fun g => (c g : ℂ)) ≠ 0 := fun e => by simpa using congrFun e 1
  refine ⟨Submodule.span_le.2 (Set.singleton_subset_iff.2 h), ?_, fun g f hf => ?_, fun σ' hle _ => ?_⟩
  · simpa using h0
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine Submodule.mem_span_singleton.2 ⟨a * c g, funext fun x => ?_⟩
    simp [SymplecticTransfer.rt, mul_comm, mul_assoc, mul_left_comm]
  · by_cases hb : σ' = ⊥
    · exact .inl hb
    · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hf)
      have ha : a ≠ 0 := fun e => hf0 (by simp [e])
      have : (fun g => (c g : ℂ)) ∈ σ' := by
        have := σ'.smul_mem a⁻¹ hf
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      exact .inr (le_antisymm hle (Submodule.span_le.2 (Set.singleton_subset_iff.2 this)))
end gen
variable {F : Type} [Field F] [NumberField F]
theorem det_cont : Continuous (GeneralLinearGroup.det : FiniteAdelicGL2 F → (FiniteAdeles₄ F)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val,
    Continuous.matrix_det (Units.continuous_val.comp continuous_inv)⟩
def dgM : FiniteAdeles₄ F →* Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F) where
  toFun a := Matrix.diagonal ![a, 1]
  map_one' := by
    rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> rfl
  map_mul' a b := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
def dgU : (FiniteAdeles₄ F)ˣ →* FiniteAdelicGL2 F := Units.map dgM
theorem det_diagonalIdele (t : (FiniteAdeles₄ F)ˣ) : GeneralLinearGroup.det (dgU t) = t := Units.ext (by
  show (Matrix.diagonal ![t.val, 1]).det = t.val
  simp [Matrix.det_diagonal, Fin.prod_univ_two])
theorem continuous_diagonalIdele : Continuous (dgU : (FiniteAdeles₄ F)ˣ → FiniteAdelicGL2 F) :=
  Continuous.units_map _ (show Continuous fun a : FiniteAdeles₄ F => Matrix.diagonal ![a, 1] from
    Continuous.matrix_diagonal (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
variable (μ : Hecke F)
def cF : (FiniteAdeles₄ F)ˣ →* ℂˣ := μ.χ.comp (MonoidHom.inr _ _)
def cG : FiniteAdelicGL2 F →* ℂˣ := (cF μ).comp GeneralLinearGroup.det
theorem detCharacterForm_eq_coe : chD μ = fun g => (cG μ g : ℂ) := rfl
theorem cG_cont : Continuous (cG μ) :=
  (μ.cont.comp (Continuous.prodMk_right 1)).comp det_cont
theorem cG_open : ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ ∀ k ∈ K, cG μ k = 1 := by
  have hc : Continuous fun g => ‖(cG μ g : ℂ) - 1‖ :=
    ((Units.continuous_val.comp (cG_cont μ)).sub continuous_const).norm
  have hU := (isOpen_lt hc (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds (x := (1 : FiniteAdelicGL2 F)) (by simp)
  obtain ⟨J, a, -, b⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles (K := F) (n := 2) _ hU
  refine ⟨J, a, fun k hk => Units.ext (WeilDeligneTheory.F.no_small fun n => ?_)⟩
  have := b (J.pow_mem hk n)
  simpa using this
variable {μ} [IsTotallyReal F]
theorem rat_pos (hμ : Pos μ) (a : Fˣ) (ha : ∀ w, 0 < reE w (a : F)) : cF μ (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = 1 := by
  have h1 := μ.triv a
  have e : AutomorphicRepresentationsGL.principalIdele₂ F a = (((AutomorphicRepresentationsGL.principalIdele₂ F a).1, 1) : IdeleGroup₃ F) * (1, FiniteAdeleRing.unitEmbedding (𝓞 F) F a) := by
    ext <;> simp [AutomorphicRepresentationsGL.principalIdele₂]
  rw [e, map_mul, hμ _ fun w => ?_] at h1
  · simpa [cF] using h1
  · exact ha w
theorem hμ_sq (hμ : Pos μ) (x : (RP F → ℝˣ) × (CP F → ℂˣ)) : ((x, 1) : IdeleGroup₃ F) ^ 2 ∈ μ.χ.ker := by
  have e : ((x, 1) : IdeleGroup₃ F) ^ 2 = (x ^ 2, 1) := by simp [Prod.pow_mk]
  rw [e, MonoidHom.mem_ker]
  refine hμ _ fun w => ?_
  simp [sq_pos_iff]
variable (hA : Alg) (Q : Quat F)
include hA
theorem det_u (d : Q.Dˣ) : ∃ a : Fˣ, (∀ w, 0 < reE w (a : F)) ∧
    GeneralLinearGroup.det (Q.u d) = FiniteAdeleRing.unitEmbedding (𝓞 F) F a := by
  obtain ⟨-, h1, h2, h3, -⟩ := hA F Q
  have hn : Q.reducedNorm₂ d.val ≠ 0 := fun e => by
    have := (h2 d.val (d⁻¹).val).1
    rw [Units.mul_inv, e, zero_mul, ← map_one (algebraMap F Q.D), (h3 1).2] at this
    simp at this
  refine ⟨Units.mk0 _ hn, fun w => ?_, Units.ext (h1 d.val).2.1⟩
  show 0 < reE w (Q.reducedNorm₂ d.val)
  rw [((h1 d.val).2.2.2.2.1 w).1]
  exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (by
    simpa [Quaternion.normSq_eq_zero] using (map_ne_zero (Q.φ w)).2 d.ne_zero))
theorem cG_gam (hμ : Pos μ) (d : Q.Dˣ) : cG μ (Q.u d) = 1 := by
  obtain ⟨a, ha, e⟩ := det_u hA Q d
  show cF μ (GeneralLinearGroup.det (Q.u d)) = 1
  rw [e, rat_pos hμ a ha]
theorem exists_open_detCharacterForm_mem_formsOfLevel (hμ : Pos μ) : ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ chD μ ∈ FormsOfLevel₃ Q.Γ ℂ K := by
  obtain ⟨K, hK, h⟩ := cG_open μ
  refine ⟨K, hK, ?_, fun k hk x => ?_⟩
  · rintro _ ⟨d, rfl⟩ x
    rw [detCharacterForm_eq_coe]; simp [cG_gam hA Q hμ d]
  · rw [detCharacterForm_eq_coe]; simp [h k hk]
theorem detCharacterForm_mem_formsOfOpenLevel (hμ : Pos μ) : chD μ ∈ FormsOfOpenLevel Q.Γ ℂ := by
  obtain ⟨K, hK, h⟩ := exists_open_detCharacterForm_mem_formsOfLevel hA Q hμ
  exact (mem_formsOfOpenLevel_iff Q.Γ).2 ⟨K, hK, h⟩
theorem fin_order (hμ : Pos μ) (hX : ∀ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) →
    ∃ X : Finset (FiniteAdelicGL2 F), ∀ x, ∃ γ ∈ Q.Γ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k) : IsOfFinOrder μ.χ := by
  obtain ⟨n, hn, h⟩ := char_fin hX (detCharacterForm_mem_formsOfOpenLevel hA Q hμ) (fun e => by simpa [detCharacterForm_eq_coe] using congrFun e 1) id (cG μ)
    fun z x => by simp [detCharacterForm_eq_coe, mul_comm]
  have h1 : ∀ t, cF μ t ^ n = 1 := fun t => by
    have := h (dgU t)
    rwa [cG, MonoidHom.comp_apply, det_diagonalIdele] at this
  have h2 : ∀ x, μ.χ (x, 1) ^ 2 = 1 := fun x => by
    rw [← map_pow]
    exact hμ_sq hμ x
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by positivity, MonoidHom.ext fun a => ?_⟩
  obtain ⟨x, t⟩ := a
  have e : μ.χ (x, t) = μ.χ (x, 1) * cF μ t := by
    rw [cF, MonoidHom.comp_apply, ← map_mul]; simp
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
  rw [e, mul_pow, pow_mul, pow_mul', h2, h1]; simp
theorem oneDimensional_span_detCharacterForm (μ : Hecke F) : FactorsThroughDet (Submodule.span ℂ {chD μ}) := fun f hf g hg => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have h1 : GeneralLinearGroup.det g = 1 := Units.ext hg
  have h2 : cG μ g = 1 := by rw [cG, MonoidHom.comp_apply, h1, map_one]
  funext x
  simp [SymplecticTransfer.rt, detCharacterForm_eq_coe, h2]
omit hA
theorem det_conj {R : Type} [CommRing R] (y g : GL (Fin 2) R) (h : g.val.det = 1) : (y⁻¹ * g * y).val.det = 1 := by
  have h1 : GeneralLinearGroup.det g = 1 := Units.ext h
  have h2 : GeneralLinearGroup.det (y⁻¹ * g * y) = 1 := by simp [map_mul, h1]
  exact congrArg Units.val h2
theorem conj_jf_eq_jf_conj (v : Pl F) (h : GLv (Fin 2) v) (x : FiniteAdelicGL2 F) :
    x⁻¹ * localToFiniteAdelicGL2 v h * x = localToFiniteAdelicGL2 v ((AutomorphicRepresentationsGL.Loc.cp v x)⁻¹ * h * AutomorphicRepresentationsGL.Loc.cp v x) := by
  refine AutomorphicRepresentationsGL.Loc.gl_ext fun w => ?_
  have h1 : ∀ g, AutomorphicRepresentationsGL.Loc.cp v (localToFiniteAdelicGL2 v g) = g := fun g => AutomorphicRepresentationsGL.Loc.cp_jF_snd v g
  by_cases e : w = v
  · subst e
    rw [map_mul, map_mul, map_inv, h1, h1]
  · have h2 : ∀ g, AutomorphicRepresentationsGL.Loc.cp w (localToFiniteAdelicGL2 v g) = 1 := fun g => AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e g
    rw [map_mul, map_mul, map_inv, h2, h2]; simp
theorem sl_fix (hS : NormOneStrongApproximation) {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) (v : Pl F)
    (hv : ∀ h : GLv (Fin 2) v, h.val.det = 1 → SymplecticTransfer.rt (localToFiniteAdelicGL2 v h) f = f) (g : FiniteAdelicGL2 F) (hg : g.val.det = 1) : SymplecticTransfer.rt g f = f := by
  obtain ⟨K, hK, hfK⟩ := (mem_formsOfOpenLevel_iff Q.Γ).1 hf
  funext x
  have cc : Continuous fun y : FiniteAdelicGL2 F => x⁻¹ * y * x := by fun_prop
  let K' : Subgroup (FiniteAdelicGL2 F) := K.comap (MulAut.conj x⁻¹).toMonoidHom
  have hK' : IsOpen (K' : Set (FiniteAdelicGL2 F)) := by
    have : (K' : Set (FiniteAdelicGL2 F)) = (fun y : FiniteAdelicGL2 F => x⁻¹ * y * x) ⁻¹' K := by
      ext y; simp [K', MulAut.conj_apply]
    rw [this]; exact hK.preimage cc
  have hdet : (x * g * x⁻¹).val.det = 1 := by
    have := det_conj x⁻¹ g hg
    simpa using this
  obtain ⟨d, h, -, hh, k, hk, e⟩ := hS F Q v K' (x * g * x⁻¹) hK' hdet
  have hk' : x⁻¹ * k * x ∈ K := by simpa [K', MulAut.conj_apply] using hk
  have e1 : x * g = Q.u d * (localToFiniteAdelicGL2 v h * x * (x⁻¹ * k * x)) := by
    calc x * g = (x * g * x⁻¹) * x := by group
      _ = _ := by rw [e]; group
  have e2 : localToFiniteAdelicGL2 v h * x = x * localToFiniteAdelicGL2 v ((AutomorphicRepresentationsGL.Loc.cp v x)⁻¹ * h * AutomorphicRepresentationsGL.Loc.cp v x) := by
    rw [← conj_jf_eq_jf_conj]; group
  show f (x * g) = f x
  rw [e1, hfK.1 _ ⟨d, rfl⟩, hfK.2 _ hk', e2]
  exact congrFun (hv _ (det_conj _ _ hh)) x
end QuaternionJacquetLanglands.OneDimensionalForms
end
end
section
open scoped ComplexConjugate
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP CP IdeleGroup₃ reE Hecke)
open IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.OneDimensionalForms
open QuaternionJacquetLanglands.UnitarySmoothSemisimple QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.FixedVectorFiniteness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem exists_sign (x : RP F → ℝˣ) : ∃ a : Fˣ, ∀ w, 0 < (x w : ℝ) * reE w (a : F) := by
  classical
  let s : InfinitePlace F → F := fun v => if h : v.IsReal then (if (x ⟨v, h⟩ : ℝ) < 0 then -1 else 1) else 1
  let t : (v : InfinitePlace F) → WithAbs v.1 := fun v => WithAbs.toAbs _ (s v)
  have hU : IsOpen (Set.pi Set.univ fun v => Metric.ball (t v) 1) :=
    isOpen_set_pi Set.finite_univ fun v _ => Metric.isOpen_ball
  obtain ⟨a, ha⟩ := (InfinitePlace.denseRange_algebraMap_pi F).exists_mem_open hU ⟨t, fun v _ => Metric.mem_ball_self one_pos⟩
  have key : ∀ w : RP F, |reE w a - reE w (s w.1)| < 1 := fun w => by
    have h := ha w.1 trivial
    rw [Metric.mem_ball, dist_eq_norm] at h
    have e : (algebraMap F ((v : InfinitePlace F) → WithAbs v.1) a) w.1 - t w.1 = WithAbs.toAbs _ (a - s w.1) := rfl
    rw [e, WithAbs.norm_toAbs_eq] at h
    have e2 : ‖reE w (a - s w.1)‖ = (w.1 : InfinitePlace F) (a - s w.1) := InfinitePlace.norm_embedding_of_isReal w.2 _
    have h' : (w.1 : InfinitePlace F) (a - s w.1) < 1 := h
    rw [← e2, Real.norm_eq_abs, map_sub] at h'
    exact h'
  have pos : ∀ w : RP F, 0 < (x w : ℝ) * reE w a := fun w => by
    have hk := key w
    have hs : s w.1 = if (x w : ℝ) < 0 then -1 else 1 := dif_pos w.2
    rw [hs] at hk
    have hx : (x w : ℝ) ≠ 0 := (x w).ne_zero
    by_cases hn : (x w : ℝ) < 0
    · rw [if_pos hn, map_neg, map_one] at hk
      have := (abs_lt.1 hk).2
      exact mul_pos_of_neg_of_neg hn (by linarith)
    · rw [if_neg hn, map_one] at hk
      have := (abs_lt.1 hk).1
      exact mul_pos (lt_of_le_of_ne (not_lt.1 hn) hx.symm) (by linarith)
  have ha0 : a ≠ 0 := fun e => by
    have := pos ⟨Classical.arbitrary (InfinitePlace F), IsTotallyReal.isReal _⟩
    simp [e] at this
  exact ⟨Units.mk0 a ha0, pos⟩
theorem same_sign {c : (FiniteAdeles₄ F)ˣ →* ℂˣ} (hc : ∀ a : Fˣ, (∀ w, 0 < reE w (a : F)) → c (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = 1)
    {a b : Fˣ} (h : ∀ w, 0 < reE w (a : F) * reE w (b : F)) :
    c (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = c (FiniteAdeleRing.unitEmbedding (𝓞 F) F b) := by
  have h1 := hc (a * b⁻¹) fun w => by
    have hb : reE w (b : F) ≠ 0 := by simp
    have e : reE w ((a * b⁻¹ : Fˣ) : F) = reE w (a : F) * reE w (b : F) * (reE w (b : F) ^ 2)⁻¹ := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      field_simp
    rw [e]
    exact mul_pos (h w) (by positivity)
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h1
  exact h1
theorem exists_hecke {c : (FiniteAdeles₄ F)ˣ →* ℂˣ} (hcc : Continuous c)
    (hc : ∀ a : Fˣ, (∀ w, 0 < reE w (a : F)) → c (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = 1) :
    ∃ μ : Hecke F, Pos μ ∧ cF μ = c := by
  choose a ha using exists_sign (F := F)
  let ψ0 : (RP F → ℝˣ) → ℂˣ := fun x => (c (FiniteAdeleRing.unitEmbedding (𝓞 F) F (a x)))⁻¹
  let ψ : (RP F → ℝˣ) →* ℂˣ := MonoidHom.mk' ψ0 fun x y => by
    have h1 := same_sign hc (a := a (x * y)) (b := a x * a y) fun w => by
      have e1 := ha (x * y) w
      have e2 := ha x w
      have e3 := ha y w
      simp only [Pi.mul_apply, Units.val_mul, map_mul] at e1 ⊢
      have hp : 0 < ((x w : ℝ) * (y w : ℝ)) ^ 2 := by
        have := mul_ne_zero (x w).ne_zero (y w).ne_zero
        positivity
      have := mul_pos (mul_pos e1 e2) e3
      refine (mul_pos_iff_of_pos_left hp).1 ?_
      convert this using 1
      ring
    simp only [ψ0]
    rw [h1, map_mul, map_mul, mul_inv]
  have hU : IsOpen {x : RP F → ℝˣ | ∀ w, 0 < (x w : ℝ)} := by
    have : {x : RP F → ℝˣ | ∀ w, 0 < (x w : ℝ)} = ⋂ w, {x | 0 < (x w : ℝ)} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const
      (Units.continuous_val.comp (continuous_apply w))
  have hpos : ∀ x : RP F → ℝˣ, (∀ w, 0 < (x w : ℝ)) → ψ x = 1 := fun x hx => by
    show (c _)⁻¹ = 1
    rw [hc _ fun w => (mul_pos_iff_of_pos_left (hx w)).1 (ha x w), inv_one]
  have hψ : Continuous ψ := cont_of_ker ψ hU (fun w => by simp) hpos
  refine ⟨⟨(ψ.comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))) * (c.comp (MonoidHom.snd _ _)),
    (hψ.comp (continuous_fst.comp continuous_fst)).mul (hcc.comp continuous_snd), fun b => ?_⟩, fun x hx => ?_, ?_⟩
  · show ψ ((AutomorphicRepresentationsGL.principalIdele₂ F b).1.1) * c (FiniteAdeleRing.unitEmbedding (𝓞 F) F b) = 1
    have h1 := same_sign hc (a := a (AutomorphicRepresentationsGL.principalIdele₂ F b).1.1) (b := b) fun w => by
      have e1 := ha (AutomorphicRepresentationsGL.principalIdele₂ F b).1.1 w
      have e2 : (((AutomorphicRepresentationsGL.principalIdele₂ F b).1.1 w : ℝˣ) : ℝ) = reE w (b : F) := rfl
      rw [e2] at e1
      rwa [mul_comm]
    show (c _)⁻¹ * _ = 1
    rw [h1, inv_mul_cancel]
  · show ψ x.1 * c 1 = 1
    rw [hpos _ hx, map_one, one_mul]
  · refine MonoidHom.ext fun t => ?_
    show ψ 1 * c t = c t
    rw [map_one, one_mul]
end QuaternionJacquetLanglands.OneDimensionalForms
end
end
