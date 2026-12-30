import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem norm_eV_st (v : Pl E) (x : AdeleRingProduct E) : ‖eV v (star x)‖ = ‖eV (cP v) x‖ := by
  rw [eV_star]; exact norm_cL (AutomorphyLiftingStatement.cPl_cPl v) _
def pw (w : Pl E) : Pl E := (chosenPlaceAbove₂ (orb w)).1
theorem pw_cP_eq (w : Pl E) : pw (cP w) = pw w := by
  show (chosenPlaceAbove₂ (orb (cP w))).1 = (chosenPlaceAbove₂ (orb w)).1; rw [orbit_conjPlace₂]
theorem power_mem_aux (w : Pl E) : pw w = w ∨ pw w = cP w := by
  classical
  have := (chosenPlaceAbove₂ (orb w)).2
  change pw w ∈ ({w, cP w} : Finset (Pl E)) at this
  simpa using this
theorem eq_pw_or_cP_eq_pw {w : Pl E} (h : cP w ≠ w) : (w = pw w ∧ cP w ≠ pw (cP w)) ∨ (w ≠ pw w ∧ cP w = pw (cP w)) := by
  rw [pw_cP_eq]
  rcases power_mem_aux w with e | e
  · exact .inl ⟨e.symm, by rw [e]; exact h⟩
  · exact .inr ⟨by rw [e]; exact h.symm, e.symm⟩
theorem eV_mk (x : ArchimedeanCompletionProduct E) (f : (v : Pl E) → Fv E v) (hf) (v : Pl E) : eV v ((x, AutomorphicRepresentationsGL.FiniteAdeles₄.mk' f hf) : AdeleRingProduct E) = f v := rfl
variable (hU : Unr E)
open Classical in
def qf (w : Pl E) : E := if h : cP w = w then ((hU w h).choose : E) / ((hU w h).choose - star ((hU w h).choose : E)) else 0
theorem q_add (b : E) (h1 : b - star b ≠ 0) : b / (b - star b) + star (b / (b - star b)) = 1 := by
  rw [star_div₀, star_sub, star_star, show star b - b = -(b - star b) by ring, div_neg, ← sub_eq_add_neg, ← sub_div,
    div_self h1]
theorem localTraceOne_add_star {w : Pl E} (h : cP w = w) : qf hU w + star (qf hU w) = 1 := by
  have hb := (hU w h).choose_spec
  have h0 : star ((hU w h).choose : E) - (hU w h).choose ≠ 0 := fun e => by rw [e, map_zero] at hb; exact zero_ne_one hb
  simp only [qf, dif_pos h]
  exact q_add _ fun e => h0 (by rw [← neg_sub, e, neg_zero])
theorem valued_toCompletion₂ (w : Pl E) (x : E) : Valued.v (toV w x) = w.valuation E x :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
theorem q_norm {w : Pl E} (b : 𝓞 E) (hb : w.valuation E (star (b : E) - b) = 1) :
    ‖toV w ((b : E) / ((b : E) - star (b : E)))‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, valued_toCompletion₂, map_div₀, ← neg_sub, Valuation.map_neg, hb, div_one]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
theorem norm_toV_qf_le_one {w : Pl E} (h : cP w = w) : ‖toV w (qf hU w)‖ ≤ 1 := by
  simp only [qf, dif_pos h]; exact q_norm _ (hU w h).choose_spec
open Classical in
def fe (w : Pl E) : Fv E w := if cP w = w then toV w (qf hU w) else if w = pw w then 1 else 0
theorem norm_fe_le_one (w : Pl E) : ‖fe hU w‖ ≤ 1 := by
  unfold fe; split_ifs with h1 h2
  · exact norm_toV_qf_le_one hU h1
  · simp
  · simp
def eU : AdeleRingProduct E := ((fun w => (empty_case w).elim, fun _ => (1 / 2 : ℂ)), AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fe hU) (.of_forall (norm_fe_le_one hU)))
theorem norm_eV_eU_le_one (v : Pl E) : ‖eV v (eU hU)‖ ≤ 1 := norm_fe_le_one hU v
theorem traceOne_add_star : eU hU + star (eU hU) = 1 := by
  refine LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => (empty_case w).elim) (fun w => ?_) fun v => ?_
  · rw [map_add, eC_map_star, map_one]
    show (1 / 2 : ℂ) + star (1 / 2 : ℂ) = 1
    rw [star_div₀, star_one, star_ofNat]; norm_num
  · rw [map_add, eV_star, map_one, eU, eV_mk, eV_mk]
    by_cases h : cP v = v
    · have h' : cP (cP v) = cP v := (AutomorphyLiftingStatement.cPl_cPl v).trans h.symm
      simp only [fe, if_pos h, if_pos h']
      rw [show qf hU (cP v) = qf hU v from congrArg _ h, ← cL, completionConj_embedding, ← map_add, localTraceOne_add_star hU h, map_one]
    · have h' : cP (cP v) ≠ cP v := fun e => h (((AutomorphyLiftingStatement.cPl_cPl v).symm.trans e).symm)
      simp only [fe, if_neg h, if_neg h']
      rcases eq_pw_or_cP_eq_pw h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [if_pos e1, if_neg e2, map_zero, add_zero]
      · rw [if_neg e1, if_pos e2, map_one, zero_add]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (β δ : AdeleRingProduct E)
open Classical in
def fg (w : Pl E) : Fv E w := if cP w = w then (eV w β)⁻¹ else if w = pw w then eV w δ else 1
variable {β δ} (hβδ : δ * (β * star β) = 1) (hδ : K1 δ)
include hβδ hδ
theorem inert_norm {w : Pl E} (h : cP w = w) : ‖eV w β‖ = 1 := by
  have e := congrArg (fun z => ‖eV w z‖) hβδ
  simp only [map_mul, norm_mul, map_one, norm_one, hδ.2 w, one_mul, norm_eV_st] at e
  rw [show ‖eV (cP w) β‖ = ‖eV w β‖ by rw [h]] at e
  nlinarith [norm_nonneg (eV w β)]
theorem arch_normβ (w : AutomorphicRepresentationsGL.CP E) : ‖eC w β‖ = 1 := by
  have e := congrArg (fun z => ‖eC w z‖) hβδ
  simp only [map_mul, norm_mul, map_one, norm_one, hδ.1 w, one_mul, eC_map_star, norm_star] at e
  nlinarith [norm_nonneg (eC w β)]
theorem fg_norm (w : Pl E) : ‖fg β δ w‖ = 1 := by
  unfold fg; split_ifs with h1 h2
  · rw [norm_inv, inert_norm hβδ hδ h1, inv_one]
  · exact hδ.2 w
  · exact norm_one
def gm : AdeleRingProduct E := ((fun w => (empty_case w).elim, fun w => (eC w β)⁻¹),
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fg β δ) (.of_forall fun w => (fg_norm hβδ hδ w).le))
theorem gm_K1 : K1 (gm hβδ hδ) := ⟨fun w => by
  show ‖(eC w β)⁻¹‖ = 1
  rw [norm_inv, arch_normβ hβδ hδ, inv_one], fun w => fg_norm hβδ hδ w⟩
theorem δ_star : star δ = δ := by
  have e := congrArg star hβδ
  rw [star_mul, star_mul, star_star, star_one] at e
  have hu : IsUnit (β * star β) := IsUnit.of_mul_eq_one δ (by rw [mul_comm]; exact hβδ)
  have e1 : δ = (hu.unit⁻¹ : (AdeleRingProduct E)ˣ).val := by
    rw [← mul_one δ, ← hu.mul_val_inv, ← mul_assoc, hβδ, one_mul]
  have e2 : star δ = (hu.unit⁻¹ : (AdeleRingProduct E)ˣ).val := by
    rw [← mul_one (star δ), ← hu.mul_val_inv, ← mul_assoc, mul_comm (star δ), e, one_mul]
  rw [e2, e1]
theorem gm_mul : gm hβδ hδ * star (gm hβδ hδ) = δ := by
  refine LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => (empty_case w).elim) (fun w => ?_) fun v => ?_
  · rw [map_mul, eC_map_star]
    show (eC w β)⁻¹ * star (eC w β)⁻¹ = eC w δ
    have e := congrArg (eC w) hβδ
    rw [map_mul, map_mul, map_one, eC_map_star] at e
    rw [star_inv₀, ← mul_inv, eq_comm]
    exact eq_inv_of_mul_eq_one_left e
  · rw [map_mul, eV_star]
    show fg β δ v * DefiniteUnitaryGroup.cw (cA E) (AutomorphyLiftingStatement.cPl_cPl v) (fg β δ (cP v)) = eV v δ
    by_cases h : cP v = v
    · have h' : cP (cP v) = cP v := (AutomorphyLiftingStatement.cPl_cPl v).trans h.symm
      simp only [fg, if_pos h, if_pos h']
      rw [map_inv₀, ← eV_star, ← mul_inv, eq_comm]
      have e := congrArg (eV v) hβδ
      rw [map_mul, map_mul, map_one] at e
      exact eq_inv_of_mul_eq_one_left e
    · have h' : cP (cP v) ≠ cP v := fun e => h (((AutomorphyLiftingStatement.cPl_cPl v).symm.trans e).symm)
      simp only [fg, if_neg h, if_neg h']
      rcases eq_pw_or_cP_eq_pw h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [if_pos e1, if_neg e2, map_one, mul_one]
      · rw [if_neg e1, if_pos e2, one_mul, ← eV_star, δ_star hβδ hδ]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem diag_GL {γ : ι → AdeleRingProduct E} (h : ∀ a, K1 (γ a)) : IsUnit (diagonal γ) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_diagonal]; exact IsUnit.prod_iff.2 fun a _ => K1_unit (h a))
theorem diagonal_mem_maximalCompact₂ {γ : ι → AdeleRingProduct E} (h : ∀ a, K1 (γ a)) : (diag_GL h).unit ∈ AdelicMaximalCompact₂ E ι := by
  refine LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => (empty_case w).elim, fun w => ?_⟩, fun v => ?_⟩
  · show (diagonal γ).map (eC w) * ((diagonal γ).map (eC w))ᴴ = 1
    rw [diagonal_map (map_zero _), diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a
    rw [Pi.star_apply, RCLike.star_def, RCLike.mul_conj, (h a).1 w]; simp
  · refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a c => ?_, ?_⟩
    · show ‖eV v (diagonal γ a c)‖ ≤ 1
      rw [diagonal_apply]; split_ifs
      · exact ((h a).2 v).le
      · simp
    · show ‖(RingHom.mapMatrix (eV v) (diagonal γ)).det‖ = 1
      rw [← RingHom.map_det, det_diagonal, map_prod, norm_prod]
      exact Finset.prod_eq_one fun a _ => (h a).2 v
theorem diag_Dp (γ : ι → AdeleRingProduct E) : VanishesBelowDepth u.wt 0 (diagonal γ) := fun a c hac => diagonal_apply_ne _ (by rintro rfl; omega)
theorem τ_zero {a : ι} (h : u.wt a = 0) : u.τ a = a := u.inj (by rw [u.neg, h, neg_zero])
variable (hU : Unr E)
include hU
theorem split (b : GL ι (AdeleRingProduct E)) (hb : VanishesBelowDepth u.wt 0 b.val) (x : GL ι (AdeleRingProduct E)) (hx : x ∈ AdelicMaximalCompact₂ E ι) (hxb : x = b⁻¹ * th u b) :
    ∃ c ∈ AdelicMaximalCompact₂ E ι, VanishesBelowDepth u.wt 0 c.val ∧ x = c * (th u c)⁻¹ := by
  have bi : VanishesBelowDepth u.wt 0 (b⁻¹).val := by
    rw [Matrix.coe_units_inv]; exact Dp_inv hb ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit)
  have hx0 : VanishesBelowDepth u.wt 0 x.val := by rw [hxb]; exact bi.mul (th_Dp u hb)
  have hθ : th u x = x⁻¹ := by rw [hxb, th_mul, th_th, th_inv]; group
  set d : ι → AdeleRingProduct E := fun a => x.val a a with hd
  have dK : ∀ a, K1 (d a) := fun a => K1_diag u.inj hx hx0 a
  have xi : ∀ a, (x⁻¹).val a a * d a = 1 := fun a => Dp_unit_diag u.inj hx0 a
  have drel : ∀ a, d a = star (d (u.τ a)) := fun a => by
    have e1 : (th u x).val a a = star ((x⁻¹).val (u.τ a) (u.τ a)) := th_apply u x a a
    rw [hθ] at e1
    have e2 := congrArg star (xi (u.τ a))
    rw [star_mul, star_one, ← e1] at e2
    calc d a = d a * ((x⁻¹).val a a * star (d (u.τ a))) := by rw [mul_comm ((x⁻¹).val a a), e2, mul_one]
      _ = ((x⁻¹).val a a * d a) * star (d (u.τ a)) := by ring
      _ = _ := by rw [xi, one_mul]
  have mid : ∀ a, u.wt a = 0 → d a * (b.val a a * star (b.val a a)) = 1 := fun a ha => by
    have e1 : d a = (b⁻¹).val a a * (th u b).val a a := by
      rw [← Dp_mul_diag u.inj bi (th_Dp u hb) a]; show x.val a a = _; rw [hxb]; rfl
    have e2 : (th u b).val a a = star ((b⁻¹).val a a) := by rw [th_apply u, τ_zero u ha]
    have e3 := Dp_unit_diag u.inj hb a
    rw [e1, e2]
    calc _ = ((b⁻¹).val a a * b.val a a) * star ((b⁻¹).val a a * b.val a a) := by rw [star_mul]; ring
      _ = 1 := by rw [e3, star_one, mul_one]
  let γ : ι → AdeleRingProduct E := fun a => if h : u.wt a = 0 then gm (mid a h) (dK a) else if 0 < u.wt a then d a else 1
  have γK : ∀ a, K1 (γ a) := fun a => by
    simp only [γ]; split_ifs with h1 h2
    · exact gm_K1 _ _
    · exact dK a
    · exact ⟨fun w => by simp, fun v => by simp⟩
  have γrel : ∀ a, γ a * star (γ (u.τ a)) = d a := fun a => by
    have hn := u.neg a
    simp only [γ]
    by_cases h1 : u.wt a = 0
    · have : u.wt (u.τ a) = 0 := by rw [hn, h1, neg_zero]
      rw [dif_pos h1, dif_pos this]
      have e : u.τ a = a := τ_zero u h1
      have : ∀ t (ht : t = a) (h : u.wt t = 0), star (gm (mid t h) (dK t)) = star (gm (mid a h1) (dK a)) := by
        rintro t rfl h; rfl
      rw [this _ e (by rw [hn, h1, neg_zero]), gm_mul]
    · have h3 : u.wt (u.τ a) ≠ 0 := by rw [hn]; omega
      rw [dif_neg h1, dif_neg h3]
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · rw [if_neg (by omega), if_pos (by rw [hn]; omega), one_mul, ← drel]
      · rw [if_pos h2, if_neg (by rw [hn]; omega), star_one, mul_one]
  set cT := (diag_GL γK).unit with hcT
  have cTK : cT ∈ AdelicMaximalCompact₂ E ι := diagonal_mem_maximalCompact₂ γK
  have cTD : VanishesBelowDepth u.wt 0 cT.val := diag_Dp u γ
  have cTi : VanishesBelowDepth u.wt 0 (cT⁻¹).val := by
    rw [Matrix.coe_units_inv]; exact Dp_inv cTD ((Matrix.isUnit_iff_isUnit_det _).1 cT.isUnit)
  set x' := cT⁻¹ * x * th u cT with hx'
  have x'K : x' ∈ AdelicMaximalCompact₂ E ι := mul_mem (mul_mem (inv_mem cTK) hx) (th_mem_KK u cTK)
  have x'θ : th u x' = x'⁻¹ := by rw [hx', th_mul, th_mul, th_th, th_inv, hθ]; group
  have x'D : VanishesBelowDepth u.wt 0 x'.val := (cTi.mul hx0).mul (th_Dp u cTD)
  have x'1 : ∀ a, x'.val a a = 1 := fun a => by
    have e0 : x'.val = (cT⁻¹).val * x.val * (th u cT).val := rfl
    rw [e0, Dp_mul_diag u.inj (cTi.mul hx0) (th_Dp u cTD), Dp_mul_diag u.inj cTi hx0, th_apply u]
    have i1 := Dp_unit_diag u.inj cTD a
    have i2 := congrArg star (Dp_unit_diag u.inj cTD (u.τ a))
    have g1 : cT.val a a = γ a := diagonal_apply_eq _ _
    have g2 : cT.val (u.τ a) (u.τ a) = γ (u.τ a) := diagonal_apply_eq _ _
    rw [g1] at i1; rw [g2, star_mul, star_one] at i2
    show (cT⁻¹).val a a * d a * star ((cT⁻¹).val (u.τ a) (u.τ a)) = 1
    rw [← γrel]
    calc _ = ((cT⁻¹).val a a * γ a) * (star (γ (u.τ a)) * star ((cT⁻¹).val (u.τ a) (u.τ a))) := by ring
      _ = 1 := by rw [i1, i2, one_mul]
  have x'X : VanishesBelowDepth u.wt ((2 * u.n + 1 : ℤ) - (2 * u.n : ℕ)) (x'.val - 1) := fun a c hac => by
    rw [Matrix.sub_apply]
    by_cases h : a = c
    · subst h; rw [x'1, one_apply_eq, sub_self]
    · rw [x'D a c (by have := u.inj.ne h; push_cast at hac; omega), one_apply_ne h, sub_self]
  obtain ⟨c', c'K, c'D, e'⟩ := uni_split u (traceOne_add_star hU) (norm_eV_eU_le_one hU) (2 * u.n) x' x'K x'θ x'X (by push_cast; omega)
  refine ⟨cT * c', mul_mem cTK c'K, by simpa using cTD.mul c'D, ?_⟩
  have : x = cT * x' * (th u cT)⁻¹ := by rw [hx']; group
  rw [this, e', th_mul]; group
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem star_cont : Continuous (star : AdeleRingProduct E → AdeleRingProduct E) :=
  (continuous_star.comp continuous_fst).prodMk ((DefiniteUnitaryGroup.cont_c (cA E)).comp continuous_snd)
instance continuousStar_adele : ContinuousStar (AdeleRingProduct E) := ⟨star_cont⟩
theorem isClosed_adelicUnitaryGroup₂ : IsClosed (UG S : Set (GL ι (AdeleRingProduct E))) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
    Units.continuous_val.matrix_conjTranspose) continuous_const
theorem isCompact_unitaryAdelicMaximalCompact : IsCompact (UnitaryAdelicMaximalCompact S : Set (UG S)) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  exact isClosed_adelicUnitaryGroup₂.isClosedEmbedding_subtypeVal.isCompact_preimage (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
theorem iwasawa_decomposition_of_unramified (u : UnitaryBorelDatum S) (hU : Unr E) (g : UG S) : ∃ b, ∃ k ∈ UnitaryAdelicMaximalCompact S, Up u.wt b ∧ g = b * k := by
  obtain ⟨b, k0, hk0, hb, hg⟩ := iwasawa_decomposition_weight_order u.inj g.1
  have h1 := (mem_UG_iff_th_eq u).1 g.2
  rw [hg, th_mul] at h1
  have hx : b⁻¹ * th u b = k0 * (th u k0)⁻¹ := by
    calc b⁻¹ * th u b = b⁻¹ * (th u b * th u k0) * (th u k0)⁻¹ := by group
      _ = b⁻¹ * (b * k0) * (th u k0)⁻¹ := by rw [h1]
      _ = _ := by group
  obtain ⟨c, cK, cD, hc⟩ := split u hU b hb _ (hx ▸ mul_mem hk0 (inv_mem (th_mem_KK u hk0))) rfl
  have hbU : b * c ∈ UG S := (mem_UG_iff_th_eq u).2 (by
    rw [th_mul]
    have : th u b = b * (c * (th u c)⁻¹) := by rw [← hc]; group
    rw [this]; group)
  have hkU : c⁻¹ * k0 ∈ UG S := by
    have : c⁻¹ * k0 = (b * c)⁻¹ * g.1 := by rw [hg]; group
    rw [this]; exact mul_mem (inv_mem hbU) g.2
  refine ⟨⟨b * c, hbU⟩, ⟨c⁻¹ * k0, hkU⟩, Subgroup.mem_subgroupOf.2 (mul_mem (inv_mem cK) hk0), fun a a' h => ?_,
    Subtype.ext ?_⟩
  · exact (hb.mul cD) a a' (by omega)
  · show g.1 = b * c * (c⁻¹ * k0); rw [hg]; group
end Red
theorem iwasawaDecompositionAll_holds : IwasawaDecompositionAll := fun _ _ _ _ _ _ _ _ u hU => ⟨Red.isCompact_unitaryAdelicMaximalCompact, Red.iwasawa_decomposition_of_unramified u hU⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] (p : ι → Prop) [DecidablePred p]
def subtypeBlockMatrix (m : Matrix {a // p a} {a // p a} R) : Matrix ι ι R := fun a c =>
  if ha : p a then (if hc : p c then m ⟨a, ha⟩ ⟨c, hc⟩ else 0) else (1 : Matrix ι ι R) a c
variable {p}
theorem sum_dite_eq_sum_subtype (f : ∀ b, p b → R) : (∑ b, if hb : p b then f b hb else 0) = ∑ x : {b // p b}, f x.1 x.2 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun x : {b // ¬ p b} => if hb : p x.1 then f x.1 hb else 0)
    (fun x _ => dif_neg x.2), add_zero]
  exact Finset.sum_congr rfl fun x _ => dif_pos x.2
theorem subtypeBlockMatrix_of_not_row (m : Matrix {a // p a} {a // p a} R) {a : ι} (ha : ¬ p a) (c : ι) : subtypeBlockMatrix p m a c = (1 : Matrix ι ι R) a c :=
  dif_neg ha
theorem subtypeBlockMatrix_of_mem (m : Matrix {a // p a} {a // p a} R) {a c : ι} (ha : p a) (hc : p c) :
    subtypeBlockMatrix p m a c = m ⟨a, ha⟩ ⟨c, hc⟩ := by rw [subtypeBlockMatrix, dif_pos ha, dif_pos hc]
theorem subtypeBlockMatrix_eq_zero_of_not_col (m : Matrix {a // p a} {a // p a} R) {a c : ι} (ha : p a) (hc : ¬ p c) : subtypeBlockMatrix p m a c = 0 := by
  rw [subtypeBlockMatrix, dif_pos ha, dif_neg hc]
theorem subtypeBlockMatrix_eq_zero_of_not_row (m : Matrix {a // p a} {a // p a} R) {a c : ι} (ha : ¬ p a) (hc : p c) : subtypeBlockMatrix p m a c = 0 := by
  rw [subtypeBlockMatrix_of_not_row m ha, one_apply_ne (fun e => ha (by rw [e]; exact hc))]
theorem subtypeBlockMatrix_one : subtypeBlockMatrix p (1 : Matrix {a // p a} {a // p a} R) = 1 := Matrix.ext fun a c => by
  by_cases ha : p a
  · by_cases hc : p c
    · rw [subtypeBlockMatrix_of_mem _ ha hc, one_apply, one_apply]; simp [Subtype.ext_iff]
    · rw [subtypeBlockMatrix_eq_zero_of_not_col _ ha hc, one_apply_ne (fun e => hc (by rw [← e]; exact ha))]
  · exact subtypeBlockMatrix_of_not_row _ ha c
theorem subtypeBlockMatrix_mul_apply_of_not_row (m : Matrix {a // p a} {a // p a} R) (N : Matrix ι ι R) {a : ι} (ha : ¬ p a) (c : ι) :
    (subtypeBlockMatrix p m * N) a c = N a c := by
  rw [mul_apply]; simp_rw [subtypeBlockMatrix_of_not_row m ha, one_apply, ite_mul, one_mul, zero_mul]; simp
theorem subtypeBlockMatrix_mul (m m' : Matrix {a // p a} {a // p a} R) : subtypeBlockMatrix p (m * m') = subtypeBlockMatrix p m * subtypeBlockMatrix p m' := Matrix.ext fun a c => by
  by_cases ha : p a
  · rw [mul_apply]
    have : ∀ b, subtypeBlockMatrix p m a b * subtypeBlockMatrix p m' b c = if hb : p b then m ⟨a, ha⟩ ⟨b, hb⟩ * subtypeBlockMatrix p m' b c else 0 := fun b => by
      by_cases hb : p b
      · rw [dif_pos hb, subtypeBlockMatrix_of_mem _ ha hb]
      · rw [dif_neg hb, subtypeBlockMatrix_eq_zero_of_not_col _ ha hb, zero_mul]
    simp_rw [this]
    rw [sum_dite_eq_sum_subtype (fun b hb => m ⟨a, ha⟩ ⟨b, hb⟩ * subtypeBlockMatrix p m' b c)]
    by_cases hc : p c
    · rw [subtypeBlockMatrix_of_mem _ ha hc, mul_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [subtypeBlockMatrix_of_mem _ x.2 hc]
    · rw [subtypeBlockMatrix_eq_zero_of_not_col _ ha hc]
      exact (Finset.sum_eq_zero fun x _ => by rw [subtypeBlockMatrix_eq_zero_of_not_col _ x.2 hc, mul_zero]).symm
  · rw [subtypeBlockMatrix_mul_apply_of_not_row _ _ ha, subtypeBlockMatrix_of_not_row _ ha]
    by_cases hc : p c
    · rw [subtypeBlockMatrix_eq_zero_of_not_row _ ha hc, one_apply_ne (fun e => ha (by rw [e]; exact hc))]
    · rw [subtypeBlockMatrix_of_not_row _ ha]
theorem subtypeBlockMatrix_map {R' : Type} [CommRing R'] (f : R →+* R') (m : Matrix {a // p a} {a // p a} R) :
    (subtypeBlockMatrix p m).map f = subtypeBlockMatrix p (m.map f) := Matrix.ext fun a c => by
  simp only [Matrix.map_apply, subtypeBlockMatrix]; split_ifs <;> simp [one_apply, apply_ite f]
def subtypeBlockMonoidHom : Matrix {a // p a} {a // p a} R →* Matrix ι ι R := ⟨⟨subtypeBlockMatrix p, subtypeBlockMatrix_one⟩, subtypeBlockMatrix_mul⟩
def subtypeBlockGL : GL {a // p a} R →* GL ι R := Units.map subtypeBlockMonoidHom
theorem subtypeBlockGL_val (g : GL {a // p a} R) : (subtypeBlockGL g : GL ι R).val = subtypeBlockMatrix p g.val := rfl
theorem subtypeBlockMatrix_comm_of_disjoint {q : ι → Prop} [DecidablePred q] (hpq : ∀ a, p a → ¬ q a) (m : Matrix {a // p a} {a // p a} R)
    (m' : Matrix {a // q a} {a // q a} R) : subtypeBlockMatrix p m * subtypeBlockMatrix q m' = subtypeBlockMatrix q m' * subtypeBlockMatrix p m := Matrix.ext fun a c => by
  have key : ∀ {p q : ι → Prop} [DecidablePred p] [DecidablePred q], (∀ a, p a → ¬ q a) →
      ∀ (m : Matrix {a // p a} {a // p a} R) (m' : Matrix {a // q a} {a // q a} R) (a c : ι), p a →
      (subtypeBlockMatrix p m * subtypeBlockMatrix q m') a c = subtypeBlockMatrix p m a c := fun {p q} _ _ hpq m m' a c ha => by
    rw [mul_apply]
    have : ∀ b, subtypeBlockMatrix p m a b * subtypeBlockMatrix q m' b c = subtypeBlockMatrix p m a b * (1 : Matrix ι ι R) b c := fun b => by
      by_cases hb : p b
      · rw [subtypeBlockMatrix_of_not_row m' (hpq b hb)]
      · rw [subtypeBlockMatrix_eq_zero_of_not_col _ ha hb, zero_mul, zero_mul]
    simp_rw [this]; rw [← mul_apply, Matrix.mul_one]
  by_cases ha : p a
  · rw [key hpq m m' a c ha, subtypeBlockMatrix_mul_apply_of_not_row _ _ (hpq a ha)]
  · by_cases hq : q a
    · rw [key (fun a h h' => hpq a h' h) m' m a c hq, subtypeBlockMatrix_mul_apply_of_not_row _ _ ha]
    · rw [subtypeBlockMatrix_mul_apply_of_not_row _ _ ha, subtypeBlockMatrix_mul_apply_of_not_row _ _ hq, subtypeBlockMatrix_of_not_row _ ha, subtypeBlockMatrix_of_not_row _ hq]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨empty_case⟩
def sI (y : IdeleGroup₃ E) : IdeleGroup₃ E :=
  ((fun w => (empty_case w).elim, fun w => Units.map (starRingEnd ℂ).toMonoidHom (y.1.2 w)),
    Units.map (cA E).c.toRingHom.toMonoidHom y.2)
theorem vI_sI_eq_star (y : IdeleGroup₃ E) : ideleToAdele (sI y) = star (ideleToAdele y) :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (empty_case w).elim) (fun w => rfl) rfl
theorem ideleNorm_star (y : IdeleGroup₃ E) : abI (sI y) = abI y := by
  simp only [abI]
  congr 1
  · congr 1
    · simp
    · refine Finset.prod_congr rfl fun w _ => ?_
      show ‖(starRingEnd ℂ) (y.1.2 w : ℂ)‖ ^ 2 = _
      rw [Complex.norm_conj]
  · have : ∀ v, ‖ev v (sI y).2.val‖ = ‖ev (cP v) y.2.val‖ := fun v => by
      show ‖ev v ((cA E).c y.2.val)‖ = _
      rw [show ev v ((cA E).c y.2.val) = DefiniteUnitaryGroup.cw (cA E) (AutomorphyLiftingStatement.cPl_cPl v) (ev (cP v) y.2.val) from
        DefiniteUnitaryGroup.c_apply (cA E) (AutomorphyLiftingStatement.cPl_cPl v) y.2.val]
      exact norm_cL (AutomorphyLiftingStatement.cPl_cPl v) _
    simp_rw [this]
    exact finprod_comp_equiv (f := fun v => ‖ev v y.2.val‖) (Function.Involutive.toPerm _ (AutomorphyLiftingStatement.cPl_cPl (E := E)))
theorem LK_star_eq (x : AdeleRingProduct E) : LogIdeleNorm (star x) = LogIdeleNorm x := by
  by_cases h : ∃ y, ideleToAdele y = x
  · obtain ⟨y, rfl⟩ := h
    rw [← vI_sI_eq_star, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ideleNorm_star]
  · have h' : ¬ ∃ y, ideleToAdele y = star x := fun ⟨y, hy⟩ => h ⟨sI y, by rw [vI_sI_eq_star, hy, star_star]⟩
    rw [LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm, LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm, dif_neg h, dif_neg h']
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] [StarRing R]
  (τ : ι → ι) (hτ : Function.Involutive τ)
section
include hτ
theorem twistedAdjoint_mul_eq_one (g h : Matrix ι ι R) (hgh : g * h = 1) :
    (of fun a c => star (h (τ c) (τ a))) * (of fun a c => star (g (τ c) (τ a))) = 1 := Matrix.ext fun a c => by
  rw [mul_apply]
  simp only [of_apply]
  have : ∑ b, star (h (τ b) (τ a)) * star (g (τ c) (τ b)) = star ((g * h) (τ c) (τ a)) := by
    rw [mul_apply, star_sum]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm τ hτ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Function.Involutive.coe_toPerm, star_mul', hτ b, mul_comm]
  rw [this, hgh, one_apply, one_apply]
  by_cases e : a = c
  · subst e; simp
  · rw [if_neg (fun e' => e (hτ.injective e').symm), if_neg e, star_zero]
def thR (g : GL ι R) : GL ι R :=
  ⟨of fun a c => star ((g⁻¹).val (τ c) (τ a)), of fun a c => star (g.val (τ c) (τ a)),
    twistedAdjoint_mul_eq_one τ hτ _ _ g.mul_inv, twistedAdjoint_mul_eq_one τ hτ _ _ g.inv_mul⟩
theorem unitaryInvolution_apply (g : GL ι R) (a c) : (thR τ hτ g).val a c = star ((g⁻¹).val (τ c) (τ a)) := rfl
theorem unitaryInvolution_inv_apply (g : GL ι R) (a c) : ((thR τ hτ g)⁻¹).val a c = star (g.val (τ c) (τ a)) := rfl
theorem unitaryInvolution_mul (g h : GL ι R) : thR τ hτ (g * h) = thR τ hτ g * thR τ hτ h := Units.ext (Matrix.ext fun a c => by
  rw [unitaryInvolution_apply, Units.val_mul, mul_apply, _root_.mul_inv_rev, Units.val_mul, mul_apply, star_sum,
    ← Equiv.sum_comp (Function.Involutive.toPerm τ hτ)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.Involutive.coe_toPerm, star_mul', unitaryInvolution_apply, hτ b, mul_comm])
theorem unitaryInvolution_involutive (g : GL ι R) : thR τ hτ (thR τ hτ g) = g := Units.ext (Matrix.ext fun a c => by
  rw [unitaryInvolution_apply, unitaryInvolution_inv_apply, hτ, hτ, star_star])
theorem map_unitaryInvolution {R' : Type} [CommRing R'] [StarRing R'] (f : R →+* R') (hf : ∀ x, f (star x) = star (f x))
    (g : GL ι R) : GeneralLinearGroup.map f (thR τ hτ g) = thR τ hτ (GeneralLinearGroup.map f g) :=
  Units.ext (Matrix.ext fun a c => by
    show f (star _) = star ((GeneralLinearGroup.map f g)⁻¹.val (τ c) (τ a))
    rw [hf, ← map_inv]; rfl)
end
variable {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem th_eq (g : GL ι (AdeleRingProduct E)) : th u g = thR u.τ (ττ u) g := Units.ext (Matrix.ext fun a c => th_apply u g a c)
variable {p : ι → Prop} [DecidablePred p]
include hτ in
theorem unitaryInvolution_subtypeBlockGL (m : GL {a // p a} R) : (thR τ hτ (subtypeBlockGL m)).val =
    subtypeBlockMatrix (fun a => p (τ a)) (of fun x y => star ((m⁻¹).val ⟨τ y.1, y.2⟩ ⟨τ x.1, x.2⟩)) := Matrix.ext fun a c => by
  rw [unitaryInvolution_apply, ← map_inv, subtypeBlockGL_val]
  by_cases ha : p (τ a)
  · by_cases hc : p (τ c)
    · rw [subtypeBlockMatrix_of_mem (p := p) _ hc ha, subtypeBlockMatrix_of_mem (p := fun x => p (τ x)) _ ha hc]; rfl
    · rw [subtypeBlockMatrix_eq_zero_of_not_col (p := fun x => p (τ x)) _ ha hc, subtypeBlockMatrix_eq_zero_of_not_row (p := p) _ hc ha, star_zero]
  · rw [subtypeBlockMatrix_of_not_row (p := fun x => p (τ x)) _ ha]
    by_cases hc : p (τ c)
    · rw [subtypeBlockMatrix_eq_zero_of_not_col (p := p) _ hc ha, star_zero, one_apply_ne (fun e => ha (by rw [e]; exact hc))]
    · rw [subtypeBlockMatrix_of_not_row (p := p) _ hc, one_apply, one_apply]
      by_cases e : a = c
      · subst e; simp
      · rw [if_neg (fun e' => e (hτ.injective e').symm), if_neg e, star_zero]
end Red
end UnitaryWhittaker
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
variable {κ : Type} [Fintype κ] [DecidableEq κ] {K : Type} [Field K] [StarRing K]
  (τ : κ → κ) (wt : κ → ℤ)
def hF (v w : κ → K) : K := ∑ b, v b * star (w (τ b))
variable {τ}
theorem hF_add_l (v v' w : κ → K) : hF τ (v + v') w = hF τ v w + hF τ v' w := by
  simp only [hF, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem hF_add_r (v w w' : κ → K) : hF τ v (w + w') = hF τ v w + hF τ v w' := by
  simp only [hF, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
theorem hF_sub_l (v v' w : κ → K) : hF τ (v - v') w = hF τ v w - hF τ v' w := by
  simp only [hF, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem hF_sub_r (v w w' : κ → K) : hF τ v (w - w') = hF τ v w - hF τ v w' := by
  simp only [hF, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]
theorem hF_smul_l (c : K) (v w : κ → K) : hF τ (c • v) w = c * hF τ v w := by
  simp only [hF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem hF_smul_r (c : K) (v w : κ → K) : hF τ v (c • w) = star c * hF τ v w := by
  simp only [hF, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring
theorem hF_single_l (p : κ) (w : κ → K) : hF τ (Pi.single p 1) w = star (w (τ p)) := by
  rw [hF, Finset.sum_eq_single p (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp)]
  rw [Pi.single_eq_same, one_mul]
theorem hF_single_r (hτ : Function.Involutive τ) (q : κ) (v : κ → K) : hF τ v (Pi.single q 1) = v (τ q) := by
  rw [hF, Finset.sum_eq_single (τ q) (fun b _ h => by
    rw [Pi.single_eq_of_ne (fun e => h (by rw [← e, hτ])), star_zero, mul_zero]) (by simp)]
  rw [hτ, Pi.single_eq_same, star_one, mul_one]
theorem mul_star_eq {β : Matrix κ κ K} (h : ∀ a c, hF τ (β a) (β (τ c)) = (1 : Matrix κ κ K) a c) :
    β * (of fun a c => star (β (τ c) (τ a))) = 1 := Matrix.ext fun a c => by
  rw [mul_apply, ← h a c, hF]; rfl
variable (hτ : Function.Involutive τ) (hn : ∀ a, wt (τ a) = -wt a) (hw : Function.Injective wt)
  (hb : ∀ a, -1 ≤ wt a ∧ wt a ≤ 1) {iP jN : κ} (hi : wt iP = 1) (hj : wt jN = -1)
include hτ hn hw hb hi hj
theorem indexInvolution_pos : τ iP = jN := hw (by rw [hn, hi, hj])
theorem indexInvolution_neg : τ jN = iP := hw (by rw [hn, hj, hi]; norm_num)
theorem wt_cases (a : κ) : a = iP ∨ a = jN ∨ wt a = 0 := by
  rcases hb a with ⟨h1, h2⟩
  rcases lt_trichotomy (wt a) 0 with h | h | h
  · exact .inr (.inl (hw (by rw [hj]; omega)))
  · exact .inr (.inr h)
  · exact .inl (hw (by rw [hi]; omega))
theorem τ_m {m : κ} (hm : wt m = 0) : τ m = m := hw (by rw [hn, hm, neg_zero])
theorem m_ne_i {m : κ} (hm : wt m = 0) : m ≠ iP := fun e => by rw [e, hi] at hm; omega
theorem m_ne_j {m : κ} (hm : wt m = 0) : m ≠ jN := fun e => by rw [e, hj] at hm; omega
theorem i_ne_j : iP ≠ jN := fun e => by rw [e, hj] at hi; omega
omit hw hb hi hj in
theorem hermitianForm_single_single (p q : κ) : hF τ (Pi.single p (1 : K)) (Pi.single q 1) = if τ p = q then 1 else 0 := by
  rw [hF_single_l, Pi.single_apply]; split_ifs <;> simp
open Classical in
def wRow (x : κ → K) (a : κ) : κ → K :=
  if wt a = -1 then x
  else if x iP ≠ 0 then
    (if wt a = 1 then (star (x iP))⁻¹ • Pi.single jN 1 else Pi.single a 1 - (star (x a) * (star (x iP))⁻¹) • Pi.single jN 1)
  else (if wt a = 1 then (star (x jN))⁻¹ • Pi.single iP 1 else Pi.single a 1)
theorem iso_m {x : κ → K} (hiso : hF τ x x = 0) (hx : x iP = 0) {m : κ} (hm : wt m = 0) : x m = 0 := by
  have e : hF τ x x = x m * star (x m) := by
    rw [hF, Finset.sum_eq_single m]
    · rw [τ_m wt hτ hn hw hb hi hj hm]
    · intro b _ hbm
      rcases wt_cases wt hτ hn hw hb hi hj b with rfl | rfl | h
      · rw [hx, zero_mul]
      · rw [indexInvolution_neg wt hτ hn hw hb hi hj, hx, star_zero, mul_zero]
      · exact absurd (hw (h.trans hm.symm)) hbm
    · simp
  rw [e] at hiso
  rcases mul_eq_zero.1 hiso with h | h
  · exact h
  · exact star_eq_zero.1 h
theorem wRow_hF (x : κ → K) (hx0 : x ≠ 0) (hiso : hF τ x x = 0) (a c : κ) :
    hF τ (wRow wt (iP := iP) (jN := jN) x a) (wRow wt (iP := iP) (jN := jN) x (τ c)) = (1 : Matrix κ κ K) a c := by
  have tI := indexInvolution_pos wt hτ hn hw hb hi hj
  have tJ := indexInvolution_neg wt hτ hn hw hb hi hj
  have ij := i_ne_j wt hτ hn hw hb hi hj
  have hi' : wt iP ≠ -1 := by rw [hi]; norm_num
  have hj1 : wt jN ≠ 1 := by rw [hj]; norm_num
  have rJ : wRow wt (iP := iP) (jN := jN) x jN = x := by rw [wRow, if_pos hj]
  by_cases hx : x iP ≠ 0
  · set α := (star (x iP))⁻¹ with hα
    have sx : star (x iP) ≠ 0 := fun e => hx (star_eq_zero.1 e)
    have a1 : α * star (x iP) = 1 := inv_mul_cancel₀ sx
    have a2 : x iP * star α = 1 := by rw [hα, star_inv₀, star_star, mul_inv_cancel₀ hx]
    have rI : wRow wt (iP := iP) (jN := jN) x iP = α • Pi.single jN 1 := by rw [wRow, if_neg hi', if_pos hx, if_pos hi]
    have rM : ∀ m, wt m = 0 → wRow wt (iP := iP) (jN := jN) x m = Pi.single m 1 - (star (x m) * α) • Pi.single jN 1 :=
      fun m hm => by rw [wRow, if_neg (by rw [hm]; norm_num), if_pos hx, if_neg (by rw [hm]; norm_num)]
    have FIx : hF τ (α • (Pi.single jN 1 : κ → K)) x = 1 := by rw [hF_smul_l, hF_single_l, tJ, a1]
    have FII : hF τ (α • (Pi.single jN 1 : κ → K)) (α • (Pi.single jN 1 : κ → K)) = 0 := by
      rw [hF_smul_l, hF_smul_r, hermitianForm_single_single wt hτ hn, if_neg (by rw [tJ]; exact ij)]; ring
    have FxI : hF τ x (α • (Pi.single jN 1 : κ → K)) = 1 := by rw [hF_smul_r, hF_single_r hτ, tJ, mul_comm, a2]
    have FIM : ∀ m, wt m = 0 → hF τ (α • (Pi.single jN 1 : κ → K)) (Pi.single m 1 - (star (x m) * α) • Pi.single jN 1) = 0 :=
      fun m hm => by
        rw [hF_sub_r, hF_smul_r, hF_smul_l, hF_smul_l, hermitianForm_single_single wt hτ hn, hermitianForm_single_single wt hτ hn, tJ,
          if_neg (m_ne_i wt hτ hn hw hb hi hj hm).symm, if_neg ij]; ring
    have FxM : ∀ m, wt m = 0 → hF τ x (Pi.single m 1 - (star (x m) * α) • Pi.single jN 1) = 0 := fun m hm => by
      rw [hF_sub_r, hF_smul_r, hF_single_r hτ, hF_single_r hτ, tJ, τ_m wt hτ hn hw hb hi hj hm, star_mul',
        star_star]
      rw [show star α = (x iP)⁻¹ by rw [hα, star_inv₀, star_star], mul_assoc, inv_mul_cancel₀ hx, mul_one, sub_self]
    have FMM : ∀ m, wt m = 0 → ∀ m', wt m' = 0 → hF τ (Pi.single m 1 - (star (x m) * α) • (Pi.single jN 1 : κ → K))
        (Pi.single m' 1 - (star (x m') * α) • Pi.single jN 1) = (1 : Matrix κ κ K) m m' := fun m hm m' hm' => by
      have e : m' = m := hw (hm'.trans hm.symm)
      subst e
      rw [hF_sub_l, hF_sub_r, hF_sub_r, hF_smul_l, hF_smul_l, hF_smul_r, hF_smul_r, hermitianForm_single_single wt hτ hn,
        hermitianForm_single_single wt hτ hn, hermitianForm_single_single wt hτ hn, hermitianForm_single_single wt hτ hn, τ_m wt hτ hn hw hb hi hj hm, tJ, if_pos rfl,
        if_neg (m_ne_i wt hτ hn hw hb hi hj hm).symm, if_neg (m_ne_j wt hτ hn hw hb hi hj hm),
        if_neg ij, one_apply_eq]; ring
    have FMx : ∀ m, wt m = 0 → hF τ (Pi.single m 1 - (star (x m) * α) • (Pi.single jN 1 : κ → K)) x = 0 := fun m hm => by
      rw [hF_sub_l, hF_smul_l, hF_single_l, hF_single_l, τ_m wt hτ hn hw hb hi hj hm, tJ, hα]
      field_simp; ring
    have FMI : ∀ m, wt m = 0 → hF τ (Pi.single m 1 - (star (x m) * α) • (Pi.single jN 1 : κ → K)) (α • (Pi.single jN 1 : κ → K)) = 0 :=
      fun m hm => by
        rw [hF_smul_r, hF_sub_l, hF_smul_l, hermitianForm_single_single wt hτ hn, hermitianForm_single_single wt hτ hn, τ_m wt hτ hn hw hb hi hj hm, tJ,
          if_neg (m_ne_j wt hτ hn hw hb hi hj hm), if_neg ij]; ring
    rcases wt_cases wt hτ hn hw hb hi hj a with rfl | rfl | ha <;>
      rcases wt_cases wt hτ hn hw hb hi hj c with rfl | rfl | hc
    · rw [tI, rI, rJ, FIx, one_apply_eq]
    · rw [tJ, rI, FII, one_apply_ne ij]
    · rw [τ_m wt hτ hn hw hb hi hj hc, rI, rM c hc, FIM c hc, one_apply_ne (m_ne_i wt hτ hn hw hb hi hj hc).symm]
    · rw [tI, rJ, hiso, one_apply_ne ij.symm]
    · rw [tJ, rJ, rI, FxI, one_apply_eq]
    · rw [τ_m wt hτ hn hw hb hi hj hc, rJ, rM c hc, FxM c hc, one_apply_ne (m_ne_j wt hτ hn hw hb hi hj hc).symm]
    · rw [tI, rM a ha, rJ, FMx a ha, one_apply_ne (m_ne_i wt hτ hn hw hb hi hj ha)]
    · rw [tJ, rM a ha, rI, FMI a ha, one_apply_ne (m_ne_j wt hτ hn hw hb hi hj ha)]
    · rw [τ_m wt hτ hn hw hb hi hj hc, rM a ha, rM c hc, FMM a ha c hc]
  · push Not at hx
    have xm := fun m (hm : wt m = 0) => iso_m wt hτ hn hw hb hi hj hiso hx hm
    have xj : x jN ≠ 0 := fun e => hx0 (funext fun b => by
      rcases wt_cases wt hτ hn hw hb hi hj b with rfl | rfl | h
      · exact hx
      · exact e
      · exact xm b h)
    set α := (star (x jN))⁻¹ with hα
    have sx : star (x jN) ≠ 0 := fun e => xj (star_eq_zero.1 e)
    have rI : wRow wt (iP := iP) (jN := jN) x iP = α • Pi.single iP 1 := by
      rw [wRow, if_neg hi', if_neg (not_not.2 hx), if_pos hi]
    have rM : ∀ m, wt m = 0 → wRow wt (iP := iP) (jN := jN) x m = Pi.single m 1 :=
      fun m hm => by rw [wRow, if_neg (by rw [hm]; norm_num), if_neg (not_not.2 hx), if_neg (by rw [hm]; norm_num)]
    rcases wt_cases wt hτ hn hw hb hi hj a with rfl | rfl | ha <;>
      rcases wt_cases wt hτ hn hw hb hi hj c with rfl | rfl | hc
    · rw [tI, rI, rJ, hF_smul_l, hF_single_l, tI, one_apply_eq, hα, inv_mul_cancel₀ sx]
    · rw [tJ, rI, hF_smul_l, hF_smul_r, hermitianForm_single_single wt hτ hn, if_neg (by rw [tI]; exact ij.symm), one_apply_ne ij]; ring
    · rw [τ_m wt hτ hn hw hb hi hj hc, rI, rM c hc, hF_smul_l, hermitianForm_single_single wt hτ hn, tI,
        if_neg (m_ne_j wt hτ hn hw hb hi hj hc).symm, one_apply_ne (m_ne_i wt hτ hn hw hb hi hj hc).symm, mul_zero]
    · rw [tI, rJ, hiso, one_apply_ne ij.symm]
    · rw [tJ, rJ, rI, hF_smul_r, hF_single_r hτ, tI, one_apply_eq, hα, star_inv₀, star_star, inv_mul_cancel₀ xj]
    · rw [τ_m wt hτ hn hw hb hi hj hc, rJ, rM c hc, hF_single_r hτ, τ_m wt hτ hn hw hb hi hj hc, xm c hc,
        one_apply_ne (m_ne_j wt hτ hn hw hb hi hj hc).symm]
    · rw [tI, rM a ha, rJ, hF_single_l, τ_m wt hτ hn hw hb hi hj ha, xm a ha, star_zero,
        one_apply_ne (m_ne_i wt hτ hn hw hb hi hj ha)]
    · rw [tJ, rM a ha, rI, hF_smul_r, hermitianForm_single_single wt hτ hn, τ_m wt hτ hn hw hb hi hj ha,
        if_neg (m_ne_i wt hτ hn hw hb hi hj ha), one_apply_ne (m_ne_j wt hτ hn hw hb hi hj ha), mul_zero]
    · rw [τ_m wt hτ hn hw hb hi hj hc, rM a ha, rM c hc, hermitianForm_single_single wt hτ hn, τ_m wt hτ hn hw hb hi hj ha, one_apply]
theorem witt (x : κ → K) (hx0 : x ≠ 0) (hiso : hF τ x x = 0) :
    ∃ β : GL κ K, thR τ hτ β = β ∧ ∀ c, β.val jN c = x c := by
  let M : Matrix κ κ K := of fun a => wRow wt (iP := iP) (jN := jN) x a
  have h1 : M * (of fun a c => star (M (τ c) (τ a))) = 1 :=
    mul_star_eq (fun a c => wRow_hF wt hτ hn hw hb hi hj x hx0 hiso a c)
  let β : GL κ K := ⟨M, _, h1, mul_eq_one_comm.1 h1⟩
  refine ⟨β, ?_, fun c => by simp [β, M, wRow, hj]⟩
  have : (thR τ hτ β)⁻¹ = β⁻¹ := Units.ext (Matrix.ext fun a c => by rw [unitaryInvolution_inv_apply]; rfl)
  exact inv_injective this
end Red
end UnitaryWhittaker
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
variable {κ : Type} [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] [StarRing R] (τ : κ → κ)
def st (M : Matrix κ κ R) : Matrix κ κ R := of fun a c => star (M (τ c) (τ a))
def hG (v w : κ → R) : R := ∑ b, v b * star (w (τ b))
theorem hF_eq {K : Type} [Field K] [StarRing K] (v w : κ → K) : hF τ v w = hG τ v w := rfl
variable {τ} (hτ : Function.Involutive τ)
include hτ
theorem sum_τ (f : κ → R) : ∑ b, f (τ b) = ∑ b, f b := Equiv.sum_comp (Function.Involutive.toPerm τ hτ) f
theorem st_mul (M N : Matrix κ κ R) : st τ (M * N) = st τ N * st τ M := Matrix.ext fun a c => by
  simp only [st, of_apply, mul_apply, star_sum, star_mul']
  rw [← sum_τ hτ]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _
theorem st_st (M : Matrix κ κ R) : st τ (st τ M) = M := Matrix.ext fun a c => by simp [st, hτ a, hτ c]
theorem st_one : st τ (1 : Matrix κ κ R) = 1 := Matrix.ext fun a c => by
  simp only [st, of_apply, one_apply]
  by_cases e : a = c
  · subst e; simp
  · rw [if_neg (fun e' => e (hτ.injective e').symm), if_neg e, star_zero]
omit hτ in
theorem st_map {R' : Type} [CommRing R'] [StarRing R'] (f : R →+* R') (hf : ∀ x, f (star x) = star (f x))
    (M : Matrix κ κ R) : st τ (M.map f) = (st τ M).map f := Matrix.ext fun a c => by simp [st, hf]
theorem unitaryInvolution_eq_self_iff (g : GL κ R) : thR τ hτ g = g ↔ g.val * st τ g.val = 1 := by
  have e : ((thR τ hτ g)⁻¹).val = st τ g.val := rfl
  constructor
  · intro h; rw [← e, h, Units.mul_inv]
  · intro h
    have : (thR τ hτ g)⁻¹ = g⁻¹ := Units.ext (by
      rw [e]; exact (Matrix.inv_eq_right_inv h).symm.trans (Matrix.coe_units_inv g).symm)
    exact inv_injective this
theorem det_st (M : Matrix κ κ R) : (st τ M).det = star M.det := by
  have : st τ M = ((M.submatrix τ τ)ᵀ).map (starRingEnd R) := Matrix.ext fun a c => rfl
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose,
    show M.submatrix τ τ = M.submatrix (Function.Involutive.toPerm τ hτ) (Function.Involutive.toPerm τ hτ) from rfl,
    det_submatrix_equiv_self]; rfl
theorem det_unit_star {g : Matrix κ κ R} (h : g * st τ g = 1) : g.det * star g.det = 1 := by
  rw [← det_st hτ, ← det_mul, h, det_one]
theorem hG_mul (v w : κ → R) {h : Matrix κ κ R} (hh : h * st τ h = 1) : hG τ (v ᵥ* h) (w ᵥ* h) = hG τ v w := by
  have key : ∀ p q, ∑ b, h p b * star (h q (τ b)) = if p = τ q then 1 else 0 := fun p q => by
    have := congrFun (congrFun hh p) (τ q)
    rw [mul_apply, one_apply] at this
    rw [← this]; simp only [st, of_apply, hτ q]
  have e1 : hG τ (v ᵥ* h) (w ᵥ* h) = ∑ b, ∑ p, ∑ q, v p * star (w q) * (h p b * star (h q (τ b))) := by
    unfold hG; refine Finset.sum_congr rfl fun b _ => ?_
    simp only [vecMul, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [e1, Finset.sum_comm]
  calc _ = ∑ p, ∑ q, v p * star (w q) * ∑ b, h p b * star (h q (τ b)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
    _ = ∑ p, v p * star (w (τ p)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [key]
        rw [Finset.sum_eq_single (τ p) (fun q _ hq => by rw [if_neg (fun e => hq (by rw [e, hτ])), mul_zero])
          (by simp), if_pos (hτ p).symm, mul_one]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (dU continuous_dU IsUpperUnitriangularGL cpt_units)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
def pM (a : ι) : Prop := -1 ≤ u.wt a ∧ u.wt a ≤ 1
instance : DecidablePred (pM u) := fun a => by unfold pM; infer_instance
def τM (x : {a // pM u a}) : {a // pM u a} := ⟨u.τ x.1, by have := x.2; simp only [pM, u.neg] at *; omega⟩
theorem τM_inv : Function.Involutive (τM u) := fun x => Subtype.ext (ττ u x.1)
def middleIndexWeight (x : {a // pM u a}) : ℤ := u.wt x.1
theorem wM_injective : Function.Injective (middleIndexWeight u) := fun x y h => Subtype.ext (u.inj h)
theorem φ_star (x : E) : φK E (star x) = star (φK E x) := φK_star x
theorem star_realAdeleElement (t : ℝ) : star (eA t : AdeleRingProduct E) = eA t := by
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (empty_case w).elim) (fun w => ?_) ?_
  · rw [eC_map_star]; show star ((Real.exp t : ℂ)) = (Real.exp t : ℂ); rw [Complex.star_def, Complex.conj_ofReal]
  · show star (1 : FiniteAdeles₄ E) = 1; exact star_one _
theorem Q_mul {R : Type} [CommRing R] [StarRing R] {τ : {a // pM u a} → {a // pM u a}} (hτ : Function.Involutive τ)
    (g h : Matrix {a // pM u a} {a // pM u a} R) (hh : h * st τ h = 1) : (g * h) * st τ (g * h) = g * st τ g := by
  rw [st_mul hτ, Matrix.mul_assoc, ← Matrix.mul_assoc h, hh, Matrix.one_mul]
theorem box_cpt (R : ℝ) : IsCompact {t : {a // pM u a} → ℝ | ∀ i, |t i| ≤ R} := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset ?_ fun t ht => ?_
  · simp only [Set.setOf_forall]; exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  · exact fun i _ => abs_le.1 (ht i)
theorem exists_rational_unitary_lastRow_bounded (jN : {a // pM u a}) (hj : u.wt jN.1 = -1) (iP : {a // pM u a}) (hi : u.wt iP.1 = 1) :
    ∃ Cm : Set (AdeleRingProduct E), IsCompact Cm ∧ ∀ h : GL {a // pM u a} (AdeleRingProduct E), h.val * st (τM u) h.val = 1 →
      ∃ β : GL {a // pM u a} E, β.val * st (τM u) β.val = 1 ∧
        ∀ c, (GeneralLinearGroup.map (φK E) β * h).val jN c ∈ Cm := by
  classical
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := {a // pM u a})
  set D := adK χ
  let _ : LinearOrder {a // pM u a} := LinearOrder.lift' (fun x => -middleIndexWeight u x) (fun a b h => wM_injective u (neg_injective h))
  have top : ∀ b, b ≤ jN := fun b => by
    change -middleIndexWeight u b ≤ -middleIndexWeight u jN; have := b.2.1; simp only [middleIndexWeight, hj]; omega
  let P : LocalHarmonicAnalysis.FlathNumberField.KD D {a // pM u a} := ⟨AdelicMaximalCompact₂ E _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, fun g => by
      obtain ⟨b, k, hk, hb, e⟩ := iwasawa_decomposition_weight_order (wM_injective u) g
      exact ⟨b, k, hk, fun i j (hij : j < i) => hb i j (by change -middleIndexWeight u j < -middleIndexWeight u i at hij; omega), e⟩, hχ⟩
  obtain ⟨ω, E', c, r, hω, hE', hUT, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set KS : Set (GL {a // pM u a} (AdeleRingProduct E)) := (AdelicMaximalCompact₂ E {a // pM u a} : Set (GL {a // pM u a} (AdeleRingProduct E))) with hKS
  have hK : IsCompact KS := LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ
  set Z := (fun p : ({a // pM u a} → (AdeleRingProduct E)ˣ) × GL {a // pM u a} (AdeleRingProduct E) =>
    (p.1 jN).val * star (p.1 jN).val * hG (τM u) (p.2.val jN) (p.2.val jN)) '' (E' ×ˢ KS) with hZd
  have hZ : IsCompact Z := (hE'.prod hK).image (by
    refine ((Units.continuous_val.comp ((continuous_apply jN).comp continuous_fst)).mul
      (star_cont.comp (Units.continuous_val.comp ((continuous_apply jN).comp continuous_fst)))).mul ?_
    exact continuous_finsetSum _ fun b _ => ((Units.continuous_val.comp continuous_snd).matrix_elem _ _).mul
      (star_cont.comp ((Units.continuous_val.comp continuous_snd).matrix_elem _ _)))
  obtain ⟨Bz, hBz⟩ := D.lg.2.2 Z hZ
  have d0 : 0 < D.d := one_pos.trans_le D.d1
  set T0 := |Bz| / D.d + 1 with hT0
  have T0p : 0 < T0 := by positivity
  set R := r + Fintype.card {a // pM u a} * (T0 + |c|) + T0 + |c| with hR
  set CA := (fun p : GL {a // pM u a} (AdeleRingProduct E) × ({a // pM u a} → ℝ) × ({a // pM u a} → (AdeleRingProduct E)ˣ) ×
      GL {a // pM u a} (AdeleRingProduct E) => p.1 * aT p.2.1 * (dU p.2.2.1 * p.2.2.2)) ''
    (ω ×ˢ ({t | ∀ i, |t i| ≤ R} ×ˢ (E' ×ˢ KS))) with hCAd
  have hCA : IsCompact CA := (hω.prod ((box_cpt u R).prod (hE'.prod hK))).image (by
    exact (continuous_fst.mul (LocalHarmonicAnalysis.FlathNumberField.aT_cont.comp continuous_snd.fst)).mul
      ((continuous_dU.comp continuous_snd.snd.fst).mul continuous_snd.snd.snd))
  set QCA := (fun g : GL {a // pM u a} (AdeleRingProduct E) => g.val * st (τM u) g.val) '' CA with hQd
  have hQ : IsCompact QCA := hCA.image (Units.continuous_val.matrix_mul (continuous_matrix fun a b =>
    star_cont.comp (Units.continuous_val.matrix_elem _ _)))
  set F0 := {M : Matrix {a // pM u a} {a // pM u a} E | M.map (φK E) ∈ QCA} with hF0d
  have hF0 : F0.Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun a => univ.pi fun b => {q : E | φK E q ∈ (fun N : Matrix
      {a // pM u a} {a // pM u a} (AdeleRingProduct E) => N a b) '' QCA}) fun a => Set.Finite.pi fun b =>
        D.disc _ (hQ.image (by fun_prop))) ?_
    intro M hM
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    exact fun a b => ⟨_, hM, rfl⟩
  let dM : Matrix {a // pM u a} {a // pM u a} E → GL {a // pM u a} E := fun M =>
    if h : ∃ δ : GL {a // pM u a} E, δ.val * st (τM u) δ.val = M then h.choose else 1
  set CA' := ⋃ M ∈ F0, (fun g => (GeneralLinearGroup.map (φK E) (dM M))⁻¹ * g) '' CA with hCA'd
  have hCA' : IsCompact CA' := hF0.isCompact_biUnion fun M _ => hCA.image (continuous_const.mul continuous_id)
  set W := ⋃ c', (fun p : ({a // pM u a} → (AdeleRingProduct E)ˣ) × GL {a // pM u a} (AdeleRingProduct E) => (p.1 jN).val * p.2.val jN c') ''
    (E' ×ˢ KS) with hWd
  have hW : IsCompact W := isCompact_iUnion fun c' => (hE'.prod hK).image (by fun_prop)
  set CB := (fun p : ℝ × AdeleRingProduct E => ((algebraMap ℝ (ArchimedeanCompletionProduct E) p.1) * p.2.1, p.2.2)) '' (Icc 0 1 ×ˢ W) with hCBd
  have hCB : IsCompact CB := (isCompact_Icc.prod hW).image (by fun_prop)
  refine ⟨(⋃ c', (fun g : GL {a // pM u a} (AdeleRingProduct E) => g.val jN c') '' CA') ∪ CB,
    (isCompact_iUnion fun c' => hCA'.image (by fun_prop)).union hCB, fun h hh => ?_⟩
  have hL : D.LogDet₂ h = 0 := by
    have hdet := det_unit_star (τM_inv u) hh
    have u1 : IsUnit h.val.det := IsUnit.of_mul_eq_one _ hdet
    have u2 : IsUnit (star h.val.det) := IsUnit.of_mul_eq_one h.val.det (by rw [mul_comm]; exact hdet)
    have := D.lg.1 _ _ u1 u2
    rw [hdet, D.lg.one] at this
    show LogIdeleNorm h.val.det = 0
    have e2 : LogIdeleNorm (star h.val.det) = LogIdeleNorm h.val.det := LK_star_eq _
    change 0 = LogIdeleNorm h.val.det + LogIdeleNorm (star h.val.det) at this
    linarith
  obtain ⟨δ, u0, hu0, t, d, hd, k, hk, hroot, hsum, e⟩ := h4 h hL
  have hrow : ∀ c', (GeneralLinearGroup.map (φK E) δ * h).val jN c' = eA (t jN) * ((d jN).val * k.val jN c') := by
    intro c'
    have e' : (GeneralLinearGroup.map (φK E) δ * h) = u0 * aT t * (dU d * k) := e
    rw [e', mul_assoc, Units.val_mul, mul_apply, Finset.sum_eq_single jN]
    · rw [hUT u0 hu0 jN jN le_rfl, one_apply_eq, one_mul]
      show ((diagonal fun i => (eA (t i) : AdeleRingProduct E)) * ((diagonal fun i => (d i).val) * k.val)) jN c' = _
      rw [diagonal_mul, diagonal_mul]
    · intro b _ hb; rw [hUT u0 hu0 jN b (top b), one_apply_ne (Ne.symm hb), zero_mul]
    · simp
  by_cases ht : -T0 ≤ t jN
  ·
    have lower : ∀ i, -(T0 + |c|) ≤ t i := fun i => by
      have := hroot i jN (top i); linarith [le_abs_self c]
    have tb : ∀ i, |t i| ≤ R := fun i => by
      have s1 := Finset.single_le_sum (f := fun j => t j + (T0 + |c|)) (fun j _ => by linarith [lower j])
        (Finset.mem_univ i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1
      have := le_abs_self (∑ i, t i)
      rw [abs_le]; constructor <;> nlinarith [lower i, abs_nonneg c, T0p]
    set g0 := GeneralLinearGroup.map (φK E) δ * h with hg0
    have g0C : g0 ∈ CA := ⟨(u0, t, d, k), ⟨hu0, tb, hd, hk⟩, e.symm⟩
    set M := δ.val * st (τM u) δ.val with hM
    have hMm : M.map (φK E) = g0.val * st (τM u) g0.val := by
      rw [hg0, Units.val_mul, Q_mul u (τM_inv u) _ _ hh, hM, Matrix.map_mul, ← st_map _ φ_star]; rfl
    have MF : M ∈ F0 := ⟨g0, g0C, hMm.symm⟩
    have hex : ∃ δ' : GL {a // pM u a} E, δ'.val * st (τM u) δ'.val = M := ⟨δ, rfl⟩
    have dMs : (dM M).val * st (τM u) (dM M).val = M := by simp only [dM, dif_pos hex]; exact hex.choose_spec
    refine ⟨(dM M)⁻¹ * δ, ?_, fun c' => .inl (mem_iUnion.2 ⟨c', GeneralLinearGroup.map (φK E) ((dM M)⁻¹ * δ) * h,
      mem_iUnion₂.2 ⟨M, MF, g0, g0C, ?_⟩, rfl⟩)⟩
    · set N := dM M with hNd
      have e1 : (N⁻¹ * δ).val * st (τM u) (N⁻¹ * δ).val = (N⁻¹).val * M * st (τM u) (N⁻¹).val := by
        rw [Units.val_mul, st_mul (τM_inv u), hM]; simp only [Matrix.mul_assoc]
      rw [e1, ← dMs, ← Matrix.mul_assoc (N⁻¹).val, Units.inv_mul, Matrix.one_mul, ← st_mul (τM_inv u), Units.inv_mul,
        st_one (τM_inv u)]
    · rw [map_mul, mul_assoc, map_inv]
  · push Not at ht
    set x : {a // pM u a} → E := fun c' => δ.val jN c' with hx
    have hx0 : x ≠ 0 := fun e0 => by
      have : δ.val.det = 0 := det_eq_zero_of_row_eq_zero jN fun c' => congrFun e0 c'
      exact (Matrix.isUnit_iff_isUnit_det _).1 δ.isUnit |>.ne_zero this
    have hvec : (fun c' => φK E (x c')) ᵥ* h.val = fun c' => eA (t jN) * ((d jN).val * k.val jN c') := by
      funext c'; rw [← hrow]; rfl
    have hiso : hF (τM u) x x = 0 := by
      by_contra hq
      have eφ : φK E (hF (τM u) x x) = eA (t jN) * eA (t jN) * ((d jN).val * star (d jN).val *
          hG (τM u) (k.val jN) (k.val jN)) := by
        have e1 : φK E (hF (τM u) x x) = hG (τM u) (fun c' => φK E (x c')) (fun c' => φK E (x c')) := by
          simp only [hF, hG, map_sum, map_mul, φ_star]
        rw [e1, ← hG_mul (τM_inv u) _ _ hh, hvec]
        simp only [hG, star_mul', star_realAdeleElement, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      have zZ : (d jN).val * star (d jN).val * hG (τM u) (k.val jN) (k.val jN) ∈ Z := ⟨(d, k), ⟨hd, hk⟩, rfl⟩
      have uq : IsUnit (φK E (hF (τM u) x x)) := (IsUnit.mk0 _ hq).map _
      have ue : IsUnit (eA (t jN) * eA (t jN) : AdeleRingProduct E) := (LocalHarmonicAnalysis.FlathNumberField.e_unit _).mul (LocalHarmonicAnalysis.FlathNumberField.e_unit _)
      rw [eφ] at uq
      have uz := isUnit_of_mul_isUnit_right uq
      have l0 := D.lg.2.1 _ hq
      change D.L (φK E (hF (τM u) x x)) = 0 at l0
      rw [eφ, D.lg.1 _ _ ue uz, D.lg.1 _ _ (LocalHarmonicAnalysis.FlathNumberField.e_unit _) (LocalHarmonicAnalysis.FlathNumberField.e_unit _), D.Le] at l0
      have := hBz _ zZ uz
      have hb1 : |Bz| = D.d * (T0 - 1) := by rw [hT0]; field_simp; ring
      nlinarith [le_abs_self Bz]
    obtain ⟨β, hβ, hβx⟩ := witt (middleIndexWeight u) (τM_inv u) (fun a => by simp [middleIndexWeight, τM, u.neg]) (wM_injective u) (fun a => a.2)
      (iP := iP) (jN := jN) hi hj x hx0 hiso
    refine ⟨β, (unitaryInvolution_eq_self_iff (τM_inv u) β).1 hβ, fun c' => .inr ?_⟩
    have e3 : (GeneralLinearGroup.map (φK E) β * h).val jN c' = eA (t jN) * ((d jN).val * k.val jN c') := by
      rw [← congrFun hvec c']
      show ∑ b, φK E (β.val jN b) * h.val b c' = _
      simp only [hβx]; rfl
    rw [e3]
    refine ⟨(Real.exp (t jN), (d jN).val * k.val jN c'), ⟨⟨(Real.exp_pos _).le, ?_⟩,
      mem_iUnion.2 ⟨c', (d, k), ⟨hd, hk⟩, rfl⟩⟩, ?_⟩
    · exact Real.exp_le_one_iff.2 (by linarith)
    · show ((algebraMap ℝ (ArchimedeanCompletionProduct E) (Real.exp (t jN))) * _, _) = (eA (t jN) : AdeleRingProduct E) * _
      exact Prod.ext rfl (one_mul _).symm
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem sum_pair {R : Type} [AddCommMonoid R] {i j : ι} (hij : i ≠ j) (f : {a // a = i ∨ a = j} → R) :
    ∑ x, f x = f ⟨i, .inl rfl⟩ + f ⟨j, .inr rfl⟩ :=
  Fintype.sum_eq_add _ _ (fun e => hij (congrArg Subtype.val e)) fun x ⟨h1, h2⟩ => by
    rcases x.2 with e | e
    · exact absurd (Subtype.ext e) h1
    · exact absurd (Subtype.ext e) h2
def b2 {i j : ι} (hij : i ≠ j) {x1 : E} (hx : x1 ≠ 0) (x2 : E) : GL {a // a = i ∨ a = j} E :=
  ⟨of fun x y => if x.1 = i then (if y.1 = j then 1 else 0) else (if y.1 = i then x1 else x2),
   of fun x y => if x.1 = i then (if y.1 = i then -x2 / x1 else 1 / x1) else (if y.1 = i then 1 else 0),
   Matrix.ext fun x y => by
     rw [mul_apply, sum_pair hij]
     rcases x.2 with hx' | hx' <;> rcases y.2 with hy | hy <;>
       simp [of_apply, hx', hy, hij, hij.symm, one_apply, Subtype.ext_iff] <;> field_simp <;> ring,
   Matrix.ext fun x y => by
     rw [mul_apply, sum_pair hij]
     rcases x.2 with hx' | hx' <;> rcases y.2 with hy | hy <;>
       simp [of_apply, hx', hy, hij, hij.symm, one_apply, Subtype.ext_iff] <;> field_simp <;> ring⟩
theorem b2_i {i j : ι} (hij : i ≠ j) {x1 : E} (hx : x1 ≠ 0) (x2 : E) (y) :
    (b2 hij hx x2).val ⟨i, .inl rfl⟩ y = if y.1 = j then 1 else 0 := by simp [b2]
theorem b2_j {i j : ι} (hij : i ≠ j) {x1 : E} (hx : x1 ≠ 0) (x2 : E) (y) :
    (b2 hij hx x2).val ⟨j, .inr rfl⟩ y = if y.1 = i then x1 else x2 := by simp [b2, hij.symm]
def lv {i j : ι} (hij : i ≠ j) {x1 : E} (hx : x1 ≠ 0) (x2 : E) : GL ι E :=
  subtypeBlockGL (b2 hij hx x2) * thR u.τ (ττ u) (subtypeBlockGL (b2 hij hx x2))
variable {u}
theorem not_involution_mem_pair_of_weight_neg {i j : ι} (hi : u.wt i < 0) (hj : u.wt j < 0) (a : ι) (ha : a = i ∨ a = j) : ¬ (u.τ a = i ∨ u.τ a = j) := by
  have : u.wt a < 0 := by rcases ha with rfl | rfl <;> assumption
  rintro (e | e) <;> [have := u.neg a; have := u.neg a] <;> rw [e] at * <;> omega
theorem blkG_mul_thR_comm {i j : ι} (hij : i ≠ j) (hi : u.wt i < 0) (hj : u.wt j < 0) {x1 : E} (hx : x1 ≠ 0) (x2 : E) :
    (subtypeBlockGL (b2 hij hx x2)).val * (thR u.τ (ττ u) (subtypeBlockGL (b2 hij hx x2))).val =
      (thR u.τ (ττ u) (subtypeBlockGL (b2 hij hx x2))).val * (subtypeBlockGL (b2 hij hx x2)).val := by
  rw [unitaryInvolution_subtypeBlockGL _ (ττ u), subtypeBlockGL_val]
  exact subtypeBlockMatrix_comm_of_disjoint (not_involution_mem_pair_of_weight_neg hi hj) _ _
theorem thR_lv_eq {i j : ι} (hij : i ≠ j) (hi : u.wt i < 0) (hj : u.wt j < 0) {x1 : E} (hx : x1 ≠ 0) (x2 : E) :
    thR u.τ (ττ u) (lv u hij hx x2) = lv u hij hx x2 := by
  rw [lv, unitaryInvolution_mul u.τ (ττ u), unitaryInvolution_involutive u.τ (ττ u)]
  exact Units.ext (blkG_mul_thR_comm hij hi hj hx x2).symm
theorem leviElement_row_of_weight_neg {i j : ι} (hij : i ≠ j) (hi : u.wt i < 0) (hj : u.wt j < 0) {x1 : E} (hx : x1 ≠ 0) (x2 : E)
    {a : ι} (ha : u.wt a < 0) (c : ι) : (lv u hij hx x2).val a c = subtypeBlockMatrix (fun a => a = i ∨ a = j) (b2 hij hx x2).val a c := by
  have : (lv u hij hx x2).val = (thR u.τ (ττ u) (subtypeBlockGL (b2 hij hx x2))).val * (subtypeBlockGL (b2 hij hx x2)).val :=
    blkG_mul_thR_comm hij hi hj hx x2
  rw [this, unitaryInvolution_subtypeBlockGL _ (ττ u), subtypeBlockMatrix_mul_apply_of_not_row]; rfl
  intro h
  rcases h with e | e <;> [have := u.neg a; have := u.neg a] <;> rw [e] at this <;> omega
variable (u)
theorem chain (f : ι → ℝ) (c0 : ℝ) (hN : ∀ a a', u.wt a < 0 → u.wt a' = u.wt a - 1 → f a' ≤ f a + c0) :
    ∀ k : ℕ, ∀ a c, u.wt a < 0 → u.wt c = u.wt a - k → f c ≤ f a + k * c0 := by
  intro k
  induction k with
  | zero =>
    intro a c _ h
    have e : c = a := u.inj (by simpa using h)
    subst e; simp
  | succ k ih =>
    intro a c ha hc
    have hb := u.bd c
    obtain ⟨a', ha'⟩ := u.rng (u.wt a - 1) (by omega) (by rw [abs_le] at *; constructor <;> omega)
    have := hN a a' ha ha'
    have := ih a' c (by omega) (by rw [ha']; push_cast at hc ⊢; omega)
    push_cast; linarith
theorem chain_all (f : ι → ℝ) (c0 C0 : ℝ) (hc0 : 0 ≤ c0) (hsym : ∀ a, f (u.τ a) = -f a)
    (hN : ∀ a a', u.wt a < 0 → u.wt a' = u.wt a - 1 → f a' ≤ f a + c0) (hM : ∀ j, u.wt j = -1 → f j ≤ C0) :
    ∀ a c, u.wt c < u.wt a → f c - f a ≤ 2 * |C0| + 4 * u.n * c0 := by
  have neg : ∀ a, u.wt a < 0 → f a ≤ |C0| + u.n * c0 := fun a ha => by
    have hb := u.bd a
    obtain ⟨j, hj⟩ := u.rng (-1) (by norm_num) (by rw [abs_le] at *; constructor <;> omega)
    have := chain u f c0 hN (-1 - u.wt a).toNat j a (by omega) (by rw [hj]; omega)
    have e : ((-1 - u.wt a).toNat : ℝ) ≤ u.n := by
      have : (-1 - u.wt a).toNat ≤ u.n := by rw [abs_le] at hb; omega
      exact_mod_cast this
    nlinarith [hM j hj, le_abs_self C0]
  have mid : ∀ a, u.wt a = 0 → f a = 0 := fun a ha => by
    have := hsym a; rw [show u.τ a = a from u.inj (by rw [u.neg, ha, neg_zero])] at this; linarith
  have n0 : (0 : ℝ) ≤ u.n := Nat.cast_nonneg _
  intro a c hac
  have hba := u.bd a; have hbc := u.bd c
  rw [abs_le] at hba hbc
  rcases lt_trichotomy (u.wt a) 0 with ha | ha | ha
  · have := chain u f c0 hN (u.wt a - u.wt c).toNat a c ha (by omega)
    have e : ((u.wt a - u.wt c).toNat : ℝ) ≤ 2 * u.n := by
      have : (u.wt a - u.wt c).toNat ≤ 2 * u.n := by omega
      exact_mod_cast this
    nlinarith [abs_nonneg C0]
  · rw [mid a ha]; have := neg c (by omega); nlinarith [abs_nonneg C0]
  · have h1 := neg (u.τ a) (by rw [u.neg]; omega)
    rw [hsym] at h1
    rcases lt_trichotomy (u.wt c) 0 with hc | hc | hc
    · have := neg c hc; nlinarith [abs_nonneg C0]
    · rw [mid c hc]; nlinarith [abs_nonneg C0]
    · have := chain u f c0 hN (u.wt a - u.wt c).toNat (u.τ c) (u.τ a) (by rw [u.neg]; omega)
        (by rw [u.neg, u.neg]; omega)
      rw [hsym, hsym] at this
      have e : ((u.wt a - u.wt c).toNat : ℝ) ≤ 2 * u.n := by
        have : (u.wt a - u.wt c).toNat ≤ 2 * u.n := by omega
        exact_mod_cast this
      nlinarith [abs_nonneg C0]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem pM_involution_iff (a : ι) : pM u (u.τ a) ↔ pM u a := by simp only [pM, u.neg]; omega
theorem mul_st_eq_one_of_mem_UG {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) : b.val * st u.τ b.val = 1 := by
  have := (mem_UG_iff_th_eq u).1 hb
  rw [th_eq] at this
  exact (unitaryInvolution_eq_self_iff (ττ u) b).1 this
def mB (b : Matrix ι ι (AdeleRingProduct E)) : Matrix {a // pM u a} {a // pM u a} (AdeleRingProduct E) := fun x y => b x.1 y.1
theorem mB_mul_st_eq_one {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) (hd : VanishesBelowDepth u.wt 0 b.val) : mB u b.val * st (τM u) (mB u b.val) = 1 := by
  have h := mul_st_eq_one_of_mem_UG u hb
  refine Matrix.ext fun x y => ?_
  have e := congrFun (congrFun h x.1) y.1
  rw [mul_apply] at e
  have e1 : (1 : Matrix {a // pM u a} {a // pM u a} (AdeleRingProduct E)) x y = (1 : Matrix ι ι (AdeleRingProduct E)) x.1 y.1 := by
    rw [one_apply, one_apply]; exact if_congr Subtype.ext_iff rfl rfl
  rw [e1, ← e, mul_apply]
  have e2 : ∑ z : {a // pM u a}, mB u b.val x z * st (τM u) (mB u b.val) z y =
      ∑ z : ι, (if hz : pM u z then b.val x.1 z * star (b.val (u.τ y.1) (u.τ z)) else 0) :=
    (sum_dite_eq_sum_subtype (p := pM u) (fun w _ => b.val x.1 w * star (b.val (u.τ y.1) (u.τ w)))).symm
  rw [e2]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : pM u z
  · rw [dif_pos hz]; rfl
  · rw [dif_neg hz]
    simp only [pM, not_and_or, not_le] at hz
    rcases hz with hz | hz
    · have : b.val (u.τ y.1) (u.τ z) = 0 := hd _ _ (by rw [u.neg, u.neg]; have := y.2.1; omega)
      show 0 = b.val x.1 z * star (b.val (u.τ y.1) (u.τ z)); rw [this, star_zero, mul_zero]
    · have : b.val x.1 z = 0 := hd _ _ (by have := x.2.2; omega)
      show 0 = b.val x.1 z * star (b.val (u.τ y.1) (u.τ z)); rw [this, zero_mul]
def subBlockGL {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) (hd : VanishesBelowDepth u.wt 0 b.val) : GL {a // pM u a} (AdeleRingProduct E) :=
  ⟨mB u b.val, _, mB_mul_st_eq_one u hb hd, mul_eq_one_comm.1 (mB_mul_st_eq_one u hb hd)⟩
theorem unitaryInvolution_middleBlock (m : GL {a // pM u a} E) (hm : m.val * st (τM u) m.val = 1) :
    thR u.τ (ττ u) (subtypeBlockGL m) = subtypeBlockGL m := Units.ext (Matrix.ext fun a c => by
  have hm' := (unitaryInvolution_eq_self_iff (τM_inv u) m).2 hm
  rw [unitaryInvolution_apply u.τ (ττ u), ← map_inv, subtypeBlockGL_val, subtypeBlockGL_val]
  by_cases ha : pM u a
  · by_cases hc : pM u c
    · rw [subtypeBlockMatrix_of_mem _ ((pM_involution_iff u c).2 hc) ((pM_involution_iff u a).2 ha), subtypeBlockMatrix_of_mem _ ha hc]
      conv_rhs => rw [← hm']
      rfl
    · rw [subtypeBlockMatrix_eq_zero_of_not_col _ ha hc, subtypeBlockMatrix_eq_zero_of_not_row _ (fun h => hc ((pM_involution_iff u c).1 h)) ((pM_involution_iff u a).2 ha), star_zero]
  · rw [subtypeBlockMatrix_of_not_row _ ha]
    by_cases hc : pM u c
    · rw [subtypeBlockMatrix_eq_zero_of_not_col _ ((pM_involution_iff u c).2 hc) (fun h => ha ((pM_involution_iff u a).1 h)), star_zero,
        one_apply_ne (fun e => ha (by rw [e]; exact hc))]
    · rw [subtypeBlockMatrix_of_not_row _ (fun h => hc ((pM_involution_iff u c).1 h)), one_apply, one_apply]
      by_cases e : a = c
      · subst e; simp
      · rw [if_neg (fun e' => e (u.inj (by rw [← neg_inj, ← u.neg, ← u.neg, e']))), if_neg e, star_zero])
theorem middleBlock_mem_unitaryGroup (m : GL {a // pM u a} E) (hm : m.val * st (τM u) m.val = 1) :
    GeneralLinearGroup.map (φK E) (subtypeBlockGL m) ∈ UG S := by
  rw [mem_UG_iff_th_eq u, th_eq, ← map_unitaryInvolution _ (ττ u) _ φK_star, unitaryInvolution_middleBlock u m hm]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem midMove : ∃ B4 : ℝ, ∀ j : ι, u.wt j = -1 → ∀ b : GL ι (AdeleRingProduct E), b ∈ UG S → VanishesBelowDepth u.wt 0 b.val →
    ∃ β : GL ι E, GeneralLinearGroup.map (φK E) β ∈ UG S ∧ (∀ a c, ¬ pM u a → β.val a c = (1 : Matrix ι ι E) a c) ∧
      ∀ k : GL ι (AdeleRingProduct E), k ∈ AdelicMaximalCompact₂ E ι → (∀ c, u.wt c < -1 → k.val c j = 0) →
        IsUnit (∑ c, (GeneralLinearGroup.map (φK E) β * b).val j c * k.val c j) →
        LogIdeleNorm (∑ c, (GeneralLinearGroup.map (φK E) β * b).val j c * k.val c j) ≤ B4 := by
  classical
  by_cases hex : ∃ j : ι, u.wt j = -1
  swap
  · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hex⟩
  obtain ⟨j0, hj0⟩ := hex
  have hb0 := u.bd j0
  obtain ⟨i0, hi0⟩ := u.rng 1 (by norm_num) (by rw [hj0] at hb0; simpa using hb0)
  have pj : pM u j0 := by simp [pM, hj0]
  have pi : pM u i0 := by simp [pM, hi0]
  obtain ⟨Cm, hCm, hmah⟩ := exists_rational_unitary_lastRow_bounded u ⟨j0, pj⟩ hj0 ⟨i0, pi⟩ hi0
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  set C := ⋃ a, ⋃ c, (fun k : GL ι (AdeleRingProduct E) => k.val a c) '' (AdelicMaximalCompact₂ E ι : Set (GL ι (AdeleRingProduct E))) with hCd
  have hC : IsCompact C := isCompact_iUnion fun a => isCompact_iUnion fun c =>
    (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ).image (Units.continuous_val.matrix_elem a c)
  set W4 := (fun p : ({a // pM u a} → AdeleRingProduct E) × ({a // pM u a} → AdeleRingProduct E) => ∑ c, p.1 c * p.2 c) ''
    ((univ.pi fun _ => Cm) ×ˢ (univ.pi fun _ => C)) with hW4d
  have hW4 : IsCompact W4 := ((isCompact_univ_pi fun _ => hCm).prod (isCompact_univ_pi fun _ => hC)).image
    (by fun_prop)
  obtain ⟨B4, hB4⟩ := (adK χ).lg.2.2 W4 hW4
  refine ⟨B4, fun j hj b hb hd => ?_⟩
  obtain rfl : j = j0 := u.inj (hj.trans hj0.symm)
  obtain ⟨βM, hβM, hrow⟩ := hmah (subBlockGL u hb hd) (mB_mul_st_eq_one u hb hd)
  refine ⟨subtypeBlockGL βM, middleBlock_mem_unitaryGroup u βM hβM, fun a c ha => subtypeBlockMatrix_of_not_row _ ha c, fun k hk hk0 hu => hB4 _ ?_ hu⟩
  refine ⟨(fun c => (GeneralLinearGroup.map (φK E) βM * subBlockGL u hb hd).val ⟨j, pj⟩ c, fun c => k.val c.1 j),
    ⟨fun c _ => hrow c, fun c _ => mem_iUnion.2 ⟨c.1, mem_iUnion.2 ⟨j, k, hk, rfl⟩⟩⟩, ?_⟩
  have row : ∀ c : ι, (GeneralLinearGroup.map (φK E) (subtypeBlockGL βM) * b).val j c =
      ∑ a : {a // pM u a}, φK E (βM.val ⟨j, pj⟩ a) * b.val a.1 c := fun c => by
    rw [Units.val_mul, mul_apply]
    rw [← sum_dite_eq_sum_subtype (p := pM u) (fun a _ => φK E (βM.val ⟨j, pj⟩ ⟨a, ‹_›⟩) * b.val a c)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : pM u a
    · rw [dif_pos ha]; show φK E (subtypeBlockMatrix _ βM.val j a) * _ = _; rw [subtypeBlockMatrix_of_mem _ pj ha]
    · rw [dif_neg ha]; show φK E (subtypeBlockMatrix _ βM.val j a) * _ = _; rw [subtypeBlockMatrix_eq_zero_of_not_col _ pj ha, map_zero, zero_mul]
  simp only
  rw [← sum_dite_eq_sum_subtype (p := pM u) (fun c _ => (GeneralLinearGroup.map (φK E) βM * subBlockGL u hb hd).val ⟨j, pj⟩ ⟨c, ‹_›⟩ *
    k.val c j)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : pM u c
  · rw [dif_pos hc, row]; rfl
  · rw [dif_neg hc]
    simp only [pM, not_and_or, not_le] at hc
    rcases hc with hc | hc
    · rw [hk0 c hc, mul_zero]
    · rw [row, Finset.sum_eq_zero fun a _ => by rw [hd a.1 c (by have := a.2.2; omega), mul_zero], zero_mul]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (DiagonalLogSum Blk up_unit up_blk)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem rat_U {β : GL ι E} (h : thR u.τ (ττ u) β = β) : GeneralLinearGroup.map (φK E) β ∈ UG S := by
  rw [mem_UG_iff_th_eq u, th_eq, ← map_unitaryInvolution _ (ττ u) _ φK_star, h]
theorem diag_sym {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) (hd : VanishesBelowDepth u.wt 0 b.val) (a : ι) :
    b.val a a * star (b.val (u.τ a) (u.τ a)) = 1 := by
  have h1 : (th u b).val a a = b.val a a := by rw [(mem_UG_iff_th_eq u).1 hb]
  rw [th_apply] at h1
  have h2 := congrArg star (Dp_unit_diag u.inj hd (u.τ a))
  rw [star_mul, star_one, h1] at h2
  rw [mul_comm]; exact h2
theorem L_sym {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) (hd : VanishesBelowDepth u.wt 0 b.val) (a : ι)
    (hu : ∀ c, IsUnit (b.val c c)) : LogIdeleNorm (b.val (u.τ a) (u.τ a)) = -LogIdeleNorm (b.val a a) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  have lg := (adK χ).lg
  have u2 : IsUnit (star (b.val (u.τ a) (u.τ a))) := (hu _).star
  have := lg.1 _ _ (hu a) u2
  rw [diag_sym u hb hd, lg.one] at this
  change 0 = LogIdeleNorm (b.val a a) + LogIdeleNorm (star (b.val (u.τ a) (u.τ a))) at this
  rw [LK_star_eq] at this; linarith
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (DiagonalLogSum Blk up_unit up_blk)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT eU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem pot (hU : Unr E) : ∃ C0 : ℝ, ∀ g : GL ι (AdeleRingProduct E), g ∈ UG S → ∃ γ : GL ι E,
    GeneralLinearGroup.map (φK E) γ ∈ UG S ∧ ∃ b k, k ∈ AdelicMaximalCompact₂ E ι ∧ k ∈ UG S ∧ b ∈ UG S ∧ VanishesBelowDepth u.wt 0 b.val ∧
      GeneralLinearGroup.map (φK E) γ * g = b * k ∧
        ∀ a c, u.wt c < u.wt a → LogIdeleNorm (b.val c c) - LogIdeleNorm (b.val a a) ≤ C0 := by
  classical
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  set D := adK χ
  let _ : LinearOrder ι := LinearOrder.lift' (fun i => -u.wt i) (fun a b h => u.inj (neg_injective h))
  have lt_iff : ∀ a b : ι, a < b ↔ u.wt b < u.wt a := fun a b => by
    show -u.wt a < -u.wt b ↔ _; omega
  have upD : ∀ {M : Matrix ι ι (AdeleRingProduct E)}, VanishesBelowDepth u.wt 0 M → M.IsUpperTriangular := fun {M} h i j hij =>
    h i j (by have := (lt_iff j i).1 hij; omega)
  have iw : ∀ g : GL ι (AdeleRingProduct E), g ∈ UG S → ∃ b k, k ∈ AdelicMaximalCompact₂ E ι ∧ k ∈ UG S ∧ b ∈ UG S ∧ VanishesBelowDepth u.wt 0 b.val ∧ g = b * k :=
    fun g hg => by
      obtain ⟨b, k, hk, hb, e⟩ := iwasawa_decomposition_of_unramified u hU ⟨g, hg⟩
      exact ⟨b.1, k.1, Subgroup.mem_subgroupOf.1 hk, k.2, b.2, fun a c h => hb a c (by omega),
        congrArg Subtype.val e⟩
  set C := ⋃ a, ⋃ c, (fun k : GL ι (AdeleRingProduct E) => k.val a c) '' (AdelicMaximalCompact₂ E ι : Set (GL ι (AdeleRingProduct E))) with hCd
  have hC : IsCompact C := isCompact_iUnion fun a => isCompact_iUnion fun c =>
    (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ).image (Units.continuous_val.matrix_elem a c)
  have hKC : ∀ k ∈ AdelicMaximalCompact₂ E ι, ∀ a c, k.val a c ∈ C := fun k hk a c => mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨c, k, hk, rfl⟩⟩
  have p1 : ∀ l a c : ι, l ≤ a → ¬ l ≤ c → c < a := fun l a c x y => (not_le.1 y).trans_le x
  have p2 : ∀ l a c : ι, l < a → ¬ l < c → c < a := fun l a c x y => (not_lt.1 y).trans_lt x
  choose B1 h1 using fun l : ι => D.lg.step hC (p1 l)
  choose B2 h2 using fun l : ι => D.lg.step hC (p2 l)
  obtain ⟨Q, hQ, hMk⟩ := D.minkowskiRankTwo_data
  obtain ⟨B3, h3⟩ := D.lg.2.2 _ (((hQ.prod hC).prod (hQ.prod hC)).image
    (f := fun x : (AdeleRingProduct E × AdeleRingProduct E) × (AdeleRingProduct E × AdeleRingProduct E) => x.1.1 * x.1.2 + x.2.1 * x.2.2) (by fun_prop))
  set M := ∑ l, |B1 l| + ∑ l, |B2 l| + B3 + 1 with eM
  obtain ⟨cM, hcM⟩ := hMk M
  obtain ⟨B4, h4⟩ := midMove u
  set CM := B4 + ∑ l, |B1 l| + ∑ l, |B2 l| + 1 with eCM
  refine ⟨2 * |CM| + 4 * u.n * |cM|, fun g hg => ?_⟩
  choose B0 h0 using fun l : ι => D.lg.low hC (p1 l) g
  let Φ : GL ι (AdeleRingProduct E) → ℝ := fun b => ∑ l, if u.wt l < 0 then DiagonalLogSum D.L (l ≤ ·) b else 0
  let Sset : Set ℝ := {r | ∃ γ : GL ι E, GeneralLinearGroup.map (φK E) γ ∈ UG S ∧ ∃ b, ∃ k ∈ AdelicMaximalCompact₂ E ι, k ∈ UG S ∧
      VanishesBelowDepth u.wt 0 b.val ∧ GeneralLinearGroup.map (φK E) γ * g = b * k ∧ r = Φ b}
  have Sb : BddBelow Sset := ⟨∑ l, (if u.wt l < 0 then -B0 l else 0), by
    rintro _ ⟨γ, -, b, k, hk, -, hb, e, rfl⟩
    exact Finset.sum_le_sum fun l _ => by
      split_ifs
      · exact h0 l γ b k (hKC k hk) (upD hb) e
      · exact le_rfl⟩
  have Sn : Sset.Nonempty := by
    obtain ⟨b, k, hk, hkU, -, hb, e⟩ := iw g hg
    exact ⟨_, 1, by simp, b, k, hk, hkU, hb, by simpa using e, rfl⟩
  obtain ⟨_, ⟨γ, hγ, b, k, hk, hkU, hb, e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt Sn (lt_add_one _)
  have hbU : b ∈ UG S := by
    have : b = GeneralLinearGroup.map (φK E) γ * g * k⁻¹ := by rw [e]; group
    rw [this]; exact mul_mem (mul_mem hγ hg) (inv_mem hkU)
  refine ⟨γ, hγ, b, k, hk, hkU, hbU, hb, e, ?_⟩
  have noMove : ∀ β : GL ι E, GeneralLinearGroup.map (φK E) β ∈ UG S → ∀ b' k', k' ∈ AdelicMaximalCompact₂ E ι → k' ∈ UG S →
      VanishesBelowDepth u.wt 0 b'.val → GeneralLinearGroup.map (φK E) β * b = b' * k' → Φ b < Φ b' + 1 := by
    intro β hβ b' k' hk' hk'U hb' e'
    have := csInf_le Sb ⟨β * γ, by rw [map_mul]; exact mul_mem hβ hγ, b', k' * k, mul_mem hk' hk, mul_mem hk'U hkU,
      hb', by rw [map_mul, mul_assoc, e, ← mul_assoc, e', mul_assoc], rfl⟩
    linarith
  have sp : ∀ (j : ι) (x : GL ι (AdeleRingProduct E)), DiagonalLogSum D.L (j ≤ ·) x = D.L (x.val j j) + DiagonalLogSum D.L (j < ·) x := fun j x => by
    rw [DiagonalLogSum, DiagonalLogSum, ← Finset.sum_ite_eq_of_mem Finset.univ j (fun a => D.L (x.val a a)) (Finset.mem_univ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy j a with o | o | o
    · simp [o, o.le, o.ne]
    · simp [o]
    · simp [o.ne', not_le.2 o, not_lt.2 o.le]
  have hsum : ∀ (j : ι) (b' : GL ι (AdeleRingProduct E)), u.wt j < 0 → (∀ l, l ≠ j → u.wt l < 0 →
      DiagonalLogSum D.L (l ≤ ·) b' ≤ DiagonalLogSum D.L (l ≤ ·) b + |B1 l|) → DiagonalLogSum D.L (j ≤ ·) b' ≤ DiagonalLogSum D.L (j ≤ ·) b + |B1 j| - 1 -
        (∑ l, |B1 l|) → Φ b' ≤ Φ b - 1 := fun j b' hj hl hjj => by
    have : ∀ l, (if u.wt l < 0 then DiagonalLogSum D.L (l ≤ ·) b' else 0) ≤ (if u.wt l < 0 then DiagonalLogSum D.L (l ≤ ·) b else 0) +
        |B1 l| - if l = j then 1 + ∑ l, |B1 l| else 0 := fun l => by
      by_cases e : l = j
      · subst e; rw [if_pos hj, if_pos hj, if_pos rfl]; linarith
      · rw [if_neg e]
        split_ifs with hl'
        · linarith [hl l e hl']
        · linarith [abs_nonneg (B1 l)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at s
    show (∑ l, if u.wt l < 0 then DiagonalLogSum D.L (l ≤ ·) b' else 0) ≤ (∑ l, if u.wt l < 0 then DiagonalLogSum D.L (l ≤ ·) b else 0) - 1
    linarith
  have B2s : ∀ j, B2 j ≤ ∑ l, |B2 l| := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |B2 l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have claimM : ∀ j, u.wt j = -1 → LogIdeleNorm (b.val j j) ≤ CM := by
    intro j hj
    by_contra! hlt
    obtain ⟨β, hβ, hβ1, hβb⟩ := h4 j hj b hbU hb
    obtain ⟨b', k', hk', hk'U, -, hb', e'⟩ := iw _ (mul_mem hβ hbU)
    have e1 : b'.val = β.val.map (φK E) * (b.val * (k'⁻¹).val) := by
      rw [← Units.val_mul, ← mul_inv_eq_iff_eq_mul.2 e', mul_assoc]; rfl
    have hκ := hKC _ (inv_mem hk')
    have βj : Blk (j < ·) β.val := fun a c x y => by
      have := (lt_iff j a).1 x
      rw [hβ1 a c (by intro h; simp only [pM] at h; omega), one_apply_ne]
      rintro rfl; exact y x
    have κb : Blk (j < ·) (k'⁻¹).val := by
      have : Blk (j < ·) (GeneralLinearGroup.map (φK E) β * b).val :=
        Blk.mul (fun a c x y => by simp [βj a c x y]) (up_blk (p2 j) (upD hb))
      rw [show k'⁻¹ = (GeneralLinearGroup.map (φK E) β * b)⁻¹ * b' by rw [e']; group]
      exact this.inv.mul (up_blk (p2 j) (upD hb'))
    have bjj : b'.val j j = ∑ c, (GeneralLinearGroup.map (φK E) β * b).val j c * (k'⁻¹).val c j := by
      rw [show b' = GeneralLinearGroup.map (φK E) β * b * k'⁻¹ by rw [e']; group, Units.val_mul, mul_apply]
    have l1 : D.L (b'.val j j) ≤ B4 := by
      rw [bjj]
      exact hβb _ (inv_mem hk') (fun c hc => κb c j ((lt_iff j c).2 (by omega)) (lt_irrefl j))
        (bjj ▸ up_unit (upD hb') j)
    have l2 := h2 j β.val b b' _ hκ (upD hb) (upD hb') βj e1
    have hl : ∀ l, l ≠ j → u.wt l < 0 → DiagonalLogSum D.L (l ≤ ·) b' ≤ DiagonalLogSum D.L (l ≤ ·) b + |B1 l| := fun l hl hl0 => by
      have hl2 : u.wt l ≤ -2 := by
        have : u.wt l ≠ -1 := fun e => hl (u.inj (e.trans hj.symm))
        omega
      have := h1 l β.val b b' _ hκ (upD hb) (upD hb') (fun a c x y => by
        have hxa : u.wt a ≤ u.wt l := by have : -u.wt l ≤ -u.wt a := x; omega
        rw [hβ1 a c (by intro h; simp only [pM] at h; omega), one_apply_ne]
        rintro rfl; exact y x) e1
      linarith [le_abs_self (B1 l)]
    have hjj : DiagonalLogSum D.L (j ≤ ·) b' ≤ DiagonalLogSum D.L (j ≤ ·) b + |B1 j| - 1 - ∑ l, |B1 l| := by
      rw [sp, sp]
      have : D.L (b.val j j) = LogIdeleNorm (b.val j j) := rfl
      linarith [B2s j, abs_nonneg (B1 j)]
    have := hsum j b' (by omega) hl hjj
    have := noMove β hβ b' k' hk' hk'U hb' e'
    linarith
  have claimN : ∀ i j, u.wt i < 0 → u.wt j = u.wt i - 1 → LogIdeleNorm (b.val j j) ≤ LogIdeleNorm (b.val i i) + cM := by
    intro i j hi hj
    by_contra! hlt
    have hij : i < j := (lt_iff i j).2 (by omega)
    have hcov : ∀ z, i < z → z < j → False := fun z h1 h2 => by
      rw [lt_iff] at h1 h2; omega
    have hne : i ≠ j := hij.ne
    have hj0 : u.wt j < 0 := by omega
    obtain ⟨x1, x2, x0, s, su, sl, q1, hq1, q2, hq2, f1, f2⟩ :=
      hcM _ _ (b.val i j) (up_unit (upD hb) i) (up_unit (upD hb) j) (by change LogIdeleNorm _ ≤ LogIdeleNorm _ - cM; linarith)
    set β := lv u hne x0 x2 with hβd
    have hβ : GeneralLinearGroup.map (φK E) β ∈ UG S := rat_U u (thR_lv_eq hne hi hj0 x0 x2)
    have rowN : ∀ a c, u.wt a < 0 → β.val a c = subtypeBlockMatrix (fun a => a = i ∨ a = j) (b2 hne x0 x2).val a c :=
      fun a c ha => leviElement_row_of_weight_neg hne hi hj0 x0 x2 ha c
    have β1 : ∀ c, β.val j c = (if c = i then x1 else 0) + (if c = j then x2 else 0) := fun c => by
      rw [rowN j c hj0]
      by_cases hc : c = i ∨ c = j
      · rw [subtypeBlockMatrix_of_mem (p := fun a => a = i ∨ a = j) _ (.inr rfl) hc, b2_j]
        rcases hc with rfl | rfl
        · simp [hne]
        · simp [hne.symm]
      · rw [subtypeBlockMatrix_eq_zero_of_not_col (p := fun a => a = i ∨ a = j) _ (.inr rfl) hc]; push Not at hc; simp [hc.1, hc.2]
    have βout : ∀ a c, u.wt a < 0 → a ≠ i → a ≠ j → β.val a c = (1 : Matrix ι ι E) a c := fun a c ha h1 h2 => by
      rw [rowN a c ha, subtypeBlockMatrix_of_not_row (p := fun a => a = i ∨ a = j) _ (by push Not; exact ⟨h1, h2⟩)]
    have βi : ∀ c, β.val i c = if c = j then 1 else 0 := fun c => by
      rw [rowN i c hi]
      by_cases hc : c = i ∨ c = j
      · rw [subtypeBlockMatrix_of_mem (p := fun a => a = i ∨ a = j) _ (.inl rfl) hc, b2_i]
      · rw [subtypeBlockMatrix_eq_zero_of_not_col (p := fun a => a = i ∨ a = j) _ (.inl rfl) hc]; push Not at hc; simp [hc.2]
    obtain ⟨b', k', hk', hk'U, -, hb', e'⟩ := iw _ (mul_mem hβ hbU)
    have e1 : b'.val = β.val.map (φK E) * (b.val * (k'⁻¹).val) := by
      rw [← Units.val_mul, ← mul_inv_eq_iff_eq_mul.2 e', mul_assoc]; rfl
    have hκ := hKC _ (inv_mem hk')
    have βj : Blk (j < ·) β.val := fun a c x y => by
      have ha : u.wt a < u.wt j := (lt_iff j a).1 x
      rw [βout a c (by omega) (fun e => by rw [e] at ha; omega) (fun e => by rw [e] at ha; omega), one_apply_ne]
      rintro rfl; exact y x
    have κb : Blk (j < ·) (k'⁻¹).val := by
      have : Blk (j < ·) (GeneralLinearGroup.map (φK E) β * b).val :=
        Blk.mul (fun a c x y => by simp [βj a c x y]) (up_blk (p2 j) (upD hb))
      rw [show k'⁻¹ = (GeneralLinearGroup.map (φK E) β * b)⁻¹ * b' by rw [e']; group]
      exact this.inv.mul (up_blk (p2 j) (upD hb'))
    have e2 : b'.val j j = s * (q1 * (k'⁻¹).val i j + q2 * (k'⁻¹).val j j) := by
      have r : ∀ c, (β.val.map (φK E) * b.val) j c = φK E x1 * b.val i c + φK E x2 * b.val j c := fun c => by
        simp [mul_apply, β1, add_mul, Finset.sum_add_distrib, apply_ite (φK E)]
      rw [e1, ← Matrix.mul_assoc, mul_apply, Finset.sum_eq_add i j hne _ (by simp) (by simp), r, r, (upD hb) hij,
        mul_zero, add_zero]
      · change (φK E x1 * b.val i i) * _ + (φK E x1 * b.val i j + φK E x2 * b.val j j) * _ = _
        have f1' : φK E x1 * b.val i i = s * q1 := f1
        have f2' : φK E x1 * b.val i j + φK E x2 * b.val j j = s * q2 := f2
        rw [f1', f2']; ring
      · intro c _ ⟨c1, c2⟩
        rcases lt_or_gt_of_ne c2 with c3 | c3
        · have ci : c < i := lt_of_le_of_ne (not_lt.1 fun h => hcov c h c3) c1
          rw [r, (upD hb) ci, (upD hb) c3]; simp
        · rw [κb c j c3 (lt_irrefl _), mul_zero]
    have u0 := up_unit (upD hb') j
    rw [e2] at u0
    have u' := isUnit_of_mul_isUnit_right u0
    have l1 : D.L (b'.val j j) ≤ D.L (b.val j j) - M + B3 := by
      rw [e2, D.lg.1 _ _ su u']
      have : D.L (q1 * (k'⁻¹).val i j + q2 * (k'⁻¹).val j j) ≤ B3 :=
        h3 _ ⟨((q1, _), (q2, _)), ⟨⟨hq1, hκ i j⟩, hq2, hκ j j⟩, rfl⟩ u'
      linarith
    have l2 := h2 j β.val b b' _ hκ (upD hb) (upD hb') βj e1
    have hl : ∀ l, l ≠ j → u.wt l < 0 → DiagonalLogSum D.L (l ≤ ·) b' ≤ DiagonalLogSum D.L (l ≤ ·) b + |B1 l| := fun l hl hl0 => by
      have := h1 l β.val b b' _ hκ (upD hb) (upD hb') (fun a c x y => by
        have cl : c < l := not_le.1 y
        have hxa : u.wt a ≤ u.wt l := by have : -u.wt l ≤ -u.wt a := x; omega
        by_cases hai : a = i
        · subst hai; rw [βi, if_neg]; rintro rfl; exact absurd (cl.trans_le x) (not_lt.2 hij.le)
        by_cases haj : a = j
        · subst haj
          have lj : l < a := lt_of_le_of_ne x hl
          have li : l ≤ i := not_lt.1 fun h => hcov l h lj
          rw [β1, if_neg (fun e => by rw [e] at cl; exact absurd cl (not_lt.2 li)),
            if_neg (fun e => by rw [e] at cl; exact absurd cl (not_lt.2 lj.le)), add_zero]
        · rw [βout a c (by omega) hai haj, one_apply_ne (fun e => by rw [e] at x; exact absurd cl (not_lt.2 x))]) e1
      linarith [le_abs_self (B1 l)]
    have hjj : DiagonalLogSum D.L (j ≤ ·) b' ≤ DiagonalLogSum D.L (j ≤ ·) b + |B1 j| - 1 - ∑ l, |B1 l| := by
      rw [sp, sp]
      linarith [B2s j, abs_nonneg (B1 j)]
    have := hsum j b' hj0 hl hjj
    have := noMove β hβ b' k' hk' hk'U hb' e'
    linarith
  have hu : ∀ c, IsUnit (b.val c c) := fun c => up_unit (upD hb) c
  exact chain_all u (fun a => LogIdeleNorm (b.val a a)) |cM| CM (abs_nonneg _) (fun a => L_sym u hbU hb a hu)
    (fun a a' ha ha' => (claimN a a' ha ha').trans (by linarith [le_abs_self cM])) claimM
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (cpt_units)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem eUc_cont : Continuous (LocalHarmonicAnalysis.FlathNumberField.eU : ℝ → (AdeleRingProduct E)ˣ) :=
  Units.continuous_iff.2 ⟨LocalHarmonicAnalysis.FlathNumberField.e_cont, LocalHarmonicAnalysis.FlathNumberField.e_cont.comp continuous_neg⟩
theorem aniso : ∃ C1 : Set (AdeleRingProduct E)ˣ, IsCompact C1 ∧ ∀ z : (AdeleRingProduct E)ˣ, z.val * star z.val = 1 →
    ∃ ε : E, ε * star ε = 1 ∧ ∃ c ∈ C1, z.val = φK E ε * c.val := by
  classical
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := Unit)
  set D := adK χ
  obtain ⟨Cid, hCid, hid⟩ := D.idele
  set Cu := {c : (AdeleRingProduct E)ˣ | c.val ∈ Cid ∧ (c⁻¹).val ∈ Cid} with hCud
  have hCu : IsCompact Cu := cpt_units hCid
  obtain ⟨B, hB⟩ := D.lg.2.2 Cid hCid
  have d0 : 0 < D.d := one_pos.trans_le D.d1
  set T := |B| / D.d with hT
  set K2 := (fun p : ℝ × (AdeleRingProduct E)ˣ => eA (-2 * p.1) * ((p.2⁻¹).val * star (p.2⁻¹).val)) '' (Icc (-T) T ×ˢ Cu) with hK2d
  have hK2 : IsCompact K2 := (isCompact_Icc.prod hCu).image (by
    refine (LocalHarmonicAnalysis.FlathNumberField.e_cont.comp (continuous_const.mul continuous_fst)).mul
      ((Units.continuous_coe_inv.comp continuous_snd).mul (star_cont.comp (Units.continuous_coe_inv.comp continuous_snd))))
  set F1 := {y : E | φK E y ∈ K2} with hF1d
  have hF1 : F1.Finite := D.disc _ hK2
  let qy : E → E := fun y => if h : ∃ q : E, q ≠ 0 ∧ q * star q = y then h.choose else 1
  have qy0 : ∀ y, qy y ≠ 0 := fun y => by
    simp only [qy]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_ne_zero
  set C1 := ⋃ y ∈ F1, (fun p : ℝ × (AdeleRingProduct E)ˣ => Units.map (φK E).toMonoidHom (Units.mk0 (qy y) (qy0 y)) * LocalHarmonicAnalysis.FlathNumberField.eU p.1 * p.2) ''
    (Icc (-T) T ×ˢ Cu) with hC1d
  refine ⟨C1, hF1.isCompact_biUnion fun y _ => (isCompact_Icc.prod hCu).image
    ((continuous_const.mul (eUc_cont.comp continuous_fst)).mul continuous_snd), fun z hz => ?_⟩
  obtain ⟨q, τ, c, q0, c1, c2, e0⟩ := hid z
  have e : z.val = φK E q * eA τ * c.val := e0
  have Lz : D.L z.val = 0 := by
    have u2 : IsUnit (star z.val) := z.isUnit.star
    have := D.lg.1 _ _ z.isUnit u2
    rw [hz, D.lg.one] at this
    change 0 = LogIdeleNorm z.val + LogIdeleNorm (star z.val) at this
    rw [LK_star_eq] at this; show LogIdeleNorm z.val = 0; linarith
  have uq : IsUnit (φK E q) := (IsUnit.mk0 q q0).map _
  have Lc : |D.L c.val| ≤ |B| := by
    have a1 := hB _ c1 c.isUnit
    have a2 := hB _ c2 (c⁻¹).isUnit
    rw [D.L_inv] at a2
    rw [abs_le]; constructor <;> linarith [le_abs_self B, neg_abs_le B]
  have hτ : |τ| ≤ T := by
    have := Lz
    have Lq : D.L (φK E q) = 0 := D.lg.2.1 _ q0
    rw [e, D.lg.1 _ _ (uq.mul (LocalHarmonicAnalysis.FlathNumberField.e_unit τ)) c.isUnit, D.lg.1 _ _ uq (LocalHarmonicAnalysis.FlathNumberField.e_unit τ), Lq, D.Le,
      zero_add] at this
    rw [hT, le_div_iff₀ d0, show |τ| * D.d = |D.d * τ| by rw [abs_mul, abs_of_pos d0, mul_comm],
      show D.d * τ = -D.L c.val by linarith, abs_neg]
    exact Lc
  set y := q * star q with hy
  have yF : y ∈ F1 := by
    refine ⟨(τ, c), ⟨⟨(abs_le.1 hτ).1, (abs_le.1 hτ).2⟩, c1, c2⟩, ?_⟩
    show eA (-2 * τ) * ((c⁻¹).val * star (c⁻¹).val) = φK E (q * star q)
    have hz' := hz
    rw [e] at hz'
    rw [star_mul, star_mul, star_realAdeleElement, ← φ_star] at hz'
    have ec : c.val * (c⁻¹).val = 1 := c.mul_inv
    have ec' : star c.val * star (c⁻¹).val = 1 := by rw [← star_mul', ec, star_one]
    have ee : (eA τ : AdeleRingProduct E) * eA τ * eA (-2 * τ) = 1 := by
      rw [← LocalHarmonicAnalysis.FlathNumberField.e_add, ← LocalHarmonicAnalysis.FlathNumberField.e_add, show τ + τ + -2 * τ = 0 by ring, LocalHarmonicAnalysis.FlathNumberField.e_zero]
    rw [map_mul]
    calc _ = (φK E q * eA τ * c.val * (star c.val * (eA τ * φK E (star q)))) * (eA (-2 * τ) * ((c⁻¹).val * star (c⁻¹).val)) := by
          rw [hz', one_mul]
      _ = φK E q * φK E (star q) * ((eA τ * eA τ * eA (-2 * τ)) * (c.val * (c⁻¹).val) * (star c.val * star (c⁻¹).val)) := by ring
      _ = _ := by rw [ee, ec, ec', one_mul, one_mul, mul_one]
  have hex : ∃ q' : E, q' ≠ 0 ∧ q' * star q' = y := ⟨q, q0, rfl⟩
  have hqy : qy y * star (qy y) = y := by simp only [qy, dif_pos hex]; exact hex.choose_spec.2
  have y0 : y ≠ 0 := mul_ne_zero q0 (star_ne_zero.2 q0)
  refine ⟨q / qy y, ?_, _, mem_iUnion₂.2 ⟨y, yF, (τ, c), ⟨⟨(abs_le.1 hτ).1, (abs_le.1 hτ).2⟩, c1, c2⟩, rfl⟩, ?_⟩
  · rw [star_div₀, div_mul_div_comm, ← hy, hqy, div_self y0]
  · show z.val = φK E (q / qy y) * (φK E (qy y) * eA τ * c.val)
    rw [e, ← mul_assoc, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (qy0 y)]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (dU continuous_dU)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
def dz {b : GL ι (AdeleRingProduct E)} (hd : VanishesBelowDepth u.wt 0 b.val) (a : ι) : (AdeleRingProduct E)ˣ :=
  ⟨b.val a a, (b⁻¹).val a a, by rw [mul_comm]; exact Dp_unit_diag u.inj hd a, Dp_unit_diag u.inj hd a⟩
theorem dU_mem_UG {z : ι → (AdeleRingProduct E)ˣ} (hz : ∀ a, star ((z (u.τ a))⁻¹).val = (z a).val) : dU z ∈ UG S := by
  rw [mem_UG_iff_th_eq u]
  refine Units.ext (Matrix.ext fun a c => ?_)
  rw [th_apply]
  show star ((diagonal fun i => ((z i)⁻¹).val) (u.τ c) (u.τ a)) = (diagonal fun i => (z i).val) a c
  by_cases e : a = c
  · subst e; rw [diagonal_apply_eq, diagonal_apply_eq, hz]
  · rw [diagonal_apply_ne _ (fun h => e (u.inj (by rw [← neg_inj, ← u.neg, ← u.neg, h]))), diagonal_apply_ne _ e,
      star_zero]
theorem dU_dz_mem_UG {b : GL ι (AdeleRingProduct E)} (hb : b ∈ UG S) (hd : VanishesBelowDepth u.wt 0 b.val) : dU (dz u hd) ∈ UG S :=
  dU_mem_UG u fun a => by
    show star ((b⁻¹).val (u.τ a) (u.τ a)) = b.val a a
    have := congrArg (fun g : GL ι (AdeleRingProduct E) => g.val a a) ((mem_UG_iff_th_eq u).1 hb)
    simp only [th_apply] at this
    exact this
theorem rad_of {b : GL ι (AdeleRingProduct E)} (hd : VanishesBelowDepth u.wt 0 b.val) : Rad u.wt (b * (dU (dz u hd))⁻¹).val := fun a c hac => by
  show (b.val * diagonal fun i => ((dz u hd i)⁻¹).val) a c = _
  rw [mul_diagonal]
  rcases hac.lt_or_eq with h | h
  · rw [hd a c (by omega), zero_mul, one_apply_ne (fun e => by rw [e] at h; omega)]
  · have e := u.inj h; subst e
    rw [one_apply_eq]; exact (dz u hd a).mul_inv
end Red
end UnitaryWhittaker
end
end
