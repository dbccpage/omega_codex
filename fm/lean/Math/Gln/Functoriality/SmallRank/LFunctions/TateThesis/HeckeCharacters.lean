import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HarmonicGaussians
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.FunctionalEquation
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k]
def nz (μ : AutomorphicRepresentationsGL.Hecke k) (σ : ℝ) : IdeleGroup₄ k →* ℂˣ := (μ.hmul (AutomorphicRepresentationsGL.Hecke.abs k (-(σ * I)))).χ
lemma nz_val (μ : AutomorphicRepresentationsGL.Hecke k) (σ : ℝ) (x) : (nz μ σ x : ℂ) = μ.χ x * (AutomorphicRepresentationsGL.abI x : ℂ) ^ (-(σ * I)) := rfl
lemma idele_at_place_eq (v : ClassFieldsTheory.Pl k) (b) : atI v b = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b := isLocalIdeleAtFinitePlace_unique (isLocalIdeleAtFinitePlace_localIdele v b) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion v b)
lemma loc_nz (μ : AutomorphicRepresentationsGL.Hecke k) (σ : ℝ) (v) : μ.loc v = lc (nz μ σ) v * E.om (ptV k v) (σ * I) := by
  ext b
  have q := q_pos (ptV k v)
  rw [μ.loc_apply, MonoidHom.mul_apply, Units.val_mul, lc, MonoidHom.comp_apply, idele_at_place_eq, nz_val, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  erw [LocalCoefficients.GlobalHeckeLFunctions.om_coe_eq_q_cpow_neg_od_mul (ptV k v)]
  rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV k v), ← residueCard_cast_eq, AutomorphicRepresentationsGL.Lc.zpow_cpow q, ofReal_natCast, mul_assoc, ← cpow_add _ _ (q_ne _)]
  simp
def mn (t : RealInfinitePlace₂ k → ℝ) (r : Th.ComplexPlace₃ k → ℝ) : ℝ := ((∑ w, t w) + ∑ w, 2 * r w) / Module.finrank ℚ k
def pp (e : RealInfinitePlace₂ k → ℕ) (l : Th.ComplexPlace₃ k → ℤ) : ArchimedeanSignWeight k := (Finset.univ.filter fun w => e w % 2 = 1, fun w => -l w)
def tt (t : RealInfinitePlace₂ k → ℝ) (r : Th.ComplexPlace₃ k → ℝ) (w : InfinitePlace k) : ℝ :=
  if h : w.IsReal then t ⟨w, h⟩ - mn t r else 2 * (r ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ - mn t r)
lemma tt_R (t : RealInfinitePlace₂ k → ℝ) (r : Th.ComplexPlace₃ k → ℝ) (w : RealInfinitePlace₂ k) : tt t r w = t w - mn t r := by simp [tt, w.2]
lemma tt_C (t : RealInfinitePlace₂ k → ℝ) (r : Th.ComplexPlace₃ k → ℝ) (w : Th.ComplexPlace₃ k) : tt t r w = 2 * (r w - mn t r) := by
  simp [tt, InfinitePlace.not_isReal_iff_isComplex.2 w.2]
lemma tt_sum (t : RealInfinitePlace₂ k → ℝ) (r : Th.ComplexPlace₃ k → ℝ) : ∑ w, tt t r w = 0 := by
  have n : (Module.finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne'
  have c := InfinitePlace.card_add_two_mul_card_eq_rank k
  have c' : (Fintype.card {w : InfinitePlace k // w.IsReal} : ℝ) + 2 * (Fintype.card {w : InfinitePlace k // w.IsComplex} : ℝ) = Module.finrank ℚ k := by
    rw [← c]; push_cast; congr 2 <;> exact Fintype.card_congr (Equiv.refl _)
  rw [InfinitePlace.sum_eq_sum_add_sum]
  simp only [tt_R, tt_C, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have : mn t r * Module.finrank ℚ k = (∑ w, t w) + ∑ w, 2 * r w := by rw [mn]; field_simp
  rw [← Finset.mul_sum] at this
  rw [← c'] at this
  linear_combination -this
def jc (w : Th.ComplexPlace₃ k) (z : ℂˣ) : IdeleGroup₄ k := ((1, Pi.mulSingle w z), 1)
lemma ideleNorm_complexPlace (w : Th.ComplexPlace₃ k) (z : ℂˣ) : AutomorphicRepresentationsGL.abI (jc w z) = ‖(z : ℂ)‖ ^ 2 := by
  simp [AutomorphicRepresentationsGL.abI, jc, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
lemma complex_idele_eq_prod_jc (c : Th.ComplexPlace₃ k → ℂˣ) : (((1, c), 1) : IdeleGroup₄ k) = ∏ w, jc w (c w) := by
  let J : (Th.ComplexPlace₃ k → ℂˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  have := map_prod J (fun w => Pi.mulSingle w (c w)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at this
  exact this
lemma sgn_pow (e : ℕ) {y : ℝ} (hy : y ≠ 0) : ((SignType.sign y : ℝ) : ℂ) ^ e = if e % 2 = 1 then (SignType.sign y : ℂ) else 1 := by
  rcases hy.lt_or_gt with l | l
  · simp only [sign_neg l]
    split_ifs with c
    · have : Odd e := Nat.odd_iff.2 c
      simp [this.neg_one_pow]
    · have : Even e := Nat.even_iff.2 (by omega)
      simp [this.neg_one_pow]
  · simp [sign_pos l]
lemma hR {μ : AutomorphicRepresentationsGL.Hecke k} {e t l r} (h : BaseChangeAndInduction.AtInf μ e t l r) (w : RealInfinitePlace₂ k) (y : ℝˣ) : (nz μ (mn t r) (atR w y) : ℂ) =
    (if w ∈ (pp e l).1 then (SignType.sign (y : ℝ) : ℂ) else 1) * cexp (I * (tt t r w * Real.log |(y : ℝ)| : ℝ)) := by
  have ab : AutomorphicRepresentationsGL.abI (atR w y) = |(y : ℝ)| := by
    simp [AutomorphicRepresentationsGL.abI, atR, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
  have y0 := abs_pos.2 y.ne_zero
  have y1 : ((|(y : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast y0.ne'
  rw [nz_val, show (μ.χ (atR w y) : ℂ) = μ.re w y from rfl, h.1, ab, AutomorphicRepresentationsGL.chR, mul_assoc, ← cpow_add _ _ y1,
    cpow_def_of_ne_zero y1, ← ofReal_log y0.le, sgn_pow _ y.ne_zero]
  congr 1
  · simp [pp]
  · rw [tt_R]; congr 1; push_cast; ring
lemma hC {μ : AutomorphicRepresentationsGL.Hecke k} {e t l r} (h : BaseChangeAndInduction.AtInf μ e t l r) (w : Th.ComplexPlace₃ k) (z : ℂˣ) : (nz μ (mn t r) (jc w z) : ℂ) =
    cu (l w) z * cexp (I * (tt t r w * Real.log ‖(z : ℂ)‖ : ℝ)) := by
  have y0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero
  have y1 : 0 < ‖(z : ℂ)‖ ^ 2 := by positivity
  have y2 : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast y1.ne'
  rw [nz_val, show (μ.χ (jc w z) : ℂ) = μ.co w z from rfl, h.2, ideleNorm_complexPlace, AutomorphicRepresentationsGL.Loc.complexChar_eq_zpow_mul_exp _ _ z.ne_zero, cu, mul_assoc,
    cpow_def_of_ne_zero y2, ← ofReal_log y1.le, ← Complex.exp_add, Real.log_pow, tt_C]
  congr 2; push_cast; ring
lemma hasInfinityType_normalisation {μ : AutomorphicRepresentationsGL.Hecke k} (u : BaseChangeAndInduction.UH μ) {e t l r} (h : BaseChangeAndInduction.AtInf μ e t l r) : HasInfinityType (nz μ (mn t r)) (pp e l) (tt t r) := by
  refine ⟨(μ.hmul _).cont, (μ.hmul _).triv, fun a => ?_, tt_sum t r, fun a => ?_⟩
  · rw [nz_val, norm_mul, u, norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]; simp
  · set ω := nz μ (mn t r)
    have e1 : ω a = (∏ w, ω (atR w (a.1.1 w))) * (∏ w, ω (jc w (a.1.2 w))) * ω (1, a.2) := by
      conv_lhs => rw [idele_eq_real_mul_complex_mul_finite₂ a, map_mul, map_mul, map_prod, complex_idele_eq_prod_jc, map_prod]
      congr!
    have e2 : (ω a : ℂ) = (∏ w, (ω (atR w (a.1.1 w)) : ℂ)) * (∏ w, (ω (jc w (a.1.2 w)) : ℂ)) * wf ω a := by
      rw [e1, Units.val_mul, Units.val_mul, Units.coe_prod, Units.coe_prod]; rfl
    rw [e2]
    simp only [ω, hR h, hC h, Finset.prod_mul_distrib, Th.prod_ite_p]
    congr 1
    rw [Sg, ArchimedeanLogPositivePart]
    simp only [ofReal_add, ofReal_sum, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_sum]
    simp only [pp, neg_neg]
    ring
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : ArchimedeanSignWeight k} {τ : InfinitePlace k → ℝ}
lemma parameterLFactorInv_unramified_twist (h : HasInfinityType ω p τ) (v z s) : ParameterLFactorInv (parameterOfQuasicharacter (ptV k v) (lc ω v * E.om _ z)) s = 1 - eulerFactorTerm (hc ω) (s + z) v := by
  rw [LocalCoefficients.Loc.linv ((continuous_localComponent₇ h v).mul (E.continuous_normQuasicharacter z)), LocalCoefficients.Loc.al, E.conductor_mul_normQuasicharacter, eulerFactorTerm, hc]
  simp only [conductor_localComponent_eq_zero_iff h]
  split_ifs with c
  · have o := LocalCoefficients.Loc.od_uniformizer (ptV k v)
    rw [MonoidHom.mul_apply, Units.val_mul, LocalCoefficients.GlobalHeckeLFunctions.om_coe_eq_q_cpow_neg_od_mul, o, unr_eq (χ := lc ω v) c (ex_pi v).choose_spec, o, zpow_one, mul_assoc,
      ← residueCard_cast_eq, ofReal_natCast, ← cpow_add _ _ (q_ne _), q_eq]
    congr 3; push_cast; ring
  · simp
lemma aux1 {G : Type} [CommGroup G] {A B A' B' C : G} (h : C = A * B) (hA : A' = A⁻¹) (o : B * B' = 1) : C⁻¹ = A' * B' := by
  rw [h, hA, mul_inv, inv_eq_of_mul_eq_one_right o]
lemma fac (T : LocalCoefficients.Tate11) (χ : AutomorphicRepresentationsGL.Hecke k) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors χ.cusp (AutomorphicRepresentationsGL.Hecke.one k).cusp P Pd ε) (σ : ℝ) (v s) :
    AutomorphicRepresentationsGL.evq v (P v) s = ParameterLFactorInv (parameterOfQuasicharacter (ptV k v) (lc (nz χ σ) v * E.om _ (σ * I))) s ∧
    AutomorphicRepresentationsGL.evq v (Pd v) s = ParameterLFactorInv (parameterOfQuasicharacter (ptV k v) (lc (nz χ σ)⁻¹ v * E.om _ ((-σ : ℝ) * I))) s ∧
    ε v s = ClassFieldsTheory.heckeLocalEpsilon k (nz χ σ) (s + σ * I) v := by
  have i (η : AutomorphicRepresentationsGL.Hecke k) : AutomorphicRepresentationsGL.IsIsomorphicRep (η.cusp.loc v) (LocalCoefficients.chr (ptV k v) (η.loc v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (η.isLoc v))
  have e : χ.loc v * (AutomorphicRepresentationsGL.Hecke.one k).loc v = χ.loc v := by
    ext b; simp only [MonoidHom.mul_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]; simp [AutomorphicRepresentationsGL.Hecke.one]
  obtain ⟨a, d, b⟩ := (T (ptV k v) _ _ _ _ _ (χ.loc_cont v) ((AutomorphicRepresentationsGL.Hecke.one k).loc_cont v) (i χ) (i _) (psi_good _)).2 _ _ _ (J v) s
  rw [e] at a b d
  rw [LocalCoefficients.GlobalHeckeLFunctions.eps_tate (χ.loc_cont v) (psi_good _)] at b
  have hi : (χ.loc v)⁻¹ = lc (nz χ σ)⁻¹ v * E.om (ptV k v) ((-σ : ℝ) * I) := by
    have o : E.om (ptV k v) (σ * I) * E.om (ptV k v) ((-σ : ℝ) * I) = 1 := by
      rw [LocalCoefficients.GlobalHeckeLFunctions.om_mul_om]; ext u; simp [LocalCoefficients.GlobalHeckeLFunctions.om_coe_eq_q_cpow_neg_od_mul]
    exact aux1 (G := (ptV k v).Kˣ →* ℂˣ) (loc_nz χ σ v) (by ext x; rfl) o
  rw [hi] at d
  rw [loc_nz _ σ] at a b
  exact ⟨a, d, b.trans (congrArg (tate (ptV k v) · _ _) (by
    rw [← LocalCoefficients.GlobalHeckeLFunctions.om_mul_om]; ext y; simp only [MonoidHom.mul_apply, mul_assoc]; rfl))⟩
lemma exists_rankinSelberg_data_gl_one (π π' : AutomorphicRepresentationsGL.Cusp k (Fin 1)) : ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε := by
  have g (π : AutomorphicRepresentationsGL.Cusp k (Fin 1)) (v ψ) : AutomorphicRepresentationsGL.Generic (π.loc v) ψ := by
    obtain ⟨χ, -, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one (LocalCoefficients.locF_holds _ _ π v).1.1
    exact ⟨_, (LocalCoefficients.Loc.mem_whittaker_iff_eq_wf (x := ptV k v) (AutomorphicRepresentationsGL.Lc.RIso.symm i)).2 ⟨1, rfl⟩, fun e => mul_ne_zero one_ne_zero (Units.ne_zero _) (congrFun e 1)⟩
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 1 1 (π.loc v) (π'.loc v) _ one_pos one_pos (LocalCoefficients.locF_holds _ _ π v).1.1
    (LocalCoefficients.locF_holds _ _ π' v).1.1 (psi_good _) (g π v _) (g π' v _)
  exact ⟨P, Pd, ε, h⟩
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k]
def InverseArchimedeanLFactor₂ (e : RealInfinitePlace₂ k → ℕ) (t : RealInfinitePlace₂ k → ℝ) (l : Th.ComplexPlace₃ k → ℤ) (r : Th.ComplexPlace₃ k → ℝ) (s : ℂ) : ℂ :=
  (∏ w, RankinSelbergTheory.iR (e w) (s + t w * I)) * ∏ w, RankinSelbergTheory.iC (l w) (s + r w * I)
lemma differentiable_invGammaReal_add (e : ℕ) (c : ℂ) : Differentiable ℂ fun s => RankinSelbergTheory.iR e (s + c) :=
  differentiable_Gammaℝ_inv.comp (by fun_prop)
lemma differentiable_invGammaComplex_add (l : ℤ) (c : ℂ) : Differentiable ℂ fun s => RankinSelbergTheory.iC l (s + c) :=
  differentiable_Gammaℂ_inv.comp (by fun_prop)
lemma differentiable_Ai (e t l r) : Differentiable ℂ (InverseArchimedeanLFactor₂ (k := k) e t l r) := by
  unfold InverseArchimedeanLFactor₂
  exact (Differentiable.fun_finset_prod fun w _ => differentiable_invGammaReal_add _ _).mul (Differentiable.fun_finset_prod fun w _ => differentiable_invGammaComplex_add _ _)
lemma Ai_eq_inv_GamT {e t l r} (q : ArchimedeanSignWeight k) (t' : InfinitePlace k → ℝ) (z s : ℂ) (h1 : q.1 = Finset.univ.filter fun w => e w % 2 = 1)
    (h2 : ∀ w, (q.2 w).natAbs = (l w).natAbs) (h3 : ∀ w : RealInfinitePlace₂ k, z + t' w * I = s + t w * I)
    (h4 : ∀ w : Th.ComplexPlace₃ k, z + t' w * I / 2 = s + r w * I) : InverseArchimedeanLFactor₂ e t l r s = (ArchimedeanGammaProduct q t' z)⁻¹ := by
  rw [InverseArchimedeanLFactor₂, ArchimedeanGammaProduct, mul_inv, mul_comm, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [RankinSelbergTheory.iC, ← h4, h2]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [RankinSelbergTheory.iR, ← h3, h1]
    congr 2
    have : e w % 2 = 0 ∨ e w % 2 = 1 := by omega
    rcases this with c | c <;> simp [c]
lemma Ai_ne_of_re_pos {e t l r} {s : ℂ} (h : 0 < s.re) : InverseArchimedeanLFactor₂ (k := k) e t l r s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => inv_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_))
    (Finset.prod_ne_zero_iff.2 fun w _ => inv_ne_zero ?_)
  · simp; positivity
  · have hz : 0 < (s + r w * I + ((l w).natAbs : ℂ) / 2).re := by
      have : (s + r w * I + ((l w).natAbs : ℂ) / 2).re = s.re + ((l w).natAbs : ℝ) / 2 := by simp
      rw [this]; positivity
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hz) (Gammaℝ_ne_zero_of_re_pos (by simp at hz ⊢; linarith))
lemma ex_at {μ : AutomorphicRepresentationsGL.Hecke k} (u : BaseChangeAndInduction.UH μ) : ∃ e t l r, BaseChangeAndInduction.AtInf μ e t l r := by
  choose eb t x h using fun w => AutomorphicRepresentationsGL.char_real _ (μ.re_cont w)
  choose l z h1 h2 using fun w => μ.exists_complexParam_cusp LocalCoefficients.locInf w
  have hx (w) : x w = 0 := by
    have := congrArg norm (h w (Units.mk0 _ (Real.exp_ne_zero 1)))
    rw [show ‖(μ.re w _ : ℂ)‖ = 1 from u _, AutomorphicRepresentationsGL.chR, norm_mul, Units.val_mk0, sign_pos (Real.exp_pos 1),
      abs_of_pos (Real.exp_pos 1), norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1), Real.exp_one_rpow] at this
    simpa [eq_comm (a := (1 : ℝ))] using this
  have hz (w) : z w = (z w).im * I := by
    have := congrArg norm (h2 w (Units.mk0 ((Real.exp 1 : ℝ) : ℂ) (by exact_mod_cast Real.exp_ne_zero 1)))
    rw [show ‖(μ.co w _ : ℂ)‖ = 1 from u _, Units.val_mk0, AutomorphicRepresentationsGL.Loc.complexChar_eq_zpow_mul_exp _ _ (by exact_mod_cast Real.exp_ne_zero 1), norm_mul] at this
    have n : ‖((Real.exp 1 : ℝ) : ℂ)‖ = Real.exp 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
    have d : ((Real.exp 1 : ℝ) : ℂ) / ((‖((Real.exp 1 : ℝ) : ℂ)‖ : ℝ) : ℂ) = 1 := by
      rw [n]; exact div_self (by exact_mod_cast Real.exp_ne_zero 1)
    rw [d, one_zpow, norm_one, one_mul, n, Real.log_exp, norm_exp] at this
    have r0 : (z w).re = 0 := by simpa [eq_comm (a := (1 : ℝ))] using this
    exact Complex.ext (by simp [r0]) (by simp)
  refine ⟨fun w => (eb w).toNat, t, l, fun w => (z w).im, fun w y => ?_, fun w y => ?_⟩
  · rw [h, hx]; simp
  · rw [h2, ← hz]
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k]
lemma epsilon_eq_prod_local_constants (e : RealInfinitePlace₂ k → ℕ) (l : Th.ComplexPlace₃ k → ℤ) :
    (pp e l).eps = (∏ w, I ^ (e w % 2)) * ∏ w, I ^ (l w).natAbs := by
  have : (∏ w, I ^ (e w % 2)) = I ^ (pp e l).1.card := by
    rw [← Finset.prod_const, ← Th.prod_ite_p (pp e l).1 (fun _ => I)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have : e w % 2 = 0 ∨ e w % 2 = 1 := by omega
    rcases this with c | c <;> simp [pp, c]
  rw [this, ArchimedeanSignWeight.eps]; simp [pp]
theorem key {χ : AutomorphicRepresentationsGL.Hecke k} (u : BaseChangeAndInduction.UH χ) {e t l r} (h : BaseChangeAndInduction.AtInf χ e t l r) {a b : ℂ → ℂ}
    (hG : RankinSelbergTheory.Gam χ.cusp (AutomorphicRepresentationsGL.Hecke.one k).cusp a b) (s : ℂ) :
    (pp e l).eps * InverseArchimedeanLFactor₂ e t l r s * b s = a s * InverseArchimedeanLFactor₂ e (-t) l (-r) (1 - s) := by
  set σ := mn t r with hσ
  set ω := nz χ σ with hω
  set p := pp e l with hp
  set τ := tt t r with hτ
  have Q1 : HasInfinityType ω p τ := hasInfinityType_normalisation u h
  obtain ⟨f, g, df, dg, h1, h2, h3⟩ := hfe Q1
  obtain ⟨P, Pd, ε, J⟩ := exists_rankinSelberg_data_gl_one χ.cusp (AutomorphicRepresentationsGL.Hecke.one k).cusp
  obtain ⟨da, db, -, -, hG⟩ := hG
  obtain ⟨f', g', Q, df', dg', dQ, Q0, ⟨x1, L1⟩, ⟨x2, L2⟩, hF⟩ := hG P Pd ε J
  have T := LocalCoefficients.Loc.tate11 ClassFieldsTheory.deligne41
  have dA := differentiable_Ai (k := k) e t l r
  have dB := differentiable_Ai (k := k) e (-t) l (-r)
  have gA (s : ℂ) : InverseArchimedeanLFactor₂ e t l r s = (ArchimedeanGammaProduct p τ (s + σ * I))⁻¹ :=
    Ai_eq_inv_GamT p τ _ s rfl (fun w => by simp [hp, pp]) (fun w => by rw [hτ, tt_R]; push_cast; ring)
      (fun w => by rw [hτ, tt_C]; push_cast; ring)
  have gB (s : ℂ) : InverseArchimedeanLFactor₂ e (-t) l (-r) s = (ArchimedeanGammaProduct p.inv (-τ) (s + (-σ : ℝ) * I))⁻¹ :=
    Ai_eq_inv_GamT p.inv (-τ) _ s rfl (fun w => by simp [hp, pp, ArchimedeanSignWeight.inv]) (fun w => by
      simp only [Pi.neg_apply, hτ, tt_R]; push_cast; ring) (fun w => by simp only [Pi.neg_apply, hτ, tt_C]; push_cast; ring)
  have I1 : ∀ s, f' s * ((s + σ * I) * (1 - (s + σ * I))) = Q s * (f (s + σ * I) * InverseArchimedeanLFactor₂ e t l r s) := by
    have d1 : Differentiable ℂ fun s => f' s * ((s + σ * I) * (1 - (s + σ * I))) := by fun_prop
    have d2 : Differentiable ℂ fun s => Q s * (f (s + σ * I) * InverseArchimedeanLFactor₂ e t l r s) :=
      dQ.mul ((df.comp (by fun_prop)).mul dA)
    refine congrFun (LocalCoefficients.GlobalHeckeLFunctions.id_thm d1 d2 (max x1 1) fun s hs => ?_)
    have hs1 : x1 < s.re := (le_max_left _ _).trans_lt hs
    have hs2 : 1 < (s + σ * I).re := by
      have := (le_max_right x1 1).trans_lt hs
      simpa using this
    obtain ⟨A, hA, hA'⟩ := L1 s hs1
    have E : A = EulerProductLFunction (hc ω) (s + σ * I) := hA.unique ((LocalCoefficients.GlobalHeckeLFunctions.hasProd_eulerFactor_Lf (norm_heckeCoefficient_le_one Q1) hs2).congr_fun fun v => by
      rw [← parameterLFactorInv_unramified_twist Q1, ← (fac T χ J σ v s).1]; rfl)
    have G0 := archimedeanGammaProduct_ne_zero (t := τ) p (show 0 < (s + σ * I).re by linarith)
    rw [hA', E, (h1 _ hs2).1, gA]
    field_simp
  have I2 : ∀ s, g' s * ((s + (-σ : ℝ) * I) * (1 - (s + (-σ : ℝ) * I))) = Q (1 - s) * (g (s + (-σ : ℝ) * I) * InverseArchimedeanLFactor₂ e (-t) l (-r) s) := by
    have d1 : Differentiable ℂ fun s => g' s * ((s + (-σ : ℝ) * I) * (1 - (s + (-σ : ℝ) * I))) := by fun_prop
    have d2 : Differentiable ℂ fun s => Q (1 - s) * (g (s + (-σ : ℝ) * I) * InverseArchimedeanLFactor₂ e (-t) l (-r) s) :=
      (dQ.comp (by fun_prop)).mul ((dg.comp (by fun_prop)).mul dB)
    refine congrFun (LocalCoefficients.GlobalHeckeLFunctions.id_thm d1 d2 (max x2 1) fun s hs => ?_)
    have hs1 : x2 < s.re := (le_max_left _ _).trans_lt hs
    have hs2 : 1 < (s + (-σ : ℝ) * I).re := by
      have := (le_max_right x2 1).trans_lt hs
      simpa using this
    obtain ⟨A, hA, hA'⟩ := L2 s hs1
    have E : A = EulerProductLFunction (hc ω⁻¹) (s + (-σ : ℝ) * I) := hA.unique ((LocalCoefficients.GlobalHeckeLFunctions.hasProd_eulerFactor_Lf (norm_heckeCoefficient_le_one Q1.inv) hs2).congr_fun fun v => by
      rw [← parameterLFactorInv_unramified_twist Q1.inv, ← (fac T χ J σ v s).2.1]; rfl)
    have G0 := archimedeanGammaProduct_ne_zero (t := -τ) p.inv (show 0 < (s + (-σ : ℝ) * I).re by linarith)
    rw [hA', E, (h1 _ hs2).2, gB]
    field_simp
  set D : ℂ → ℂ := fun s => p.eps * InverseArchimedeanLFactor₂ e t l r s * b s - a s * InverseArchimedeanLFactor₂ e (-t) l (-r) (1 - s) with hD
  have dD : Differentiable ℂ D := by
    refine ((dA.const_mul _).mul db).sub (da.mul (dB.comp (by fun_prop)))
  have Z : ∀ s, (Q s * g (1 - (s + σ * I))) * D s = 0 := fun s => by
    have e1 : 1 - s + (-σ : ℝ) * I = 1 - (s + σ * I) := by push_cast; ring
    have a1 := I1 s
    have a2 := I2 (1 - s)
    rw [e1, show (1 : ℂ) - (1 - s) = s by ring] at a2
    have a3 := hF s
    have a4 : ∏ᶠ v, ε v s = ∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω (s + σ * I) v := finprod_congr fun v => (fac T χ J σ v s).2.2
    rw [a4] at a3
    have a5 := h2 (s + σ * I)
    have n := h3 (s + σ * I)
    apply mul_left_cancel₀ n
    simp only [hD]
    rw [a5] at a1
    set E := ∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω (s + σ * I) v
    rw [mul_zero]
    linear_combination (-(b s)) * a1 + ((s + σ * I) * (1 - (s + σ * I))) * a3 + (a s * E) * a2
  have an {F : ℂ → ℂ} (d : Differentiable ℂ F) : AnalyticOnNhd ℂ F Set.univ := d.differentiableOn.analyticOnNhd isOpen_univ
  have dG : Differentiable ℂ fun s => g (1 - (s + σ * I)) := dg.comp (by fun_prop)
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an (dQ.mul dG)) (an dD) (fun z _ => Z z) isPreconnected_univ with c | c
  · exfalso
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an dQ) (an dG) c isPreconnected_univ with c | c
    · exact Q0 (funext fun z => c z trivial)
    · have := c (-1 - σ * I) trivial
      rw [show (1 : ℂ) - (-1 - σ * I + σ * I) = 2 by ring, (h1 2 (by simp)).2] at this
      have G0 := archimedeanGammaProduct_ne_zero (t := -τ) p.inv (show 0 < (2 : ℂ).re by simp)
      have L0 : EulerProductLFunction (hc ω⁻¹) 2 ≠ 0 := Complex.exp_ne_zero _
      norm_num at this
      tauto
  · exact sub_eq_zero.1 (c s trivial)
lemma final {χ : AutomorphicRepresentationsGL.Hecke k} (u : BaseChangeAndInduction.UH χ) {e t l r} (h : BaseChangeAndInduction.AtInf χ e t l r) {a b : ℂ → ℂ}
    (hG : RankinSelbergTheory.Gam χ.cusp (AutomorphicRepresentationsGL.Hecke.one k).cusp a b) {s : ℂ} (s1 : s.re < 1) :
    a s = b s * (∏ w, BaseChangeAndInduction.gR (e w) (t w * I) s) * ∏ w, BaseChangeAndInduction.gC (l w) (r w * I) s := by
  have K := key u h hG s
  have n : InverseArchimedeanLFactor₂ e (-t) l (-r) (1 - s) ≠ 0 := Ai_ne_of_re_pos (by simp; linarith)
  have B : InverseArchimedeanLFactor₂ e (-t) l (-r) (1 - s) = (∏ w, RankinSelbergTheory.iR (e w) (1 - s - t w * I)) * ∏ w, RankinSelbergTheory.iC (l w) (1 - s - r w * I) := by
    rw [InverseArchimedeanLFactor₂]; congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1; simp; ring
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1; simp; ring
  rw [epsilon_eq_prod_local_constants, InverseArchimedeanLFactor₂] at K
  simp only [BaseChangeAndInduction.gR, BaseChangeAndInduction.gC, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [B] at n K
  have n1 := left_ne_zero_of_mul n
  have n2 := right_ne_zero_of_mul n
  generalize (∏ w, RankinSelbergTheory.iR (e w) (1 - s - t w * I)) = X at *
  generalize (∏ w, RankinSelbergTheory.iC (l w) (1 - s - r w * I)) = Y at *
  generalize (∏ w, RankinSelbergTheory.iR (e w) (s + t w * I)) = R at *
  generalize (∏ w, RankinSelbergTheory.iC (l w) (s + r w * I)) = C at *
  generalize (∏ w, I ^ (e w % 2)) = A1 at *
  generalize (∏ w : Th.ComplexPlace₃ k, I ^ (l w).natAbs) = A2 at *
  field_simp
  linear_combination -K
end BaseChangeAndInduction.TateHarmonicGaussians
namespace BaseChangeAndInduction
theorem tate_thesis_unitary_hecke : TateG := fun k _ χ u => ⟨TateHarmonicGaussians.ex_at u, fun e t l r a b h hG s _ s1 => by
  convert TateHarmonicGaussians.final u h hG s1 using 3 <;> congr!⟩
end BaseChangeAndInduction
end
end
section
namespace BaseChangeAndInduction
example : TateG := tate_thesis_unitary_hecke
end BaseChangeAndInduction
end
