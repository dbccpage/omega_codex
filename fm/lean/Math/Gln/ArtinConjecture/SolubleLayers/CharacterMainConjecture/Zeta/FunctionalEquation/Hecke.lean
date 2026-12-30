import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Bracket
noncomputable section
namespace ArtinSoluble.C.Zeta.FunctionalEquation₂
open WeilDeligneTheory.F NumberField Filter TateFactors ClassFieldsTheory.H Complex
open AutomorphicRepresentationsGL (Hecke abI)
open ComplexEmbedding (conjugate)

section
variable {x : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ}

theorem unramifiedChar_val (z u) : (WeilDeligneTheory.E.om x z u : ℂ) = (x.q : ℂ) ^ (-(od u : ℂ) * z) := rfl

theorem sat_inv : sat x χ⁻¹ = (sat x χ)⁻¹ := by
  rw [sat, sat, cond_inv]; split_ifs <;> simp

theorem epsilonFactor_eq_tate (s) : tateEpsilonFactor x χ s = WeilDeligneTheory.tate x (χ * WeilDeligneTheory.E.om x s) (WeilDeligneTheory.psi x) (dx x) := by
  rw [WeilDeligneTheory.E.tate_mul_normQuasicharacter, tateEpsilonFactor, ← neg_mul, ← Int.cast_neg, cpow_int_mul' (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  push_cast; ring_nf

theorem epsilonFactor_zero : tateEpsilonFactor x χ 0 = WeilDeligneTheory.tate x χ (WeilDeligneTheory.psi x) (dx x) := by simp [tateEpsilonFactor]

theorem differentiable_epsilonFactor : Differentiable ℂ (tateEpsilonFactor x χ) := (Differentiable.const_cpow (by fun_prop) (.inl (ClassFieldsTheory.H.q_ne x))).const_mul _

theorem epsilonFactor_ne_zero (c : Continuous χ) (s) : tateEpsilonFactor x χ s ≠ 0 := mul_ne_zero (tate_ne c) fun e => ClassFieldsTheory.H.q_ne x ((cpow_eq_zero_iff _ _).1 e).1

theorem epsilonFactor_mul_dual (c : Continuous χ) : tateEpsilonFactor x χ 0 * tateEpsilonFactor x (χ⁻¹ * WeilDeligneTheory.E.om x 1) 0 = χ (-1) := by
  rw [epsilonFactor_zero, epsilonFactor_zero, ← epsilonFactor_eq_tate, tateEpsilonFactor, cond_inv, mul_one, ← Int.cast_neg, cpow_intCast]
  have q := ClassFieldsTheory.H.q_ne x
  by_cases h : WeilDeligneTheory.cond x χ = 0
  · obtain ⟨γ, hγ⟩ := ex_val x (-dif x)
    rw [← completion_ord_eq_iff] at hγ
    rw [tate_unr c h hγ, tate_unr (χ := χ⁻¹) c.inv (cond_inv.trans h) hγ, h, (cond_zero c).1 h (-1) (by simp [mem_completionUnits_iff_ord, od]), Units.val_one, ← vol_sq x]
    simp only [dif, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Nat.cast_zero, zero_add, zpow_neg]; field_simp
  have e := gauss_ram c h (-(WeilDeligneTheory.cond x χ + dif x))
  have s (n) (y : x.K) : sh χ⁻¹ n (-y) = χ (-1) * sh χ⁻¹ n y := by simpa [od] using sh_mul (χ := χ⁻¹) (-1) n y
  rw [gauss_eq c, if_pos rfl, neg_neg, ← mul_eq_one_iff_eq_inv₀ (tate_ne c)] at e
  rw [tate_ram (χ := χ⁻¹) (by rwa [cond_inv]), cond_inv, ← MeasureTheory.integral_neg_eq_self]
  simp only [s, mul_assoc, MeasureTheory.integral_const_mul]
  linear_combination (χ (-1) : ℂ) * e

open Classical in
theorem satake_mul_unramifiedChar (c : Continuous χ) (z) {ϖ : x.Kˣ} (h : od ϖ = 1) :
    (if ∀ u ∈ CompletionUnits x.v, (χ * WeilDeligneTheory.E.om x z) u = 1 then ((χ * WeilDeligneTheory.E.om x z) ϖ : ℂ) else 0) = sat x χ * (x.v.asIdeal.absNorm : ℂ) ^ (-z) := by
  rw [sat, ite_mul, zero_mul]
  refine if_ctx_congr (Iff.trans (forall₂_congr fun u hu => ?_) (cond_zero c).symm) (fun k => ?_) fun _ => rfl
  · rw [mem_completionUnits_iff_ord] at hu; simp [Units.ext_iff, unramifiedChar_val, hu, -Units.val_eq_one]
  · have : χ ϖ = χ (SymplecticTransfer.unif x.v) := div_eq_one.1 ((map_div ..).symm.trans ((cond_zero c).1 k _ (by
      have := completion_ord_mul (ϖ / SymplecticTransfer.unif x.v) (SymplecticTransfer.unif x.v)
      rw [div_mul_cancel, h, LocalCoefficients.Loc.od_uniformizer] at this
      rw [mem_completionUnits_iff_ord]; omega)))
    simp [this, unramifiedChar_val, h, ClassFieldsTheory.H.q_eq]
end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : Hecke K) (v : Pl K)

def lo : (WeilDeligneTheory.ptV K v).Kˣ →* ℂˣ := η.loc v
theorem lo_cont : Continuous (lo η v) := η.loc_cont v
def ep : ℂ → ℂ := tateEpsilonFactor _ (lo η v)
def num (s : ℂ) : ℂ := (1 - (sa η v)⁻¹ * (v.asIdeal.absNorm : ℂ) ^ (-(1 - s))) / ep η v s

theorem lo_abs (z) : lo (.abs K z) v = WeilDeligneTheory.E.om _ z := MonoidHom.ext fun (u : (v.adicCompletion K)ˣ) => Units.ext <| by
  refine (congrArg Units.val ((Hecke.abs K z).loc_apply v u)).trans ?_
  change (abI _ : ℂ) ^ z = ((WeilDeligneTheory.ptV K v).q : ℂ) ^ (-(od u : ℂ) * z)
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, norm_eq v u, ← Real.rpow_intCast, ← cpow_mul_ofReal_nonneg (by positivity), ClassFieldsTheory.H.q_eq]; push_cast; rfl

theorem lo_mul (μ) : lo (η.hmul μ) v = lo η v * lo μ v := MonoidHom.ext fun (u : (v.adicCompletion K)ˣ) => by
  change (η.hmul μ).loc v u = η.loc v u * μ.loc v u
  simp only [Hecke.loc_apply]; exact Units.ext rfl

variable {η v} {η' : Hecke K} {x x' : ℝ}

theorem hasProd_eulerFactor_bracket (h : Gen η x) {s : ℂ} (hs : 1 - x < s.re) : HasProd (fun v => (eu η v s)⁻¹) (br η ∅ ∅ s) := by
  obtain ⟨L, p, e⟩ := h.isLGammaQuotientAt_bracket Set.finite_empty le_rfl hs
  rw [e, finprod_mem_empty, mul_one]
  exact (Subtype.val_injective.hasProd_iff (f := fun v => (eu η v s)⁻¹) (by simp)).1 p

theorem bracket_eq_mul_prod [DecidableEq (Pl K)] (h : Gen η x) {S T : Finset (Pl K)} (le : T ⊆ S) :
    br η S T = fun s => (br η ∅ ∅ s * ∏ v ∈ T, num η v s) * ∏ v ∈ S \ T, eu η v s := by
  have e (v s) : (ga η v s)⁻¹ = num η v s / eu η v s := by
    change (gam _ (lo η v) s)⁻¹ = _
    rw [gam, inv_div, num, div_div, ClassFieldsTheory.H.q_eq, sat_inv]; rfl
  refine IsEntireLGammaQuotient.eq ⟨((h.isEntireLGammaQuotient_bracket Set.finite_empty le_rfl).1.mul (.fun_finset_prod fun v _ => Differentiable.div
    (((Differentiable.const_cpow (by fun_prop) (.inl (abs_ne v))).const_mul _).const_sub 1) differentiable_epsilonFactor (epsilonFactor_ne_zero (lo_cont η v)))).mul
    (.fun_finset_prod fun v _ => differentiable_eulerFactor), 1 - x, fun s hs => ?_⟩
  have ne (v) : eu η v s ≠ 0 := h.eulerFactor_ne_zero (by linarith)
  refine ⟨br η ∅ ∅ s * ∏ v ∈ S, eu η v s, ?_, ?_⟩
  · refine (hasProd_subtype_iff_mulIndicator (s := (S : Set (Pl K))ᶜ) (f := fun v => (eu η v s)⁻¹)).2
      (((hasProd_eulerFactor_bracket h hs).mul (hasProd_subtype_iff_mulIndicator.1 (S.hasProd fun v => eu η v s))).congr_fun fun v => ?_)
    by_cases m : v ∈ S <;> simp [m, ne]
  · have := Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ T) => ne v
    simp only [finprod_mem_coe_finset, e, Finset.prod_div_distrib, ← Finset.prod_sdiff le]
    field_simp

theorem bracket_insert_insert (h : Gen η x) {S T : Set (Pl K)} (fin : S.Finite) (le : T ⊆ S) (n : v ∉ S) (s : ℂ) :
    br η (insert v S) (insert v T) s = num η v s * br η S T s := by
  classical
  obtain ⟨T, rfl⟩ := (fin.subset le).exists_finset_coe
  obtain ⟨S, rfl⟩ := fin.exists_finset_coe
  rw [← Finset.coe_insert, ← Finset.coe_insert, bracket_eq_mul_prod h le, bracket_eq_mul_prod h (Finset.insert_subset_insert v le)]
  simp only [Finset.prod_insert (fun m => n (le m) : v ∉ T), Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem n]; ring

variable {κ : (K →+* ℂ) → ℤ}

theorem heckeChar_at_complexPlace (h : LocalCoefficients.Alg η (-κ)) (w : ClassFieldsTheory.Th.ComplexPlace₃ K) (u : ℂˣ) :
    (η.χ (BaseChangeAndInduction.TateHarmonicGaussians.jc w u) : ℂ) = starRingEnd ℂ u ^ κ (conjugate w.1.embedding) * u ^ κ w.1.embedding := by
  classical
  have n : conjugate w.1.embedding ≠ w.1.embedding := InfinitePlace.isComplex_iff.1 w.2
  rw [h (BaseChangeAndInduction.TateHarmonicGaussians.jc w u) rfl fun _ => one_pos]
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, BaseChangeAndInduction.TateHarmonicGaussians.jc, LocalCoefficients.Gal.iAt_C]
  rw [Fintype.prod_eq_mul _ _ n fun τ h => by simp [h.1, h.2]]
  simp [n]

theorem weight (g : Gen η x) (h : LocalCoefficients.Alg η (-κ)) {τ} (n : conjugate τ ≠ τ) : 2 * x = κ τ + κ (conjugate τ) := by
  have := g.norm (BaseChangeAndInduction.TateHarmonicGaussians.jc ⟨.mk τ, τ, n, rfl⟩ (.mk0 2 two_ne_zero))
  rw [heckeChar_at_complexPlace h, BaseChangeAndInduction.TateHarmonicGaussians.ideleNorm_complexPlace] at this
  have := congrArg Real.log this
  simp [Real.log_rpow, Real.log_mul, zpow_ne_zero] at this
  refine mul_right_cancel₀ (Real.log_pos one_lt_two).ne' ?_
  rcases InfinitePlace.embedding_mk_eq τ with e | e <;> simp only [e, star_star] at this <;> linarith

def Dual (η η' : Hecke K) : Prop := ∀ v, lo η' v = (lo η v)⁻¹ * WeilDeligneTheory.E.om _ 1

theorem Dual.sa (d : Dual η η') (v) : sa η' v = (sa η v)⁻¹ * (v.asIdeal.absNorm : ℂ) ^ (-1 : ℂ) := by
  classical
  have := satake_mul_unramifiedChar (χ := (lo η v)⁻¹) (lo_cont η v).inv 1 (LocalCoefficients.Loc.od_uniformizer _)
  rw [← d v, sat_inv] at this
  exact (if_congr (cond_zero (lo_cont η' v)) rfl rfl).trans this

theorem hc_eq {ω : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ} {χ : (WeilDeligneTheory.ptV K v).Kˣ →* ℂˣ} {z} (c : Continuous χ) (e : ClassFieldsTheory.H.lc ω v = χ * WeilDeligneTheory.E.om _ z) :
    ClassFieldsTheory.hc ω v = sat _ χ * (v.asIdeal.absNorm : ℂ) ^ (-z) := by
  have := satake_mul_unramifiedChar c z (ex_pi v).choose_spec
  rw [← e] at this
  exact Eq.trans (by unfold ClassFieldsTheory.hc; congr!) this

variable [IsTotallyComplex K] (g : Gen η x) (g' : Gen η' x') (d : Dual η η') (al : LocalCoefficients.Alg η (-κ)) {n : ℕ} {τ : Fin n → K →+* ℂ}
  (bij : Function.Bijective (Sum.elim τ fun i => conjugate (τ i))) (crit : ∀ i, 1 ≤ κ (τ i) ∧ κ (conjugate (τ i)) ≤ 0)

def gInf (a b : ℤ) : ℂ := I ^ (a - b) * (Gammaℂ a)⁻¹ / (Gammaℂ (1 - b))⁻¹

include g al in
theorem exists_unitary : ∃ ω, BaseChangeAndInduction.TateHarmonicGaussians.HasInfinityType ω (BaseChangeAndInduction.TateHarmonicGaussians.pp 0 fun w => κ w.1.embedding - κ (conjugate w.1.embedding)) 0 ∧
    ∀ v, ClassFieldsTheory.H.lc ω v = lo η v * WeilDeligneTheory.E.om _ (-x) := by
  have hμ (y) : ((η.hmul (Hecke.abs K (-x))).χ y : ℂ) = η.χ y * (abI y : ℂ) ^ (-x : ℂ) := rfl
  have m : BaseChangeAndInduction.TateHarmonicGaussians.mn (k := K) 0 0 = 0 := by simp [BaseChangeAndInduction.TateHarmonicGaussians.mn]
  have := BaseChangeAndInduction.TateHarmonicGaussians.hasInfinityType_normalisation (μ := η.hmul (Hecke.abs K (-x))) (e := 0) (t := 0) (r := 0) (l := fun w => κ w.1.embedding - κ (conjugate w.1.embedding))
    (fun y => by rw [hμ, norm_mul, g.norm, norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ y), ← Real.rpow_add (AutomorphicRepresentationsGL.ideleNorm_pos₂ y)]; simp)
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2).elim, fun w u => (hμ (BaseChangeAndInduction.TateHarmonicGaussians.jc w u)).trans ?_⟩
  · rw [m, show BaseChangeAndInduction.TateHarmonicGaussians.tt (k := K) 0 0 = 0 by ext; simp [BaseChangeAndInduction.TateHarmonicGaussians.tt, m]] at this
    refine ⟨_, this, fun v => ?_⟩
    rw [← lo_abs, ← lo_mul, lo, BaseChangeAndInduction.TateHarmonicGaussians.loc_nz _ 0]; ext; simp [unramifiedChar_val]
  have e : (2 * x : ℂ) = (κ w.1.embedding + κ (conjugate w.1.embedding) : ℤ) := by exact_mod_cast weight g al (InfinitePlace.isComplex_iff.1 w.2)
  have u0 : (‖u.1‖ : ℂ) ≠ 0 := by simp
  rw [heckeChar_at_complexPlace al, BaseChangeAndInduction.TateHarmonicGaussians.ideleNorm_complexPlace, ← Real.rpow_two, ← cpow_mul_ofReal_nonneg (norm_nonneg _), ofReal_ofNat, mul_neg, e, cpow_neg, cpow_intCast,
    eq_div_of_mul_eq u.ne_zero (conj_mul' u.1)]
  simp only [AutomorphicRepresentationsGL.chC, Pi.zero_apply, ofReal_zero, zero_mul, mul_zero, cpow_zero, div_zpow, sq, mul_zpow, zpow_add₀ u0, zpow_sub₀ u0, zpow_sub₀ u.ne_zero]
  field_simp

include g g' d al bij crit

theorem lFunction_functional_equation {R : Finset (Pl K)} (out : ∀ v ∉ R, ∀ s, ep η v s = 1) :
    br η ∅ ∅ 0 = (∏ i, gInf (κ (τ i)) (κ (conjugate (τ i)))) * (∏ v ∈ R, ep η v 0) * br η' ∅ ∅ 0 := by
  obtain ⟨ω, Q, loc⟩ := exists_unitary g al
  obtain ⟨f, f', df, df', h1, h2, -⟩ := BaseChangeAndInduction.TateHarmonicGaussians.hfe Q
  have ne (i) : conjugate (τ i) ≠ τ i := bij.1.ne (Sum.inr_ne_inl (a := i) (b := i))
  have : IsEmpty {w : InfinitePlace K // w.IsReal} := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  have prod {_ : Fintype (ClassFieldsTheory.Th.ComplexPlace₃ K)} (F : ℤ → ℂ) :
      ∏ i, F (κ (τ i) - κ (conjugate (τ i))) = ∏ w : ClassFieldsTheory.Th.ComplexPlace₃ K, F (κ w.1.embedding - κ (conjugate w.1.embedding)).natAbs := by
    refine Fintype.prod_bijective (fun i => ⟨.mk (τ i), τ i, ne i, rfl⟩) ⟨fun i j e => ?_, fun w => ?_⟩ _ _ fun i => congrArg F ?_
    · rcases InfinitePlace.mk_eq_iff.1 (congrArg Subtype.val e) with e | e
      exacts [Sum.inl_injective (bij.1 e), (Sum.inr_ne_inl (@bij.1 (.inr i) (.inl j) e)).elim]
    · obtain ⟨i | i, e⟩ := bij.2 w.1.embedding <;> refine ⟨i, Subtype.ext ((InfinitePlace.mk_eq_iff.2 ?_).trans w.1.mk_embedding)⟩
      exacts [.inl e, .inr e]
    · have := crit i
      rcases InfinitePlace.embedding_mk_eq (τ i) with e | e <;> simp only [e, star_star] <;> omega
  let A (s : ℂ) := ∏ i, (Gammaℂ (s + (κ (τ i) - κ (conjugate (τ i)) : ℤ) / 2))⁻¹
  have dA : Differentiable ℂ A := .fun_finset_prod fun i _ => by
    simp only [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_Gammaℝ_inv.comp (by fun_prop)).mul (differentiable_Gammaℝ_inv.comp (by fun_prop))
  have cont {η : Hecke K} {x z} (g : Gen η x) {f : ℂ → ℂ} (df : Differentiable ℂ f) {c : Pl K → ℂ} (le : ∀ v, ‖c v‖ ≤ 1) {q : BaseChangeAndInduction.TateHarmonicGaussians.ArchimedeanSignWeight K}
      (h : ∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * BaseChangeAndInduction.TateHarmonicGaussians.ArchimedeanGammaProduct q 0 s * ClassFieldsTheory.EulerProductLFunction c s)
      (hq : ∀ w, (q.2 w).natAbs = (κ w.1.embedding - κ (conjugate w.1.embedding)).natAbs)
      (hc : ∀ v, c v = sa η v * (v.asIdeal.absNorm : ℂ) ^ (-z)) : (fun s => f s * A s) = fun s => s * (1 - s) * br η ∅ ∅ (z + s) := by
    have := (g.isEntireLGammaQuotient_bracket Set.finite_empty le_rfl).1
    refine LocalCoefficients.GlobalHeckeLFunctions.id_thm (by fun_prop) (by fun_prop) (max 1 (1 - x - z.re)) fun s hs => ?_
    obtain ⟨a, b⟩ := max_lt_iff.1 hs
    have G0 := BaseChangeAndInduction.TateHarmonicGaussians.archimedeanGammaProduct_ne_zero (t := 0) q (one_pos.trans a)
    have : A s = (BaseChangeAndInduction.TateHarmonicGaussians.ArchimedeanGammaProduct q 0 s)⁻¹ := by
      simp only [BaseChangeAndInduction.TateHarmonicGaussians.ArchimedeanGammaProduct, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hq, Pi.zero_apply, ofReal_zero, zero_mul, zero_div, add_zero, ← Finset.prod_inv_distrib]
      exact prod fun l => (Gammaℂ (s + l / 2))⁻¹
    rw [h s a, this, (hasProd_eulerFactor_bracket g (s := z + s) (by rw [add_re]; linarith)).unique ((LocalCoefficients.GlobalHeckeLFunctions.hasProd_eulerFactor_Lf le a).congr_fun fun v => by
      rw [eu, neg_add, cpow_add _ _ (abs_ne v), ← mul_assoc, ← hc]; rfl)]
    field_simp
  have I1 := cont g df (BaseChangeAndInduction.TateHarmonicGaussians.norm_heckeCoefficient_le_one Q) (fun s h => (h1 s h).1) (fun _ => Int.natAbs_neg _) fun v => hc_eq (lo_cont η v) (loc v)
  rw [neg_zero] at h1
  have I2 := cont (z := x - 1) g' df' (BaseChangeAndInduction.TateHarmonicGaussians.norm_heckeCoefficient_le_one Q.inv) (fun s h => (h1 s h).2) (fun _ => (Int.natAbs_neg _).trans (Int.natAbs_neg _))
    fun v => hc_eq (χ := lo η' v) (lo_cont η' v) (by
      rw [show ClassFieldsTheory.H.lc ω⁻¹ v = (ClassFieldsTheory.H.lc ω v)⁻¹ from rfl, loc, d v]; ext u
      simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_inv_eq_inv_val, unramifiedChar_val, mul_inv, mul_assoc, ← cpow_neg,
        ← cpow_add _ _ (ClassFieldsTheory.H.q_ne _)]
      congr 2; ring)
  have E (s v) : ClassFieldsTheory.heckeLocalEpsilon K ω s v = ep η v (-x + s) := by
    rw [ep, epsilonFactor_eq_tate]
    refine congrArg (WeilDeligneTheory.tate _ · _ _) (?_ : ClassFieldsTheory.H.lc ω v * _ = _)
    rw [loc]; ext u
    simp only [MonoidHom.mul_apply, Units.val_mul, unramifiedChar_val, mul_assoc, mul_add, cpow_add _ _ (ClassFieldsTheory.H.q_ne _)]
  simp only [E, fun s => finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.2 fun v (h : v ∉ (R : Set _)) => out v h s),
    BaseChangeAndInduction.TateHarmonicGaussians.epsilon_eq_prod_local_constants, Finset.univ_eq_empty, Finset.prod_empty, one_mul, ← zpow_natCast, ← prod (I ^ ·)] at h2
  have key : (fun s => br η ∅ ∅ (-x + s) * A (1 - s)) =
      fun s => (∏ v ∈ R, ep η v (-x + s)) * (∏ i, I ^ (κ (τ i) - κ (conjugate (τ i)))) * br η' ∅ ∅ (x - 1 + (1 - s)) * A s := by
    have := (g.isEntireLGammaQuotient_bracket Set.finite_empty le_rfl).1.continuous
    have := (g'.isEntireLGammaQuotient_bracket Set.finite_empty le_rfl).1.continuous
    have := dA.continuous
    have ce (v) : Continuous (ep η v) := differentiable_epsilonFactor.continuous
    clear_value A
    refine Continuous.ext_on ((dense_compl_singleton 0).diff_singleton 1) (by fun_prop) (by fun_prop) fun s hs =>
      mul_left_cancel₀ (mul_ne_zero hs.1 (sub_ne_zero.2 (Ne.symm hs.2))) ?_
    linear_combination A s * A (1 - s) * h2 s - A (1 - s) * congrFun I1 s +
      (∏ v ∈ R, ep η v (-x + s)) * (∏ i, I ^ (κ (τ i) - κ (conjugate (τ i)))) * A s * congrFun I2 (1 - s)
  have w (i) : (2 * x : ℂ) = κ (τ i) + κ (conjugate (τ i)) := by exact_mod_cast weight g al (ne i)
  have A1 : A x = ∏ i, (Gammaℂ (κ (τ i)))⁻¹ := Finset.prod_congr rfl fun i _ => by congr 2; push_cast; linear_combination w i / 2
  have A2 : A (1 - x) = ∏ i, (Gammaℂ (1 - κ (conjugate (τ i))))⁻¹ := Finset.prod_congr rfl fun i _ => by congr 2; push_cast; linear_combination -w i / 2
  have A0 : A (1 - x) ≠ 0 := A2 ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (mul_ne_zero (by simp)
    (Gamma_ne_zero_of_re_pos (by have := crit i; simp; norm_cast; omega)))
  have := eq_div_of_mul_eq A0 (congrFun key x)
  simp only [neg_add_cancel, sub_add_sub_cancel, sub_self] at this
  simp only [gInf, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← A1, ← A2, this]; ring

theorem bracket_functional_equation [DecidableEq (Pl K)] {R S T : Finset (Pl K)} (out : ∀ v ∉ R, ∀ s, ep η v s = 1) (a : T ⊆ S) (b : S ⊆ R) :
    br η S T 0 = (∏ i, gInf (κ (τ i)) (κ (conjugate (τ i)))) * ((∏ v ∈ R \ S, ep η v 0) * ∏ v ∈ S \ T, (lo η v (-1) : ℂ)) * br η' S ↑(S \ T) 0 := by
  have e (v) : (lo η v (-1) : ℂ) = ep η v 0 * ep η' v 0 := by rw [ep, ep, d v, epsilonFactor_mul_dual (lo_cont η v)]
  have n1 (v) : num η v 0 = eu η' v 0 / ep η v 0 := by simp [num, eu, d.sa]
  have n2 (v) : num η' v 0 = eu η v 0 / ep η' v 0 := by simp [num, eu, d.sa, cpow_neg_one, mul_comm _ (sa η v), abs_ne v]
  have ne (η : Hecke K) (T : Finset _) : ∏ v ∈ T, ep η v 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => epsilonFactor_ne_zero (lo_cont η v) 0
  simp only [bracket_eq_mul_prod g a, bracket_eq_mul_prod g' Finset.sdiff_subset, lFunction_functional_equation g g' d al bij crit out, Finset.sdiff_sdiff_eq_self a, ← Finset.prod_sdiff b,
    ← Finset.prod_sdiff a, e, n1, n2, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have := ne η T; have := ne η' (S \ T)
  field_simp

end ArtinSoluble.C.Zeta.FunctionalEquation₂
