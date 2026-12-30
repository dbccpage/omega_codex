import Gln.Functoriality.SmallRank.LFunctions.GammaStability.KirillovInjectivity
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.RankinSelbergData
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open TemperedForms (trivFam trivialBlocks trivSq)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle} {c a : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {ρ : Representation ℂ (GG n v) V}
abbrev sh (ψ : AddChar (Fv F v) Circle) (a : ℤ) : AddChar (Fv F v) Circle := ψ.mulShift (unif v ^ a).val
theorem sh_inv : sh ψ⁻¹ a = (sh ψ a)⁻¹ := AddChar.ext _ _ fun x => by simp [AddChar.inv_apply]
theorem sh_unr (h : Cond ψ c) : Unram v (sh ψ (-c)) := by
  refine ⟨fun x hx => h.1 ((unif v ^ (-c)).val * x) ?_, ?_⟩
  · rw [norm_mul, norm_unif_zpow, neg_neg]; exact mul_le_of_le_one_right (residueCard_zpow_pos _).le hx
  · obtain ⟨x, p, q⟩ := h.2
    refine ⟨(unif v ^ c).val * x, ?_, by rwa [AddChar.mulShift_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_mul]⟩
    rw [norm_mul, norm_unif_zpow]
    refine (mul_le_mul_of_nonneg_left p (residueCard_zpow_pos _).le).trans_eq ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; simp
theorem sh_cont (h : Continuous ψ) : Continuous (sh ψ a) := h.comp (continuous_const_mul _)
theorem unr_ne (h : Unram v ψ) : ψ ≠ 1 := by rintro rfl; obtain ⟨x, -, h⟩ := h.2; exact h rfl
def HasConstantStep (a : ℤ) (ν : Fin n → ℤ) : Prop := ∀ i j : Fin n, j.val = i + 1 → ν i = ν j + a
theorem Wl_comp_torus_element {ν} (h : HasConstantStep a ν) (w : IsWhittakerFunctionalGL ρ ψ Λ) : IsWhittakerFunctionalGL ρ (sh ψ a) (Λ ∘ₗ ρ (tμ n v ν)) := fun u hu y => by
  rw [LinearMap.comp_apply, ← pi_mul, ← inv_mul_cancel_right (tμ n v ν * u) (tμ n v ν), pi_mul,
    w (tμ n v ν * u * (tμ n v ν)⁻¹) (hu.conj_diagonalGL _), AddChar.mulShift_apply]
  congr 3
  rw [superdiagonalSum_eq_sum, superdiagonalSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with e
  · rw [tμ, diagonalGL_conj_val, h i ⟨i + 1, e⟩ rfl, _root_.zpow_add, Units.val_mul, mul_right_comm, mul_right_comm (unif v ^ _).val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · simp
abbrev sg (v : Pl F) (z : Fin m → ℂ) (i : Fin (trivialBlocks m).r) : Rp (GLv ((trivialBlocks m).B i) v) := (AutomorphicComparison.squareIntegrableRep (trivSq v _)).tw (z i)
abbrev UnramifiedPrincipalSeries₂ (v : Pl F) (z : Fin m → ℂ) : Rp (GG m v) := parabolicProduct (trivialBlocks m) (sg v z)
theorem good_sg (z : Fin m → ℂ) (i) : (sg v z i).Good := good_tw' ⟨(trivSq v _).smooth, (trivSq v _).irr⟩ _
theorem gen_one {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] {σ : Rp (GLv ι v)} (g : σ.Good) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    Generic (reindexToFin σ) ψ := Ja.sc_gen hc h1 (Ja.sc_fin g fun μ _ b => (b fun i j _ => by rw [Subsingleton.elim i j]).elim)
theorem generic_of_rank_one₂ {σ : Rp (GG 1 v)} (g : σ.Good) (hc : Continuous ψ) (h1 : ψ ≠ 1) : Generic σ ψ :=
  Ja.sc_gen hc h1 ⟨one_pos, g, fun c ⟨b, hb⟩ => (hb.ne (Subsingleton.elim _ _)).elim⟩
theorem spherical_whittaker_isCasselmanShalika (hc : Continuous ψ) (h1 : ψ ≠ 1) (hU : Unram v (sh ψ a)) {ν} (h : HasConstantStep a ν) {z : Fin m → ℂ} (hz : ∀ i, (z i).re = 0) :
    ∃ Λ' y' W, WhittakerTypeFunctional (UnramifiedPrincipalSeries₂ v z).π ψ Λ' ∧ centralCharacterNegOne (UnramifiedPrincipalSeries₂ v z) = 1 ∧ IsCasselmanShalika (sh ψ a) (fun i => Xs v (z i)) W ∧
      ∀ g, Wf (UnramifiedPrincipalSeries₂ v z).π Λ' y' (tμ m v ν * g) = W g := by
  obtain ⟨Λ', S⟩ := wt_ind hc h1 (good_sg z) fun i => gen_one (good_sg z i) hc h1
  let 𝔣 := trivFam m v
  have U : 𝔣.Unr := ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩
  have χ : 𝔣.IsSat fun _ => 1 := fun _ _ _ => (MonoidHom.one_apply _).trans (one_smul _ _).symm
  obtain ⟨e⟩ := Sph.exists_equiv U.1
  have E : ParabolicInducedSpace (trivialBlocks m) (sg v z) 0 = 𝔣.InducedFamilySpace z := (Lc.ind_tw 0).trans (by rw [add_zero]; rfl)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := ParabolicInducedSpace (trivialBlocks m) (sg v z) 0) (Λ' ∘ₗ (UnramifiedPrincipalSeries₂ v z).π (tμ m v ν))
  have k : ∀ x : (UnramifiedPrincipalSeries₂ v z).Y, L x.1 = Λ' ((UnramifiedPrincipalSeries₂ v z).π (tμ m v ν) x) := fun x => LinearMap.congr_fun hL x
  have w : 𝔣.IsWhittakerFunctional₂ (sh ψ a) z L := fun u hu ξ p => by
    have := Wl_comp_torus_element h S.w u hu ⟨ξ, E.ge p⟩
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, ← k, ← k] at this
  obtain ⟨W, hW⟩ := Sph.exists_isCasselmanShalika hU (𝔣.y (fun _ => 1) z)
  have f := Sph.cs_fam e hU U χ w hW
  have p := E.ge (Sph.ofL_mem_Pi e U χ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0))
  have gn := Sph.gen_Pi e U χ (z := z) (fun i j _ => ((hz j).trans (hz i).symm).le) one_ne_zero
  rw [one_smul] at gn
  generalize Sph.ofL e _ (Sph.fE (Sph.Φy_L (Sph.y_ne U.1 χ z)) 0) = φ at f p gn
  have n0 : L φ ≠ 0 := fun z0 => S.ne (comp_inj (g := tμ m v ν) (LinearMap.ext fun x => by
    have : 𝔣.InducedFamilySpace z ≤ LinearMap.ker L := gn ▸ Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact (f b).trans (mul_eq_zero_of_left z0 _))
    exact (k x).symm.trans (this (E.le x.2))))
  have q : ∀ g, Wf (UnramifiedPrincipalSeries₂ v z).π Λ' ((L φ)⁻¹ • ⟨φ, p⟩) (tμ m v ν * g) = W g := fun g => by
    rw [Wf, pi_mul, map_smul, map_smul, map_smul, ← k]
    exact (congrArg _ (f g)).trans (inv_mul_cancel_left₀ n0 _)
  have hW' : IsCasselmanShalika (sh ψ a) (fun i => Xs v (z i)) W := by convert hW using 2; exact (one_mul _).symm
  refine ⟨Λ', _, W, S, ?_, hW', q⟩
  have K : ∀ κ ∈ IntegralGLSubgroup v (Fin m), W κ = 1 := fun κ hκ => by
    simpa [δnh, show Antitone (0 : Fin m → ℤ) from antitone_const, LC.schur_zero] using hW' 1 0 κ hκ UniT.one
  have a1 := q (GeneralLinearGroup.scalar _ (-1))
  have a2 := q 1
  rw [K _ (one_mem _), mul_one] at a2
  rw [K _ (mem_integralGLSubgroup.2 ⟨fun i j => by by_cases e : i = j <;> simp [e], fun i j => by
    rw [← map_inv]; by_cases e : i = j <;> simp [e]⟩), Wf, pi_mul, RankinSelbergGammaFactors.X.sgn_spec ⟨_, S⟩] at a1
  rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul] at a1
  exact (mul_one _).symm.trans ((congrArg _ a2.symm).trans a1)
end
variable {x : WeilDeligneTheory.Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {ρ : Rp (GG n x.v)} {c : ℂ} {f : ℤ}
theorem continuous_residueCardPow_zpow (f : ℤ) : Continuous fun s => Xs x.v s ^ f :=
  (continuous_neg.const_cpow (.inl qc0)).zpow₀ f fun s => .inl (residueCardNegPow_ne_zero s)
theorem cpow_neg_mul_eq_residueCardPow_zpow (f : ℤ) (s : ℂ) : (qv x.v : ℂ) ^ (-(f * s)) = Xs x.v s ^ f := by
  rw [Xs, ← Complex.cpow_int_mul]; congr 1; ring
theorem clear {P Pd : ℂ[X]} {ε g : ℂ → ℂ} (e : Ja.Mono x.v ε) (d : Pd.eval 0 = 1) (cg : Continuous g)
    (h : MeromorphicEq (fun s => ε s * evq x.v P s / evq x.v Pd (1 - s)) g) (s) :
    ε s * P.eval (Xs x.v s) = g s * Pd.eval (Xs x.v (1 - s)) := by
  have D : Differentiable ℂ (Xs x.v) := differentiable_neg.const_cpow (.inl qc0)
  have D2 : Differentiable ℂ fun s => Pd.eval (Xs x.v (1 - s)) := Pd.differentiable.comp (D.comp (by fun_prop))
  obtain ⟨s0, h0⟩ := (ev_refl (v := x.v) d).exists
  obtain ⟨a, k, -, e⟩ := e
  refine congrFun (MeromorphicEq.eq_of_cont (f := fun s => ε s * P.eval (Xs x.v s)) (g := fun s => g s * Pd.eval (Xs x.v (1 - s))) ?_
    (Continuous.mul ?_ (P.continuous.comp D.continuous)) (cg.mul D2.continuous)) s
  · filter_upwards [h, (isMeromorphicNowhereLocallyZero_of_entire D2 h0).ne] with s p q
    exact (div_eq_iff q).1 p
  · simp only [funext e, cpow_neg_mul_eq_residueCardPow_zpow]; exact continuous_const.mul (continuous_residueCardPow_zpow k)
theorem functional_equation_unramified_principalSeries (g1 : GammaFactorDependsOnSupports) (g2 : GamOps) (G : WeilDeligneTheory.GoodPsi x ψ) (hn : 0 < n) (hm : 0 < m) (g : ρ.Good) (w : Generic ρ ψ)
    (h : MeromorphicEq (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) fun s => c * (qv x.v : ℂ) ^ (-(f * s))) (z : Fin m → ℂ) {P Pd ε}
    (L : HasPairLAndEpsilonFactors ρ (UnramifiedPrincipalSeries₂ x.v z) ψ P Pd ε) (s) :
    ε s * P.eval (Xs x.v s) = c ^ m * (∏ i, Xs x.v (z i)) ^ f * Xs x.v s ^ (m * f) * Pd.eval (Xs x.v (1 - s)) := by
  have gi := fun i => gen_one (good_sg (v := x.v) z i) G.1 G.2
  have go : ∀ i, (reindexToFin (sg x.v z i)).Good := fun i => Lc.good_reidx (Fintype.equivFin _).symm (good_sg (v := x.v) z i)
  choose Q Qd η l using fun i => exists_LE hn (card_B i) (wt_good G.1 G.2 g w) (wt_good G.1 G.2 (go i) (gi i))
  have M := (j31 x m n _ (sg x.v z) ρ ψ P Pd ε Q Qd η hm hn G (fun i => ⟨good_sg z i, gi i⟩) g w).2 L l
  have c1 : Continuous (1 : Chr x) := continuous_const
  have w1 : Generic (LocalCoefficients.chr x 1) ψ := generic_of_rank_one₂ (good_chr c1) G.1 G.2
  have k : ∀ i s, η i s * (Q i).eval (Xs x.v s) = c * Xs x.v (s + z i) ^ f * (Qd i).eval (Xs x.v (1 - s)) := fun i => by
    have a := g1 x _ _ ρ _ ψ hn (card_B i) G g (go i) w (gi i)
    have b := g1 x _ _ ρ _ ψ hn one_pos G g (good_chr c1) w w1
    have d : 0 < LinkedSegments.dm (LinkedSegments.cl ρ) := by rw [LinkedSegments.dm_class_eq_card g]; simpa
    have o := g2 x ψ (LinkedSegments.cl ρ) (ch 1) G d (by rw [dim_charClass c1]; exact one_pos) ((generic_class_iff_generic g).2 w) ((generic_class_iff_generic (good_chr c1)).2 w1)
    have e : LinkedSegments.cl (reindexToFin (sg x.v z i)) = tw (nu x (z i)) (ch 1) := by
      rw [ch, tw_nu]
      refine LinkedSegments.cl_eq.2 ⟨Fintype.equivOfCardEq (by simp), LinearEquiv.refl ℂ ℂ, fun g y => ?_⟩
      show (‖_‖ : ℂ) ^ z i • y = (‖_‖ : ℂ) ^ z i • (((1 : ℂˣ) : ℂ) • y)
      rw [Units.val_one, one_smul]
      exact congrArg (fun t : x.K => (‖t‖ : ℂ) ^ z i • y) ((Lc.det_reindexGL₂ _ _).trans (Lc.det_reindexGL₂ _ _))
    refine clear (Ja.mono_LE g (go i) G.1 G.2 w (gi i) (l i)) (LE.one (l i)).2
      (continuous_const.mul ((continuous_residueCardPow_zpow f).comp (continuous_add_const _))) ?_
    rw [← funext (a.1 _ _ _ (l i)), ← a.2.1, e]
    refine (o.2.1 _ (nu_cont _)).symm.trans ((o.2.2.1 _).trans ?_)
    rw [ch, b.2.1]
    simpa only [cpow_neg_mul_eq_residueCardPow_zpow] using h.shift (z i)
  have wI := wt_ind G.1 G.2 (good_sg z) gi
  refine congrFun (La.ext ((epsilon_laurent_of_lEpsilonFactors (wt_good G.1 G.2 g w) wI L).mul (isLaurentPolynomialIn_eval P))
    (((isLaurentPolynomialIn_const (c ^ m * (∏ i, Xs x.v (z i)) ^ f)).mul (laurent_residuePower_zpow (m * f))).mul (La.refl (isLaurentPolynomialIn_eval Pd))) ?_) s
  filter_upwards [eventually_all.2 fun i => ev_refl (v := x.v) (LE.one (l i)).2] with s q
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => q i) ((M s).trans ?_)
  rw [Finset.prod_congr rfl (f := fun i => η i s * evq x.v (Q i) s) fun i _ => k i s]
  simp only [Finset.prod_mul_distrib, residueCardPow_add, mul_zpow, Finset.prod_const, Finset.card_univ, Finset.prod_zpow, Pi.mul_apply,
    show Fintype.card (Fin (trivialBlocks m).r) = m from Fintype.card_fin m, mul_comm (m : ℤ), _root_.zpow_mul, zpow_natCast, evq]
  exact (by intros; ring : ∀ A B C D E : ℂ, A * (B * C) * D * E = A * C * B * E * D) _ _ _ _ _
end BaseChangeAndInduction.S1
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c a : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ}
theorem cond_inv (h : Cond ψ c) : Cond ψ⁻¹ c := ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
  let ⟨x, a, b⟩ := h.2; ⟨x, a, by rwa [AddChar.inv_apply', inv_ne_one]⟩⟩
theorem unr_cond (h : Unram v ψ) : Cond ψ 0 := ⟨by simpa using h.1, by simpa using h.2⟩
theorem invTranspose_mem_integralGL {κ} (hk : κ ∈ IntegralGLSubgroup v (Fin n)) : invTranspose κ ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨fun a b => (mem_integralGLSubgroup.1 hk).2 b a, fun a b => (mem_integralGLSubgroup.1 hk).1 b a⟩
theorem dom {π : Representation ℂ (GG n v) V} (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {x} (hx : ∀ κ ∈ IntegralGLSubgroup v (Fin n), π κ x = x) {μ}
    (e : Λ (π (tμ n v μ) x) ≠ 0) (i j : Fin n) (l : j.val = i + 1) : μ j - c ≤ μ i := by
  by_contra! b
  obtain ⟨a, a1, a2⟩ := h.2
  have ij : i < j := by show i.val < j.val; omega
  have := hΛ _ (GelfandKazhdan.unitriangular_transvection ij a) (π (tμ n v μ) x)
  rw [← pi_mul, Sph.tv_mul_torus_eq_torus_mul_tv, pi_mul, hx _ (mem_integralGL_iff_norm_det.2 ⟨fun s t => ?_, by rw [(GelfandKazhdan.unitriangular_transvection ij _).det, norm_one]⟩), GelfandKazhdan.supA_tv_eq_ite_mul,
    if_pos l, one_mul] at this
  · exact a2 (Circle.coe_eq_one.1 ((mul_eq_right₀ e).1 this.symm))
  rw [WhittakerFunctionals.transvectionGL_val_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsIntegralMatrix₃.one s t) ?_)
  split_ifs
  · rw [norm_mul, norm_unif_zpow]
    refine (mul_le_mul_of_nonneg_left a1 (residueCard_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact (residueCard_zpow_mono (l := 0) (by omega)).trans_eq (zpow_zero _)
  · simp
variable {ρ : Representation ℂ (GG (k + 1 + 1) v) V}
theorem fix_of (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) {y y'} (h : ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin (k + 1)),
    Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) = Wf ρ Λ y' (emb (k + 1).le_succ (tμ _ v μ * κ))) : y = y' :=
  sub_eq_zero.1 (kirillov_injective₂ k.succ_pos S fun g => by
    obtain ⟨u, μ, κ, a, b, rfl⟩ := iwasawa_GL g
    rw [mul_assoc, map_mul, S.uni (emb_uni _ b), Wf, map_sub, map_sub]
    exact mul_eq_zero_of_right _ (sub_eq_zero.2 (h μ κ a)))
theorem fix_x (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) (h : Cond ψ c) {y} {R : ℤ} (hy : ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin (k + 1)),
    Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) ≠ 0 → -R ≤ μ (Fin.last k)) {u} (hu : ‖u‖ ≤ qv v ^ (c - R)) :
    ρ (xk (k + 1).lt_succ_self u) y = y := fix_of S fun μ κ a => by
  rw [Wf, ← pi_mul, embed_mul_columnUnipotent, ← Wf, S.uni (uniT_xk _ _), supA_xk_eq_dotProduct]
  by_cases z : Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) = 0
  · rw [z, mul_zero]
  rw [dotProduct_comm, dotProduct_mulVec, h.dot_triv (k := R) ?_ hu, Circle.coe_one, one_mul]
  rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K a]
  refine (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 fun i => ?_
  rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply]
  split_ifs
  · rw [norm_unif_zpow]; exact residueCard_zpow_mono (by have := hy μ κ a z; omega)
  · exact norm_zero.le.trans (residueCard_zpow_pos _).le
theorem test (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) (h : Unram v ψ) : ∃ y, (∀ κ ∈ IntegralGLSubgroup v (Fin (k + 1)), ρ (emb (k + 1).le_succ κ) y = y) ∧
    (∀ u, ‖u‖ ≤ 1 → ρ (xk (k + 1).lt_succ_self u) y = y) ∧
    ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin (k + 1)), Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) = if μ = 0 then 1 else 0 := by
  let T : V →ₗ[ℂ] FnL (k + 1 + 1) v := LinearMap.pi fun g => Λ ∘ₗ ρ g
  have eT : ∀ y, T y = Wf ρ Λ y := fun _ => rfl
  obtain ⟨y1, e1⟩ := S.one
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := WhittakerFunctionals.inKirS _ S.c S.c1 (LinearMap.range T) (fun e => by
      have : T y1 = 0 := (Submodule.mem_bot ℂ).1 (e ▸ ⟨y1, rfl⟩)
      simpa [eT, Wf, e1] using congrFun this 1)
    (by rintro g _ ⟨y, rfl⟩; exact ⟨ρ g y, (rt_Wf_eq_Wf_apply y g).symm⟩)
    (by rintro _ ⟨y, rfl⟩; exact smooth_of_eventually_rightTranslate_eq ((Jac.smooth_iff.1 S.s y).mono fun j e => by rw [eT, rt_Wf_eq_Wf_apply, e]))
    (by rintro _ ⟨y, rfl⟩ u hu g; exact S.uni hu y g) _ integralGLSubgroup_open le_rfl fun u a b => h.1 _ (by
      rw [superdiagonalSum_eq_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      split_ifs
      · exact (mem_integralGLSubgroup.1 a).1 _ _
      · simp)
  have f : ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin (k + 1)), Wf ρ Λ y (emb (k + 1).le_succ (tμ _ v μ * κ)) = if μ = 0 then 1 else 0 :=
    fun μ κ a => by
    split_ifs with e
    · exact (hy _ (eA_vecMul_emb _)).1 (emb_K _ (by simpa [e] using a))
    · by_contra z
      obtain ⟨u, p, q⟩ := (hy _ (eA_vecMul_emb _)).2 z
      have := iwasawa_unique (μ := MirabolicRankinSelberg.ext _ μ) (μ' := 0) UniT.one p (emb_K (k + 1).le_succ a) q (by simp [← emb_t (k + 1).le_succ])
      exact e (funext fun i => by simpa [MirabolicRankinSelberg.ext, i.is_le] using congrFun this i.castSucc)
  refine ⟨y, fun κ a => fix_of S fun μ κ' b => ?_, fun u hu => fix_x S (unr_cond h) (R := 0) (fun μ κ a z => ?_) (by simpa), f⟩
  · rw [f μ κ' b, ← f μ _ (mul_mem b a), Wf, ← pi_mul, ← map_mul, mul_assoc]; rfl
  · rw [f μ κ a] at z
    simp [show μ = 0 by simpa using z]
def arithmeticCoweight (a : ℤ) (m : ℕ) : Fin m → ℤ := fun i => a * (m - i)
theorem st_nu : HasConstantStep a (arithmeticCoweight a m) := fun i j e => by simp only [arithmeticCoweight, e]; push_cast; ring
theorem st_ext : HasConstantStep a (MirabolicRankinSelberg.ext (m + 1) (arithmeticCoweight a m)) := by
  have : ∀ i : Fin (m + 1), MirabolicRankinSelberg.ext (m + 1) (arithmeticCoweight a m) i = a * (m - i) := fun i => by
    rw [MirabolicRankinSelberg.ext]; split_ifs with e
    · rfl
    · rw [show i.val = m by omega]; simp
  intro i j e; simp only [this, e]; push_cast; ring
theorem WS_comp_torus_element {ρ : Representation ℂ (GG n v) V} (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) (h : Unram v (sh ψ a)) {ν} (s : HasConstantStep a ν) :
    MirabolicRankinSelberg.WhittakerFunctionalData ρ (sh ψ a) (Λ ∘ₗ ρ (tμ n v ν)) := ⟨sh_cont S.c, unr_ne h, S.s, S.i, Wl_comp_torus_element s S.w,
  fun e => S.ne (comp_inj (e.trans (LinearMap.zero_comp _).symm))⟩
def ReverseNegShiftEquiv (ν : Fin m → ℤ) : (Fin m → ℤ) ≃ (Fin m → ℤ) :=
  ⟨fun l i => -l i.rev - ν i.rev, fun μ i => -μ i.rev - ν i, fun l => by funext i; simp, fun l => by funext i; simp⟩
end
variable {x : WeilDeligneTheory.Pt} {k : ℕ} {ψ : AddChar x.K Circle} {ρ : Rp (GG (k + 1 + 1) x.v)} {c f : ℤ} {C : ℂ} {Λ : ρ.Y →ₗ[ℂ] ℂ}
theorem dual_supp (g1 : GammaFactorDependsOnSupports) (g2 : GamOps) (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) (hc : Cond ψ c) (w : Generic ρ ψ)
    (h : MeromorphicEq (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) fun s => C * (qv x.v : ℂ) ^ (-(f * s))) {y}
    (yK : ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), ρ.π (emb (k + 1).le_succ κ) y = y)
    (hy : ∀ μ, ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), Wf ρ.π Λ y (emb (k + 1).le_succ (tμ _ x.v (arithmeticCoweight (-c) _) * (tμ _ x.v μ * κ))) =
      if μ = 0 then 1 else 0) (μ) (κ) (hκ : κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)))
    (z : Wf (tρ ρ.π) (tΛ ρ.π Λ) y (emb (k + 1).le_succ (tμ _ x.v μ * κ)) ≠ 0) : -(f - c * (k + 1)) ≤ μ (Fin.last k) := by
  classical
  set ν := arithmeticCoweight (-c) (k + 1) with hν
  have T := whittakerTypeFunctional_of_mirabolic S
  let H := fun μ => Wf (tρ ρ.π) (tΛ ρ.π Λ) y (emb (k + 1).le_succ (tμ _ x.v μ))
  have tK : ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), tρ ρ.π (emb (k + 1).le_succ κ) y = y := fun κ a => by
    rw [tρ_app, inverseTranspose_embed, yK _ (invTranspose_mem_integralGL a)]
  have HK : ∀ μ, ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), Wf (tρ ρ.π) (tΛ ρ.π Λ) y (emb (k + 1).le_succ (tμ _ x.v μ * κ)) = H μ :=
    fun μ κ a => by rw [Wf, map_mul, pi_mul, tK κ a]; rfl
  have an : ∀ l, H (ReverseNegShiftEquiv ν l) ≠ 0 → Antitone l := fun l e => Fin.antitone_iff_succ_le.2 fun i => by
    have := dom (π := (tρ ρ.π).comp (emb (k + 1).le_succ)) (cond_inv hc) (fun u hu y => by
      rw [← emb_sup (k + 1).le_succ]; exact S.tilde_whittakerData.w _ (emb_uni _ hu) y) tK e i.succ.rev i.castSucc.rev (by simp; omega)
    simp only [ReverseNegShiftEquiv, Equiv.coe_fn_mk, Fin.rev_rev, hν, arithmeticCoweight, Fin.val_succ, Fin.val_castSucc] at this
    push_cast at this; linarith
  obtain ⟨L, hL⟩ := exists_support_whittaker_emb T.tilde_whittakerType y
  let N := ∑ i, μ i
  let D := ∑ i, ν i
  let A : ℂ := ((δnh x.v ν ^ 2)⁻¹ : ℝ) * Xs x.v (-(1 / 2)) ^ D
  have := schur_supp k.succ_pos ((fin_deg L N).preimage (ReverseNegShiftEquiv ν).injective.injOn)
    (a := fun l => if ∑ i, ReverseNegShiftEquiv ν l i = N then ((δnh x.v (ReverseNegShiftEquiv ν l) ^ 2)⁻¹ : ℝ) * H (ReverseNegShiftEquiv ν l) * δnh x.v l else 0) (fun l e => by
      have a : ∑ i, ReverseNegShiftEquiv ν l i = N := by_contra fun b => e (if_neg b)
      have b : H (ReverseNegShiftEquiv ν l) ≠ 0 := fun b => e (by simp [b])
      exact ⟨⟨hL _ 1 (one_mem _) (by rwa [mul_one]), a⟩, an l b⟩)
    (C := A * C ^ (k + 1) * kap x.v (D + (k + 1 : ℕ) * f) N) (l := f) (fun t => by
      choose z hz using fun i => Sph.exists_log x.v (Circle.coe_ne_zero (t i)⁻¹)
      have e : (fun i => Xs x.v (z i)) = fun i => (t i : ℂ) := funext fun i => by rw [Xs, Complex.cpow_neg, hz]; simp
      have re : ∀ i, (z i).re = 0 := fun i => by
        have := congrArg (‖·‖) (hz i)
        beta_reduce at this
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), Circle.norm_coe, ← Real.rpow_zero (qv x.v)] at this
        exact (Real.strictMono_rpow_of_base_gt_one (one_lt_residueCard₇ _)).injective this
      obtain ⟨Λ', y', W, S', sg, cs, q⟩ := spherical_whittaker_isCasselmanShalika T.tilde_whittakerType.c T.tilde_whittakerType.c1 (sh_unr (cond_inv hc)) (st_nu (m := k + 1)) re
      obtain ⟨P, Pd, ε, LL⟩ := le_lt T S' (k + 1).lt_succ_self k.succ_pos
      have Wt : ∀ l, ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), Wf _ Λ' y' (tμ _ x.v (ν + l) * κ) =
          if Antitone l then δnh x.v l * schur l fun i => (t i : ℂ) else 0 := fun l κ a => by
        rw [tμ_add, mul_assoc, q, ← e]; simpa using cs 1 l κ a UniT.one
      have := zeta_coefficient_eq_of_functional_equation T S' LL y y' (a := A) (b := A * C ^ (k + 1) * (∏ i, (t i : ℂ)) ^ f) (D := D) (f := (k + 1 : ℕ) * f)
        (.of_forall (zetaIntegral_of_torus_indicator _ fun μ κ a => by
          have p := hy (μ - ν) κ a
          have r := Wt (μ - ν) κ a
          rw [← mul_assoc, ← tμ_add] at p
          rw [add_sub_cancel] at p r
          rw [f0, p, r]
          by_cases e : μ = ν
          · simp [e, show Antitone (0 : Fin (k + 1) → ℤ) from antitone_const, LC.schur_zero, Sph.δnh_zero]
          · simp [e, sub_ne_zero.2 e]))
        (fun s => by
          rw [functional_equation_unramified_principalSeries g1 g2 ⟨S.c, S.c1⟩ (k + 1).succ_pos k.succ_pos ⟨S.s, S.i⟩ w h z (.inl ⟨(k + 1).lt_succ_self, LL⟩), e]
          exact (by intros; ring : ∀ a b c d e : ℂ, a * b * c * d * e = e * a * b * c * d) _ _ _ _ _) N
      rw [sg, one_pow, one_mul, mul_right_comm, cN, tsum_subtype, ← (ReverseNegShiftEquiv ν).tsum_eq] at this
      refine Eq.trans (tsum_congr fun l => ?_) this
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs
      · have : ∀ κ ∈ IntegralGLSubgroup x.v (Fin (k + 1)), f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ (UnramifiedPrincipalSeries₂ x.v z).π) (tΛ (UnramifiedPrincipalSeries₂ x.v z).π Λ') (k + 1).le_succ (y, y')
            (tμ _ x.v (ReverseNegShiftEquiv ν l) * κ) = H (ReverseNegShiftEquiv ν l) * (δnh x.v l * schur l fun i => (t i : ℂ)) := fun κ hκ => by
          rw [f0, HK _ _ hκ]
          by_cases b : H (ReverseNegShiftEquiv ν l) = 0
          · simp [b]
          rw [← if_pos (an l b) (t := δnh x.v l * schur l fun i => (t i : ℂ)) (e := 0),
            ← Wt l _ (mul_mem Jn_mem_integralGL (invTranspose_mem_integralGL hκ)), Wf, Wf, tΛ, LinearMap.comp_apply, tρ_app, ← pi_mul, MirabolicRankinSelberg.inverseTranspose_mul₃, ← mul_assoc,
            Ja.antidiagonal_mul_inverseTranspose, starGL_tμ, mul_assoc]
          congr 6; funext i; simp [ReverseNegShiftEquiv]
        rw [aμ_of this]; ring
      · simp) (μ := (ReverseNegShiftEquiv ν).symm μ) (by
      rw [Equiv.apply_symm_apply, if_pos rfl, ← HK μ κ hκ]
      have := fun μ => (Sph.δnh_pos (v := x.v) (n := k + 1) μ).ne'
      exact mul_ne_zero (mul_ne_zero (by simp [this]) z) (by simp [this]))
  have := congrFun this 0
  simp [ReverseNegShiftEquiv, hν, arithmeticCoweight] at this
  linarith
end BaseChangeAndInduction.S1
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {ρ : Representation ℂ (GG (m + 1) v) V} {y : V}
abbrev LastColumnUnipotent₄ (u : Fin m → Fv F v) : GG (m + 1) v := xk m.lt_succ_self u
abbrev sn (r : Fin m → Fv F v) (d : Fv F v) : Fin (m + 1) → Fv F v := Fin.snoc r d
theorem vecMul_lastColumnUnipotent (r d) (u : Fin m → Fv F v) : sn r d ᵥ* (LastColumnUnipotent₄ u).val = sn r (d + r ⬝ᵥ u) := funext fun j => by
  simp only [vecMul, dotProduct, Fin.sum_univ_castSucc, xk_val_eq_xM, xM_apply_eq_dite, one_apply, Fin.ext_iff]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [add_comm]
  · simp [j.2.ne, j.2.ne', Fin.val_inj]
theorem vecMul_invTranspose_lastColumnUnipotent (r d) (u : Fin m → Fv F v) : sn r d ᵥ* (invTranspose (LastColumnUnipotent₄ (-u))).val = sn (r + d • u) d := funext fun j => by
  have : (invTranspose (LastColumnUnipotent₄ (-u))).val = (xM m.lt_succ_self u)ᵀ := by
    show ((LastColumnUnipotent₄ (-u))⁻¹).valᵀ = _
    rw [columnUnipotent_inv, neg_neg]; rfl
  simp only [this, vecMul, dotProduct, Fin.sum_univ_castSucc, transpose_apply, xM_apply_eq_dite, one_apply, Fin.ext_iff]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [fun j : Fin m => j.2.ne']
  · simp [fun j : Fin m => j.2.ne, Fin.val_inj]
theorem eA_succ_eq_sn : eA (m + 1) (Fv F v) = sn 0 1 := funext fun j => by
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [eA]
  exact j.2.ne
theorem UU_mem_integralGL {u : Fin m → Fv F v} (hu : ‖u‖ ≤ 1) : LastColumnUnipotent₄ u ∈ IntegralGLSubgroup v (Fin (m + 1)) :=
  mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    rw [xk_val_eq_xM, xM_apply_eq_dite]; split_ifs; exacts [(norm_le_pi_norm u _).trans hu, IsIntegralMatrix₃.one a b], by simp [(uniT_xk _ u).det]⟩
def hh (c e r : Fin m → Fv F v) : GG (m + 1) v := invTranspose (LastColumnUnipotent₄ (-c)) * LastColumnUnipotent₄ e * invTranspose (LastColumnUnipotent₄ (-((1 + c ⬝ᵥ e)⁻¹ • (r - c))))
theorem eA_vecMul_hh_eq_sn {c e : Fin m → Fv F v} (r) (h : 1 + c ⬝ᵥ e ≠ 0) : eA _ _ ᵥ* (hh c e r).val = sn r (1 + c ⬝ᵥ e) := by
  rw [hh, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, eA_succ_eq_sn, vecMul_invTranspose_lastColumnUnipotent, vecMul_lastColumnUnipotent, vecMul_invTranspose_lastColumnUnipotent, zero_add, one_smul,
    smul_inv_smul₀ h, add_sub_cancel]
theorem det_invTranspose_lastColumnUnipotent (u : Fin m → Fv F v) : (invTranspose (LastColumnUnipotent₄ u)).val.det = 1 := by
  show ((LastColumnUnipotent₄ u)⁻¹).valᵀ.det = _
  rw [det_transpose, columnUnipotent_inv, (uniT_xk _ _).det]
structure IsFixedVectorAtLevel (ρ : Representation ℂ (GG (m + 1) v) V) (y : V) (e : ℤ) : Prop where
  K : ∀ κ ∈ IntegralGLSubgroup v (Fin m), ρ (emb m.le_succ κ) y = y
  U : ∀ u, ‖u‖ ≤ 1 → ρ (LastColumnUnipotent₄ u) y = y
  L : ∀ u, ‖u‖ ≤ qv v ^ e → ρ (invTranspose (LastColumnUnipotent₄ u)) y = y
theorem IsFixedVectorAtLevel.hh {e} (h : IsFixedVectorAtLevel ρ y e) {c t r : Fin m → Fv F v} (a : ‖c‖ ≤ qv v ^ e) (b : ‖t‖ ≤ 1)
    (d : ‖(1 + c ⬝ᵥ t)⁻¹ • (r - c)‖ ≤ qv v ^ e) : ρ (hh c t r) y = y := by
  rw [S1.hh, pi_mul, pi_mul, h.L _ (by rwa [norm_neg]), h.U _ b, h.L _ (by rwa [norm_neg])]
theorem IsFixedVectorAtLevel.P {e} (h : IsFixedVectorAtLevel ρ y e) {p} (hp : p ∈ IntegralGLSubgroup v (Fin (m + 1))) (r : eA _ _ ᵥ* p.val = eA _ _) : ρ p y = y := by
  obtain ⟨g, u, rfl⟩ := mirabolic_decomposition₂ r
  have i := (mem_integralGL_iff_norm_det.1 hp).1
  have a : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := i j.castSucc (Fin.last m)
    rw [Units.val_mul, xk_val_eq_xM, columnUnipotentMatrix_mul_apply, leadingInclusionMatrix_mulVec] at this
    simpa [emb_val, upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff, j.2.ne] using this
  have b := mul_mem (inv_mem (UU_mem_integralGL a)) hp
  rw [inv_mul_cancel_left, mem_integralGL_iff_norm_det, emb_det] at b
  rw [pi_mul, h.K g (mem_integralGL_iff_norm_det.2 ⟨fun s t => by simpa [emb_val, upperLeftEmbedMatrix_apply] using b.1 s.castSucc t.castSucc, b.2⟩), h.U u a]
theorem norm_single_local (i : Fin m) (a : Fv F v) : ‖(Pi.single i a : Fin m → Fv F v)‖ = ‖a‖ := Pi.norm_single (G := fun _ : Fin m => Fv F v) a
theorem IsFixedVectorAtLevel.lev (hm : 0 < m) {e} (h : IsFixedVectorAtLevel ρ y e) {l : ℕ} (l0 : 0 < l) (le : -(l : ℤ) ≤ e) {g} (hg : g ∈ PrincipalCongruenceSubgroupGL v (Fin (m + 1)) l) :
    ρ g y = y := by
  let i : Fin m := ⟨0, hm⟩
  have c := fun j => (hg.1 (Fin.last m) j).trans_eq (qn l).symm
  have q1 : qv v ^ (-(l : ℤ)) < 1 := zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega)
  set d := g.val (Fin.last m) (Fin.last m) with hd
  have c1 : ‖d - 1‖ ≤ qv v ^ (-(l : ℤ)) := by simpa using c (Fin.last m)
  have n1 : ‖d‖ = 1 := by
    rw [← add_sub_cancel 1 d, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (c1.trans_lt q1).ne'),
      norm_one, max_eq_left (c1.trans q1.le)]
  let r := fun j : Fin m => g.val (Fin.last m) j.castSucc
  have c2 : ‖r‖ ≤ qv v ^ (-(l : ℤ)) := (pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 fun j => by
    simpa [one_apply_ne (Fin.castSucc_lt_last j).ne'] using c j.castSucc
  have e1 : 1 + Pi.single i (d - 1) ⬝ᵥ Pi.single i (1 : Fv F v) = d := by simp
  have a : ‖(Pi.single i (d - 1) : Fin m → Fv F v)‖ ≤ qv v ^ (-(l : ℤ)) := by rwa [norm_single_local]
  have b : ‖(Pi.single i 1 : Fin m → Fv F v)‖ ≤ 1 := by rw [norm_single_local, norm_one]
  have t : ‖(1 + Pi.single i (d - 1) ⬝ᵥ Pi.single i (1 : Fv F v))⁻¹ • (r - Pi.single i (d - 1))‖ ≤ qv v ^ (-(l : ℤ)) := by
    rw [e1, norm_smul, norm_inv, n1, inv_one, one_mul, sub_eq_add_neg]; exact vadd_le c2 (by rwa [norm_neg])
  have k : S1.hh (Pi.single i (d - 1)) (Pi.single i 1) r ∈ IntegralGLSubgroup v _ := mul_mem (mul_mem
    (invTranspose_mem_integralGL (UU_mem_integralGL (by rw [norm_neg]; exact a.trans q1.le))) (UU_mem_integralGL b)) (invTranspose_mem_integralGL (UU_mem_integralGL (by rw [norm_neg]; exact t.trans q1.le)))
  have R := eA_vecMul_hh_eq_sn (c := Pi.single i (d - 1)) (e := Pi.single i 1) r (by rw [e1, ← norm_pos_iff, n1]; exact one_pos)
  have f := h.hh (a.trans (residueCard_zpow_mono le)) b (t.trans (residueCard_zpow_mono le))
  rw [e1] at R
  generalize S1.hh (Pi.single i (d - 1)) (Pi.single i 1) r = w at k R f
  have := h.P (mul_mem (mem_principalCongruenceSubgroupGL_iff.1 hg).1 (inv_mem k)) (by
    rw [Units.val_mul, ← vecMul_vecMul, show eA _ _ ᵥ* g.val = sn r d from funext fun j => by
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂]; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [r, hd], ← R, vecMul_vecMul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, vecMul_one])
  nth_rw 1 [← f] at this
  rwa [← pi_mul, inv_mul_cancel_right] at this
theorem IsFixedVectorAtLevel.low (hm : 0 < m) {e} (h : IsFixedVectorAtLevel ρ y e) (w : IsWhittakerFunctionalGL ρ ψ Λ) (z : ∀ a, ∃ c : ℂ, ρ (GeneralLinearGroup.scalar _ a) = c • 1)
    (y1 : Λ y ≠ 0) (s : ∀ g, Wf ρ Λ y (emb m.le_succ g) ≠ 0 → ‖g.val.det‖ = 1) : e ≤ 0 := by
  by_contra! l
  let i : Fin m := ⟨0, hm⟩
  have n0 : ‖(unif v ^ (-1 : ℤ)).val‖ = qv v := by rw [norm_unif_zpow]; simp
  generalize (unif v ^ (-1 : ℤ)).val = t at n0
  have q := one_lt_residueCard₇ v
  have n1 : ‖1 + t‖ = qv v := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one, n0]; exact q.ne), norm_one, n0, max_eq_right q.le]
  have d0 : 1 + t ≠ 0 := by rw [← norm_pos_iff, n1]; exact residueCard_pos₃ v
  have e1 : 1 + Pi.single i t ⬝ᵥ Pi.single i (1 : Fv F v) = 1 + t := by simp
  have ql : qv v ≤ qv v ^ e := by simpa using residueCard_zpow_mono (v := v) (show 1 ≤ e by omega)
  have f := h.hh (c := Pi.single i t) (t := Pi.single i 1) (r := 0) (by rwa [norm_single_local, n0]) (by rw [norm_single_local, norm_one]) (by
    rw [e1, norm_smul, norm_inv, n1, zero_sub, norm_neg, norm_single_local, n0, inv_mul_cancel₀ (residueCard_ne_zero₄ v)]; exact q.le.trans ql)
  have R := eA_vecMul_hh_eq_sn (c := Pi.single i t) (e := Pi.single i 1) 0 (by rwa [e1])
  have D : (S1.hh (Pi.single i t) (Pi.single i 1) 0).val.det = 1 := by
    simp only [S1.hh, Units.val_mul, det_mul, det_invTranspose_lastColumnUnipotent, (uniT_xk _ _).det, mul_one]
  rw [e1] at R
  generalize S1.hh (Pi.single i t) (Pi.single i 1) 0 = p at R f D
  obtain ⟨g, u, E⟩ := mirabolic_decomposition₂ (p := GeneralLinearGroup.scalar _ (Units.mk0 _ d0)⁻¹ * p) (by
    rw [Units.val_mul, ← vecMul_vecMul]
    show (_ ᵥ* Matrix.scalar _ _) ᵥ* _ = _
    rw [scalar_apply, ← smul_one_eq_diagonal, vecMul_smul, vecMul_one, smul_vecMul, R, eA_succ_eq_sn]
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [d0])
  obtain ⟨c, hc⟩ := z (Units.mk0 _ d0)
  have := s g fun o => y1 (by
    rw [← f, show p = GeneralLinearGroup.scalar _ (Units.mk0 _ d0) * (LastColumnUnipotent₄ u * emb m.le_succ g) by
        rw [← E, map_inv, mul_inv_cancel_left],
      pi_mul, hc, pi_mul, LinearMap.smul_apply, Module.End.one_apply, map_smul, w _ (uniT_xk _ _), show Λ _ = 0 from o]
    simp)
  have k := congrArg (fun g : GG (m + 1) v => ‖g.val.det‖) E
  simp only [Units.val_mul, det_mul, D, (uniT_xk _ _).det, emb_det, one_mul, mul_one, this] at k
  rw [show (GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 _ d0)⁻¹).val = diagonal fun _ => (1 + t)⁻¹ from rfl, det_diagonal] at k
  rw [Finset.prod_const, norm_pow, norm_inv, n1, Finset.card_fin] at k
  exact (pow_lt_one₀ (inv_pos.2 (residueCard_pos₃ v)).le (inv_lt_one_of_one_lt₀ q) m.succ_ne_zero).ne k
end BaseChangeAndInduction.S1
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {x : WeilDeligneTheory.Pt} {n k : ℕ} {ψ χ : AddChar x.K Circle} {f c : ℤ}
theorem lvl_K {g : GG n x.v} (h : ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(k + 1 : ℤ))) : g ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) (k + 1) :=
  (mem_principalCongruenceSubgroupGL_pos k.succ_pos).2 fun i j => ((LocalCoefficients.Loc.k _ _).2 (h i j)).trans_eq (by rw [← qn]; rfl)
theorem conj_ev (D : GG n x.v) (l : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ g ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) (k + 1), D⁻¹ * g * D ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) l := by
  obtain ⟨m, h⟩ := exists_principalCongruenceSubgroupGL (((show Continuous fun g : GG n x.v => D⁻¹ * g * D by fun_prop).tendsto' 1 1 (by simp))
    ((principalCongruenceSubgroupGL_open l).mem_nhds (one_mem _)))
  exact (eventually_ge_atTop m).mono fun k a g b => h g (principalCongruenceSubgroupGL_anti (by omega) b)
theorem lvl_of {ρ : Rp (GG n x.v)} {Λ} (w : IsWhittakerFunctionalGL ρ.π χ Λ) {D y l} (e : Λ (ρ.π D y) ≠ 0) (hy : ∀ g ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) l, ρ.π g y = y)
    (h : ∀ g ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) (k + 1), D⁻¹ * g * D ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) l) : Lvl ρ χ k :=
  ⟨Λ, _, w, e, fun g hg => by
    nth_rw 2 [← hy _ (h g (lvl_K hg))]
    rw [← pi_mul, ← pi_mul, ← mul_assoc, mul_inv_cancel_left]⟩
theorem big (g1 : GammaFactorDependsOnSupports) (g2 : GamOps) (G : WeilDeligneTheory.GoodPsi x ψ) (hc : Cond ψ c) {ρ : Rp (GG (k + 1 + 1) x.v)} (g : ρ.Good)
    (w : Generic ρ ψ) (h : Mono x (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) f) : c * (k + 2) ≤ f ∧ ∃ Λ y, IsWhittakerFunctionalGL ρ.π ψ Λ ∧
      Λ (ρ.π (tμ _ x.v (MirabolicRankinSelberg.ext _ (arithmeticCoweight (-c) (k + 1)))) y) ≠ 0 ∧
      ∀ g ∈ PrincipalCongruenceSubgroupGL x.v (Fin (k + 1 + 1)) ((f - c * (k + 2)).toNat + 1), ρ.π g y = y := by
  obtain ⟨C, -, h⟩ := h
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 g w
  have S0 := WS_comp_torus_element S (sh_unr hc) st_ext
  obtain ⟨y, a, b, e⟩ := test S0 (sh_unr hc)
  have X : IsFixedVectorAtLevel ρ.π y (c * (k + 2) - f) := ⟨a, b, fun u hu => fix_x S.tilde_whittakerData (cond_inv hc) (dual_supp g1 g2 S hc w h a fun μ κ p => by
    rw [← e μ κ p, Wf, map_mul, pi_mul, emb_t]; rfl) (hu.trans_eq (by congr 1; ring))⟩
  have y1 : Λ (ρ.π (tμ _ x.v (MirabolicRankinSelberg.ext _ (arithmeticCoweight (-c) (k + 1)))) y) ≠ 0 := by
    have := e 0 1 (one_mem _)
    rw [if_pos rfl, mul_one, show tμ (k + 1) x.v 0 = 1 by simp, map_one, Wf, map_one] at this
    exact this.trans_ne one_ne_zero
  refine ⟨sub_nonpos.1 (X.low k.succ_pos S0.w (Ld.ex_cc g) y1 fun p z => ?_), Λ, y, S.w, y1,
    fun p => X.lev k.succ_pos (Nat.succ_pos _) (by omega)⟩
  obtain ⟨u, μ, κ, a, b, rfl⟩ := iwasawa_GL p
  rw [mul_assoc, map_mul, S0.uni (emb_uni _ b), e μ κ a] at z
  rw [mul_assoc, Units.val_mul, det_mul, b.det, one_mul, norm_det_torus_mul_integral_eq_one_iff μ a, show μ = 0 from by_contra fun c => z (by simp [c])]
  simp
theorem one (g1 : GammaFactorDependsOnSupports) (G : WeilDeligneTheory.GoodPsi x ψ) {ρ : Rp (GG 1 x.v)} (g : ρ.Good) (h : Mono x (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) f) :
    f = WeilDeligneTheory.cond x (LocalCoefficients.Loc.ch1 ρ) + WeilDeligneTheory.nPsi x ψ := by
  obtain ⟨C, C0, h⟩ := h
  obtain ⟨o, i⟩ := LocalCoefficients.Loc.ch1_spec g
  have c1 : Continuous (1 : Chr x) := continuous_const
  have w := generic_of_rank_one₂ g G.1 G.2
  have w1 := generic_of_rank_one₂ (good_chr c1) G.1 G.2
  obtain ⟨P, Pd, ε, L⟩ := exists_LE one_pos one_pos (wt_good G.1 G.2 g w) (wt_good G.1 G.2 (good_chr c1) w1)
  rw [funext ((g1 x _ _ ρ _ ψ one_pos one_pos G g (good_chr c1) w w1).1 _ _ _ L)] at h
  have e := clear (Ja.mono_LE g (good_chr c1) G.1 G.2 w w1 L) (LE.one L).2
    (by simp only [cpow_neg_mul_eq_residueCardPow_zpow]; exact continuous_const.mul (continuous_residueCardPow_zpow f)) h
  have t := (LocalCoefficients.tate11 x _ 1 ρ _ ψ o c1 (ZelevinskyClassification.sy i) Lc.RIso.refl G).2 _ _ _ L
  generalize LocalCoefficients.Loc.ch1 ρ = ω at o t
  rw [show ω * 1 = ω from MonoidHom.ext fun a => mul_one _] at t
  simp only [LocalCoefficients.Loc.linv o, LocalCoefficients.Loc.linv (show Continuous ⇑ω⁻¹ from o.inv), LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 o G, LocalCoefficients.Loc.al,
    ClassFieldsTheory.H.cond_inv] at t
  have e' := fun s => ((congrArg₂ (· * ·) (t s).2.2 (t s).1).symm.trans (e s)).trans (congrArg _ (t (1 - s)).2.1)
  have q : (qv x.v : ℂ) ^ (-(1 : ℂ)) = ((qv x.v)⁻¹ : ℝ) := by simp [Complex.cpow_neg]
  by_cases z : WeilDeligneTheory.cond x ω = 0
  · obtain ⟨s, hs⟩ := Sph.exists_log x.v (ω (unif x.v)).ne_zero
    have := e' s
    rw [if_pos z, if_pos z, Complex.cpow_neg _ s, hs, mul_inv_cancel₀ (Units.ne_zero _), sub_self, mul_zero, neg_sub,
      Complex.cpow_sub _ _ qc0, hs, eq_comm] at this
    simp [C0, qc0, sub_eq_zero, residueCard_ne_zero₄] at this
    rw [← mul_div_assoc, inv_mul_cancel₀ (Units.ne_zero _), eq_div_iff qc0, one_mul] at this
    exact absurd (by exact_mod_cast this) (one_lt_residueCard₇ x.v).ne'
  · simp only [if_neg z, zero_mul, sub_zero, mul_one, cpow_neg_mul_eq_residueCardPow_zpow] at e'
    have a := e' 0
    have b := e' 1
    simp only [Xs, neg_zero, Complex.cpow_zero, _root_.one_zpow, mul_one] at a
    rw [a, Xs, q, mul_right_inj' C0] at b
    exact (zpow_right_injective₀ (inv_pos.2 (residueCard_pos₃ x.v)) (inv_ne_one.2 (one_lt_residueCard₇ x.v).ne') (by exact_mod_cast b)).symm
theorem lvl_one {ρ : Rp (GG 1 x.v)} (g : ρ.Good) (G : WeilDeligneTheory.GoodPsi x χ) (h : WeilDeligneTheory.cond x (LocalCoefficients.Loc.ch1 ρ) ≤ k) : Lvl ρ χ k := by
  obtain ⟨o, i⟩ := LocalCoefficients.Loc.ch1_spec g
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 g (generic_of_rank_one₂ g G.1 G.2)
  obtain ⟨y, e⟩ := S.one
  refine ⟨Λ, y, S.w, e.trans_ne one_ne_zero, fun p hp => ?_⟩
  rw [LocalCoefficients.Loc.sc_of i, (ClassFieldsTheory.H.tr_iff o).2 (h.trans k.le_succ) _
    (by simpa using (LocalCoefficients.Loc.od_dt_integral_eq_zero ⟨p, (mem_principalCongruenceSubgroupGL_iff.1 (lvl_K hp)).1⟩ ▸ WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ (LocalCoefficients.Loc.dt p) :))
    (by simpa [det_fin_one] using hp 0 0), Units.val_one, one_smul]
end BaseChangeAndInduction.S1
namespace BaseChangeAndInduction
open S1 LocalHarmonicAnalysis SymplecticTransfer
theorem levelBoundedByConductor_of_gammaFactor (g1 : GammaFactorDependsOnSupports) (g2 : GamOps) : LevelBoundedByConductor := fun x ψ m G hm => by
  have G' : WeilDeligneTheory.GoodPsi x ψ⁻¹ := ⟨MirabolicRankinSelberg.cont_inv G.1, inv_ne_one.2 G.2⟩
  obtain _ | _ | k := m
  · omega
  · exact ⟨fun f => ⟨(f - WeilDeligneTheory.nPsi x ψ).toNat, fun ρ g w h => have := one g1 G g h
      ⟨lvl_one g G (by omega), lvl_one g G' (by omega)⟩⟩, WeilDeligneTheory.nPsi x ψ, fun ρ f g w h => by have := one g1 G g h; omega⟩
  obtain ⟨c, hc⟩ := exists_conductor ψ G.1 G.2
  refine ⟨fun f => ?_, _, fun ρ f g w h => (big g1 g2 G hc g w h).1⟩
  let D := tμ (k + 1 + 1) x.v (MirabolicRankinSelberg.ext _ (arithmeticCoweight (-c) (k + 1)))
  obtain ⟨l, a, b⟩ := ((conj_ev D ((f - c * (k + 2)).toNat + 1)).and
    (conj_ev ((dSign _ _)⁻¹ * D) ((f - c * (k + 2)).toNat + 1))).exists
  refine ⟨l, fun ρ g w h => ?_⟩
  obtain ⟨-, Λ, y, p, q, r⟩ := big g1 g2 G hc g w h
  exact ⟨lvl_of p q r a, lvl_of (WhittakerTypeLFactors.wl_inv_comp_dSign p) (by rwa [LinearMap.comp_apply, ← LB.pi_mul, mul_inv_cancel_left]) r b⟩
theorem st1 : LevelBoundedByConductor := levelBoundedByConductor_of_gammaFactor gamLE gamOps
end BaseChangeAndInduction
end
end
