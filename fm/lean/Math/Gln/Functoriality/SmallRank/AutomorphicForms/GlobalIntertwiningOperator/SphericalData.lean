import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.PureTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.SectionLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalTranslates
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem isSection_top_localFlatSection {P f} (hf : IsSec M P 0 f) (s : ℂ) : IsSec M ⊤ s (localFlatTwist M s f) := by
  refine ⟨fun _ => trivial, fun x => ?_, fun a b x => ?_, ?_⟩
  · simp [localFlatTwist, hf.2.1, M.metaplectic_pr_zz_eq_one]
  · simp only [localFlatTwist, LA.pr_mt_mul_nt_mul, AdelicThetaCover.localHeight_siegelParabolic_mul, hf.2.2.1, rightTranslate_smul, smul_smul, zero_add]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (AdelicThetaCover.localHeight_pos₂ _).le,
      Complex.cpow_add _ _ (LA.ofReal_norm_det_ne_zero a)]
    congr 1; ring
  · refine LA.open_of_nhds M _ ?_
    filter_upwards [LA.ev_f M hf.2.2.2, LA.eventually_mem_maximalCompact M] with k hk h2 x
    simp only [localFlatTwist, hk, map_mul, M.projSection, AdelicThetaCover.localHeight_mul_of_mem_Kv _ h2]
theorem localFlatSection_whittaker_eq (hΛ : 𝔣.Jac ψ Λ) {f} (hf : FlatSec M 𝔣 false f) (z : 𝔣.Z) (s : ℂ) (x) {a}
    (ha : a ∈ IntegralGLSubgroup v (Fin n)) : localFlatTwist M s (wh M 𝔣 Λ false z (f z)) x a =
      Λ (fun i => z i + s) (rt a (f (fun i => z i + s) x)) := by
  have iw : LA.SymplecticIwasawaDecomposition n v := iwasawa_Siegel
  rw [E1.flat_lin iw hΛ hf]
  obtain ⟨b, k, hk, e⟩ := (iw (M.pr x)).choose_spec
  have := AdelicThetaCover.localHeight_iwasawa_eq_norm_det (iw (M.pr x)).choose b hk
  rw [← e] at this
  simp only [localFlatTwist, wh, signedDualTwist, tw, LA.aI, this, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, if_false,
    Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup ha, one_mul]
theorem zeta_congr (W Φ) {f g : M.G → GL (Fin n) (Fv F v) → ℂ} (h : ∀ x, f x 1 = g x 1) :
    Zeta M W Φ f = Zeta M W Φ g := by simp only [Zeta, wPhi, h]
theorem zeta_rel (h21 : SectionIntegrandEquivariance M) {ι : Type} [Fintype ι] {W} (hW : FSmooth W) (Φ)
    (g : ι → M.G → GL (Fin n) (Fv F v) → ℂ) (hg : ∀ i, ∃ s, IsSec M ⊤ s (g i))
    (h : ∀ i, iwasawaLOneNorm n v (fun x => W x * wPhi M Φ (g i) x) < ⊤) (c : ι → ℂ)
    (e : ∀ x, ∑ i, c i * g i x 1 = 0) : ∑ i, c i * Zeta M W Φ (g i) = 0 := by
  have := LF.iwasawaIntegral_sum c (fun i x => W x * wPhi M Φ (g i) x)
    (fun i => LF.fs_mul hW (by obtain ⟨s, hs⟩ := hg i; exact (h21 _ _ _ Φ hs).2.1)) h
  refine this.symm.trans ?_
  have : (fun x => ∑ i, c i * (W x * wPhi M Φ (g i) x)) = fun _ => 0 := funext fun x => by
    have := congrArg (W x * (M.ω (M.lift x) Φ).1 (eA n _) * ·) (e (M.lift x))
    simp only [Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp only [wPhi]; ring
  rw [this]; simp [iwasawaIntegral]
theorem cs_tw {y} {W : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (s : ℂ) :
    IsCasselmanShalika ψ (fun i => (qv v : ℂ) ^ (-s) * y i) fun a => (‖a.val.det‖ : ℂ) ^ s * W a := by
  intro u μ k hk hu
  have qc : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
  have c0 : (qv v : ℂ) ^ (-s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, qc]
  have e : ((‖(u * tμ n v μ * k).val.det‖ : ℝ) : ℂ) ^ s = ((qv v : ℂ) ^ (-s)) ^ ∑ i, μ i := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hu.det, one_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one,
      norm_det_tμ, ← Real.rpow_intCast, Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_mul_int,
      ← Complex.cpow_mul]
    · congr 1; push_cast; ring
    all_goals rw [← Complex.ofReal_log (residueCard_pos₃ v).le, ← Complex.ofReal_mul, Complex.ofReal_im]
    exacts [neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le]
  simp only [h u μ k hk hu, e, LC.schur_mul c0]
  split_ifs <;> ring
theorem spherical_zeta_on_line {𝒲} (h23 : UnramifiedZetaComputation M 𝒲) (ho : OddUnram v ψ) (h1 : InHowe n) (h2 : InSchurBd n) (hw : IsWhittakerModel₂ ψ 𝒲) {W}
    (hW : W ∈ 𝒲) (hs : IsNormalizedSphericalSp W) {t y W' g} {Φ : SchwartzBruhatSpace n v} (ht : IsCasselmanShalikaSp t W) (hc : IsCasselmanShalika ψ y W') (hy : ∀ i, y i ≠ 0)
    (hg : IsSph M W' g) (hΦ : Φ.1 = integralVectorIndicator n v) (s : ℂ)
    (hb : ∀ a i, ‖soEig t a * ((qv v : ℂ) ^ (-s) * y i)‖ < qv v ^ (1 / 2 : ℝ)) :
    Zeta M W Φ (localFlatTwist M s g) * ∏ a, ∏ i, (1 - soEig t a * ((qv v : ℂ) ^ (-s) * y i) * (qv v : ℂ) ^ (-1 / 2 : ℂ)) =
      iSym (fun i => (qv v : ℂ) ^ (-s) * y i) (qv v : ℂ)⁻¹ := by
  have qc : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
  have c0 : (qv v : ℂ) ^ (-s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, qc]
  have hf := isSection_top_localFlatSection hg.1 s
  rw [← LF.zeta_untwist W Φ (-s)]
  refine h23 ho h1 h2 hw W hW hs t _ _ _ Φ ht (cs_tw hc s) (fun i => mul_ne_zero c0 (hy i))
    ⟨⟨fun _ => trivial, fun x => ?_, fun a b x => ?_, ?_⟩, ?_, fun x k => ?_⟩ hΦ hb
  · funext a; simp [LF.untwistByDetPower, hf.2.1]
  · funext g
    simp only [LF.untwistByDetPower, hf.2.2.1, Pi.smul_apply, rt, smul_eq_mul, LA.cpow_det_mul, zero_add, neg_neg,
      Complex.cpow_add _ _ (LA.ofReal_norm_det_ne_zero a)]
    ring
  · refine LA.open_of_nhds M _ ?_
    filter_upwards [LA.ev_f M hf.2.2.2] with k hk x
    funext a; simp [LF.untwistByDetPower, hk]
  · funext a; simp [LF.untwistByDetPower, localFlatTwist, hg.2.1, AdelicThetaCover.localHeight_eq_one_of_mem_Kv (one_mem _)]
  · funext a
    have : k.1 ∈ Kv n v := (M.good ho).1 ▸ k.2
    simp only [LF.untwistByDetPower, localFlatTwist, hg.2.2, map_mul, M.projSection, AdelicThetaCover.localHeight_mul_of_mem_Kv _ this]
theorem sph_cs (hS : StSph M) (hG : 𝔣.Good ψ) (hJ : InJac 𝔣 ψ) (hA : InAdm 𝔣) (hC : CasselmanShalikaGL 𝔣 ψ)
    (hd : DualCasselmanShalikaLaurent 𝔣 ψ) (hd' : InSchurDual n) {χ} (hχ : 𝔣.IsSat χ) (h1 : ∀ i, ‖χ i‖ = 1) {z W}
    (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) (hs : IsNormalizedSphericalGL W) : IsCasselmanShalika ψ (𝔣.y χ z) W := by
  obtain ⟨Λ, hΛ⟩ := hJ
  obtain ⟨-, ξ, hξ, hK, h0, hl, -⟩ := (hS hG.1).2 𝔣 hG.2 hA
  obtain ⟨⟨c0, e, -, h⟩, -⟩ := hC hG χ hχ Λ hΛ ξ hξ hK h0
  obtain ⟨W', hW', h⟩ := h z
  obtain ⟨c, hc⟩ := LF.sph_line hΛ (hl z) hW hs
  have s' := ((hd hG.1 hd').1 _ _ (LF.y_ne h1 z) hW').1
  have e1 := hc 1
  rw [h, hs.1, s'.1, mul_one] at e1
  have : W = W' := funext fun a => by rw [hc, h, ← mul_assoc, ← e1, one_mul]
  exact this ▸ hW'
structure SphericalSectionData (M : Mp n v ψ) (𝔣 : Fam n v) (z : 𝔣.Z) (𝒰 : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) (χ : 𝔣.Z)
    (fA fB : M.G → GL (Fin n) (Fv F v) → ℂ) : Prop where
  sat : 𝔣.IsSat χ
  nrm : ∀ i, ‖χ i‖ = 1
  secA : IsSec M 𝒰 0 fA
  sA : IsNormalizedSphericalGL (fA 1)
  cA : IsCasselmanShalika ψ (𝔣.y χ z) (fA 1)
  hA : IsSph M (fA 1) fA
  secB : IsSec M (dualP 𝒰) 0 fB
  cB : IsCasselmanShalika ψ (fun i => (𝔣.y χ z i)⁻¹) (fB 1)
  hB : IsSph M (fB 1) fB
  uniq : ∀ g, IsSec M (dualP 𝒰) 0 g → (∀ x k, g (x * M.s k) 1 = g x 1) → g = g 1 1 • fB
theorem sec_top {P s f} (h : IsSec M P s f) : IsSec M ⊤ s f := ⟨fun _ => trivial, h.2⟩
theorem exists_sphericalSectionData (hS : StSph M) (hG : 𝔣.Good ψ) (hJ : InJac 𝔣 ψ) (hA : InAdm 𝔣) (hC : CasselmanShalikaGL 𝔣 ψ)
    (hd : DualCasselmanShalikaLaurent 𝔣 ψ) (hd' : InSchurDual n) {z 𝒰} (hle : 𝒰 ≤ 𝔣.FamilyWhittakerModel ψ z) (hR : IsRightInvariantSpace 𝒰) (h : ∃ W ∈ 𝒰, IsNormalizedSphericalGL W) :
    ∃ χ fA fB, SphericalSectionData M 𝔣 z 𝒰 χ fA fB := by
  obtain ⟨W, hW, hs⟩ := h
  obtain ⟨⟨χ, hχ, h1⟩, -⟩ := (hS hG.1).2 𝔣 hG.2 hA
  have cs := fun W (hW : W ∈ 𝒰) hs => sph_cs hS hG hJ hA hC hd hd' hχ h1 (hle hW) hs
  have cd := ((hd hG.1 hd').1 _ _ (LF.y_ne h1 z) (cs W hW hs)).2
  have sd := ((hd hG.1 hd').1 _ _ (fun i => inv_ne_zero (LF.y_ne h1 z i)) cd).1
  obtain ⟨fA, a1, a2, a3, a4, a5, a6⟩ := LA.exists_secSph M false 0 W hG.1 hs.2
  obtain ⟨fB, b1, b2, b3, b4, b5, b6⟩ := LA.exists_secSph M false 0 (dualWhittaker₂ W) hG.1 sd.2
  have sA : IsSec M 𝒰 0 fA := ⟨a6 _ hR hW, a1, a2, a4⟩
  have sB : IsSec M (dualP 𝒰) 0 fB := ⟨b6 _ hR.dualP (mem_dualWhittakerSpace.2 ⟨W, hW, rfl⟩), b1, b2, b4⟩
  refine ⟨χ, fA, fB, hχ, h1, sA, a5 ▸ hs, a5 ▸ cs W hW hs, ⟨sec_top sA, rfl, a3⟩, sB, b5 ▸ cd,
    ⟨sec_top sB, rfl, b3⟩, fun g hg hk => ?_⟩
  have n0 : M.nt 0 = 1 := by
    obtain ⟨k, e⟩ := GlobalWeilRepresentation.exists_nt_eq_s_of_intM M hG.1 (b := 0) (fun i j => by simp)
    have : k = 1 := Subtype.ext (by rw [← M.projSection, ← e, M.proj_unipotentLift]; simp)
    rw [e, this, map_one]
  have k2 : ∀ x k, g (x * M.s k) = g x := fun x k => funext fun a => by
    have e := hk (M.mt a * M.nt 0 * x) k
    rw [mul_assoc, hg.2.2.1, hg.2.2.1] at e
    simp only [Pi.smul_apply, rightTranslate_apply₂, one_mul, smul_eq_mul] at e
    exact mul_left_cancel₀ (mul_ne_zero (LA.γ_ne M a) (by simp [Complex.cpow_eq_zero_iff, LA.det_ne])) e
  have k3 : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (g 1) = g 1 := fun k hk => by
    obtain ⟨k', e⟩ := GlobalWeilRepresentation.exists_eq_of_mem_integralGL_of_oddUnramified M hG.1 hk
    have e2 := hg.2.2.1 k 0 1
    rw [n0, mul_one, e, mul_one, ← one_mul (M.s k'), k2, (M.good hG.1).2.2.1 _ (norm_det_integralGLSubgroup hk),
      norm_det_integralGLSubgroup hk] at e2
    simpa using e2.symm
  obtain ⟨G, hG', eG⟩ := mem_dualWhittakerSpace.1 (hg.1 1)
  have k4 : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k G = G := fun k hk => funext fun a => by
    have := congrFun (k3 (starGL k) (starGL_mem_integralGLSubgroup.2 hk)) (starGL ((dSign n _)⁻¹ * a))
    rw [← eG, translate_dualW_eq_dualW_starGL] at this
    simpa [dualWhittaker₂] using this
  have u1 : W + (G - G 1 • W) = W := SphericalLaurentFactors.cs_uniq (cs _ (add_mem hW (sub_mem hG' (𝒰.smul_mem _ hW)))
    ⟨by simp [hs.1], fun k hk => by rw [rightTranslate_add, rightTranslate_sub, rightTranslate_smul, hs.2 k hk, k4 k hk]⟩) (cs W hW hs)
  have u2 : G = G 1 • W := sub_eq_zero.1 (by simpa using u1)
  have u3 : g 1 = G 1 • dualWhittaker₂ W := by rw [← eG]; exact congrArg dualWhittaker₂ u2
  have u4 : g 1 1 = G 1 := by rw [u3]; simp [sd.1]
  refine ((hS hG.1).1 0 (g 1) k3).unique ⟨sec_top hg, rfl, k2⟩ ⟨(sec_top sB).smul _, ?_, fun x k => ?_⟩
  · rw [u4, u3, Pi.smul_apply, b5]
  · simp only [Pi.smul_apply, b3]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F}
theorem norm_residueCard_cpow₄ (s : ℂ) : ‖(qv v : ℂ) ^ s‖ = qv v ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v) s
theorem euler_factor_sub_one_norm_le {t : Fin n → ℂˣ} {y : Fin n → ℂ} (ht : ∀ a, ‖soEig t a‖ ≤ qv v ^ (1 / 2 : ℝ))
    (hy : ∀ i, ‖y i‖ ≤ qv v ^ (1 / 2 : ℝ)) {s : ℂ} (hs : 3 < s.re) :
    (∀ a i, ‖soEig t a * ((qv v : ℂ) ^ (-s) * y i)‖ < qv v ^ (1 / 2 : ℝ)) ∧
    (∀ i, ‖(qv v : ℂ) ^ (-s) * y i‖ ≤ (qv v)⁻¹) ∧
    (∏ a, ∏ i, (1 - soEig t a * ((qv v : ℂ) ^ (-s) * y i) * (qv v : ℂ) ^ (-1 / 2 : ℂ)) ≠ 0) ∧
    ‖∏ a, ∏ i, (1 - soEig t a * ((qv v : ℂ) ^ (-s) * y i) * (qv v : ℂ) ^ (-1 / 2 : ℂ)) - 1‖ ≤
      2 ^ ((2 * n + 1) * n) * qv v ^ (-2 : ℝ) := by
  have q := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  have h1 : ∀ i, ‖(qv v : ℂ) ^ (-s) * y i‖ ≤ qv v ^ (-s.re + 1 / 2) := fun i => by
    rw [norm_mul, norm_residueCard_cpow₄, Real.rpow_add q0]; exact mul_le_mul_of_nonneg_left (hy i) (by positivity)
  have h2 : ∀ a i, ‖soEig t a * ((qv v : ℂ) ^ (-s) * y i)‖ ≤ qv v ^ (1 / 2 + (-s.re + 1 / 2)) := fun a i => by
    rw [norm_mul, Real.rpow_add q0]; exact mul_le_mul (ht a) (h1 i) (norm_nonneg _) (by positivity)
  have h3 : ∀ a i, ‖soEig t a * ((qv v : ℂ) ^ (-s) * y i) * (qv v : ℂ) ^ (-1 / 2 : ℂ)‖ ≤ qv v ^ (-2 : ℝ) :=
    fun a i => by
      rw [norm_mul, norm_residueCard_cpow₄]
      refine (mul_le_mul_of_nonneg_right (h2 a i) (by positivity)).trans ?_
      rw [← Real.rpow_add q0]
      refine Real.rpow_le_rpow_of_exponent_le q.le ?_
      norm_num; linarith
  have h4 : qv v ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg q (by norm_num)
  refine ⟨fun a i => (h2 a i).trans_lt (Real.rpow_lt_rpow_of_exponent_lt q (by linarith)), fun i => ?_,
    Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun i _ =>
      SphericalLaurentFactors.one_sub_ne ((h3 a i).trans_lt h4), ?_⟩
  · rw [← Real.rpow_neg_one]
    exact (h1 i).trans (Real.rpow_le_rpow_of_exponent_le q.le (by linarith))
  · rw [← Fintype.prod_prod_type']
    refine (LF.near_prod _ _ zero_le_one (by positivity) h4.le fun p _ => by simpa using h3 p.1 p.2).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    rw [two_mul, one_add_one_eq_two]; linarith
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

variable (ψ) in
def syA {𝒰 : PMs S0 n} (p : GenericLocalParameters ψ 𝒰) (χ : ∀ v, (p.fam v).Z) (s : ℂ) (v : Pf F S0) : ℂ :=
  iSym (fun i => (qv v.1 : ℂ) ^ (-s) * (p.fam v).y (χ v) (p.z v) i) (qv v.1 : ℂ)⁻¹
variable (ψ) in
def sphericalInverseParameterFactor {𝒰 : PMs S0 n} (p : GenericLocalParameters ψ 𝒰) (χ : ∀ v, (p.fam v).Z) (s : ℂ) (v : Pf F S0) : ℂ :=
  iSym (fun i => (qv v.1 : ℂ) ^ (-s) * ((p.fam v).y (χ v) (p.z v) i)⁻¹) (qv v.1 : ℂ)⁻¹
theorem y_bd {v : Pl F} {𝔣 : Fam n v} {χ z : 𝔣.Z} (h1 : ∀ i, ‖χ i‖ = 1) (hz : ∀ i, |(z i).re| ≤ 1 / 2) (i) :
    ‖𝔣.y χ z i‖ ≤ qv v ^ (1 / 2 : ℝ) ∧ ‖(𝔣.y χ z i)⁻¹‖ ≤ qv v ^ (1 / 2 : ℝ) := by
  have := abs_le.1 (hz (𝔣.β.blk i))
  rw [norm_inv, LF.norm_y h1, ← Real.rpow_neg (residueCard_pos₃ v).le]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith),
    Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith)⟩
theorem y_near {v : Pl F} {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ ≤ qv v ^ (1 / 2 : ℝ)) {s : ℂ} (hs : 3 < s.re) (i) :
    ‖(qv v : ℂ) ^ (-s) * y i‖ ≤ (qv v)⁻¹ :=
  (euler_factor_sub_one_norm_le (t := 1) (fun a => by
    have : ‖soEig (1 : Fin n → ℂˣ) a‖ = 1 := by rcases a with _ | a | a <;> simp [soEig]
    rw [this]; exact Real.one_le_rpow (one_lt_residueCard₇ v).le (by norm_num)) hy hs).2.1 i
theorem zeta_unr (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (L : LocAll ψ M) {σ 𝒲} (h1 : InT ψ m σ0 σ)
    (h2 : IsComp ψ m σ 𝒲) {v} {𝔣 : Fam n v.1} (hG : 𝔣.Good (ψ.loc v)) {z 𝒰 χ fA fB}
    (H : SphericalSectionData (M v) 𝔣 z 𝒰 χ fA fB) (hz : ∀ i, |(z i).re| ≤ 1 / 2) {W} (hW : W ∈ 𝒲 v) (hs : IsNormalizedSphericalSp W)
    {Φ : SchwartzBruhatSpace n v.1} (hΦ : Φ.1 = integralVectorIndicator n v.1) {s : ℂ} (h3 : 3 < s.re) :
    (iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) ≠ 0 ∧
      ‖iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) - 1‖ ≤ 2 ^ ((2 * n + 1) * n) * qv v.1 ^ (-2 : ℝ) ∧
      Zeta (M v) W Φ (localFlatTwist (M v) s fA) = iSym (fun i => (qv v.1 : ℂ) ^ (-s) * 𝔣.y χ z i) (qv v.1 : ℂ)⁻¹ *
        (iL ℒ (𝒲 v) 𝔣 fun i => s + 1 / 2 + z i)⁻¹) ∧
    iLd ℒ (𝒲 v) 𝔣 (fun i => 1 / 2 - -s - z i) ≠ 0 ∧
      ‖iLd ℒ (𝒲 v) 𝔣 (fun i => 1 / 2 - -s - z i) - 1‖ ≤ 2 ^ ((2 * n + 1) * n) * qv v.1 ^ (-2 : ℝ) ∧
      Zeta (M v) W Φ (localFlatTwist (M v) s fB) = iSym (fun i => (qv v.1 : ℂ) ^ (-s) * (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ *
        (iLd ℒ (𝒲 v) 𝔣 fun i => 1 / 2 - -s - z i)⁻¹ := by
  obtain ⟨-, -, I, LB⟩ := P
  obtain ⟨t, ht, hP⟩ := I.2.2.2.2.1 σ 𝒲 h1 h2 v hG.1 W hW hs
  have q := one_lt_residueCard₇ v.1
  have q0 := residueCard_pos₃ v.1
  have qc : (qv v.1 : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have χ0 : ∀ i, χ i ≠ 0 := fun i => norm_pos_iff.1 (by rw [H.nrm]; exact one_pos)
  have bt : ∀ a, ‖soEig t a‖ ≤ qv v.1 ^ (1 / 2 : ℝ) := fun a => by
    obtain ⟨θ, hθ, hb⟩ := LB σ 𝒲 h1 h2 v
    let i := 𝔣.β.blk ⟨0, hn⟩
    have a0 : soEig t a ≠ 0 := by rcases a with _ | a | a <;> simp [soEig]
    have := ((hb 𝔣.β i (𝔣.δ i)).2.1 _ (Or.inl rfl)).2.2 (soEig t a * χ i)⁻¹ (by
      rw [(hP 𝔣 χ hG.2 H.sat i _).1]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [mul_inv_cancel₀ (mul_ne_zero a0 (χ0 i)), sub_self]))
    rw [norm_inv, norm_mul, H.nrm, mul_one, Real.rpow_neg q0.le,
      inv_le_inv₀ (by positivity) (norm_pos_iff.2 a0)] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le q.le hθ.le)
  have e1 : iL ℒ (𝒲 v) 𝔣 (fun i => s + 1 / 2 + z i) = ∏ a, ∏ i, (1 - soEig t a *
      ((qv v.1 : ℂ) ^ (-s) * 𝔣.y χ z i) * (qv v.1 : ℂ) ^ (-1 / 2 : ℂ)) := by
    rw [Finset.prod_comm, iL, ← (Equiv.ofBijective _ ⟨hG.2.1, 𝔣.β.surj⟩).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hP 𝔣 χ hG.2 H.sat _ _).1]
    refine Finset.prod_congr rfl fun a _ => ?_
    show 1 - soEig t a * χ (𝔣.β.blk i) * (qv v.1 : ℂ) ^ (-(s + 1 / 2 + z (𝔣.β.blk i))) = _
    simp only [Fam.y]
    rw [show -(s + 1 / 2 + z (𝔣.β.blk i)) = -s + -z (𝔣.β.blk i) + -1 / 2 by ring, Complex.cpow_add _ _ qc,
      Complex.cpow_add _ _ qc]
    ring
  have e2 : iLd ℒ (𝒲 v) 𝔣 (fun i => 1 / 2 - -s - z i) = ∏ a, ∏ i, (1 - soEig t a *
      ((qv v.1 : ℂ) ^ (-s) * (𝔣.y χ z i)⁻¹) * (qv v.1 : ℂ) ^ (-1 / 2 : ℂ)) := by
    rw [Finset.prod_comm, iLd, ← (Equiv.ofBijective _ ⟨hG.2.1, 𝔣.β.surj⟩).prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hP 𝔣 χ hG.2 H.sat _ _).2]
    refine Finset.prod_congr rfl fun a _ => ?_
    show 1 - soEig t a * (χ (𝔣.β.blk i))⁻¹ * (qv v.1 : ℂ) ^ (-(1 / 2 - -s - z (𝔣.β.blk i))) = _
    simp only [Fam.y]
    rw [show -(1 / 2 - -s - z (𝔣.β.blk i)) = -s + - -z (𝔣.β.blk i) + -1 / 2 by ring, Complex.cpow_add _ _ qc,
      Complex.cpow_add _ _ qc, Complex.cpow_neg _ (-z _), mul_inv]
    ring
  have h23 := (((L v).2.2.1 𝔣).2.2 (𝒲 v)).2.2
  obtain ⟨a1, -, a3, a4⟩ := euler_factor_sub_one_norm_le bt (fun i => (y_bd H.nrm hz i).1) h3
  obtain ⟨b1, -, b3, b4⟩ := euler_factor_sub_one_norm_le bt (fun i => (y_bd H.nrm hz i).2) h3
  rw [e1, e2]
  exact ⟨⟨a3, a4, (eq_mul_inv_iff_mul_eq₀ a3).2 (spherical_zeta_on_line h23 hG.1 I.1 I.2.1 (h2.1 v) hW hs ht H.cA
    (LF.y_ne H.nrm z) H.hA hΦ s a1)⟩, b3, b4, (eq_mul_inv_iff_mul_eq₀ b3).2 (spherical_zeta_on_line h23 hG.1 I.1 I.2.1 (h2.1 v)
    hW hs ht H.cB (fun i => inv_ne_zero (LF.y_ne H.nrm z i)) H.hB hΦ s b1)⟩
theorem eul {T : Finset (Pf F S0)} {a : Pf F S0 → ℂ} {K : ℝ} (h : ∀ v ∉ T, a v ≠ 0 ∧
    ‖a v - 1‖ ≤ K * qv v.1 ^ (-2 : ℝ)) : Multipliable (fun v : {v // v ∉ T} => (a v)⁻¹) ∧
    ∏' v : {v // v ∉ T}, (a v)⁻¹ ≠ 0 := by
  obtain ⟨-, h1, h2⟩ := AbstractUnfolding.hasProd_inv (a := fun v : {v // v ∉ T} => a v)
    (((AbstractUnfolding.summable_residueCard_rpow_neg_two (S0 := S0)).mul_left K).subtype _) (fun v => (h v v.2).2) fun v => (h v v.2).1
  exact ⟨h2.multipliable, h2.tprod_eq ▸ inv_ne_zero h1⟩
theorem eulerProduct_symmetric_ne_zero {T : Finset (Pf F S0)} {y : ∀ v : Pf F S0, Fin n → ℂ}
    (h : ∀ v ∉ T, ∀ i, ‖y v i‖ ≤ qv v.1 ^ (1 / 2 : ℝ)) {s : ℂ} (hs : 3 < s.re) :
    Multipliable (fun v : {v // v ∉ T} => iSym (fun i => (qv v.1.1 : ℂ) ^ (-s) * y v i) (qv v.1.1 : ℂ)⁻¹) ∧
    ∏' v : {v // v ∉ T}, iSym (fun i => (qv v.1.1 : ℂ) ^ (-s) * y v i) (qv v.1.1 : ℂ)⁻¹ ≠ 0 := by
  simpa using eul (T := T) (a := fun v => (iSym (fun i => (qv v.1 : ℂ) ^ (-s) * y v i) (qv v.1 : ℂ)⁻¹)⁻¹)
    fun v hv => LF.iSym_near (y_near (h v hv) hs)
theorem exists_Gh (y : C.G) (x : ∀ v, (M v).G) (h : ∀ᶠ v in cofinite, x v = 1) :
    ∃ g : AdelicMetaplecticGroup C M, g.1 = y ∧ ∀ v, g.2.1.2 v = x v := by
  obtain ⟨g, hg⟩ := exists_finiteAdelicSp_map_eq (fun v => (M v).pr (x v)) (h.mono fun v e => by rw [e, map_one]; exact one_mem _)
  exact ⟨(y, ⟨(g, x), AdelicThetaCover.mem_Ghf.2 ⟨fun v => (hg v).symm, h.mono fun v e => ⟨1, by simp [e]⟩⟩⟩), rfl,
    fun _ => rfl⟩
theorem exists_siegelCosetRepresentatives : ∃ Rp : Set (Sp n F), IsRepsP Rp := by
  let P : Subgroup (Sp n F) :=
    { carrier := {g | ∃ a b, g = mS a * nS b}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨_, LA.P_mul a a' b b'⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨_, LA.P_inv a b⟩ }
  obtain ⟨Rp, h⟩ := exists_reps_left P
  refine ⟨Rp, fun γ => ?_⟩
  convert h γ using 3 with r
  exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨a, b, rfl⟩, e⟩, fun ⟨_, ⟨a, b, rfl⟩, e⟩ => ⟨a, b, e⟩⟩
end SymplecticTransfer.GlobalIntertwining
end
end
