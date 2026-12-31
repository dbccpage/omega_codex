import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}

theorem exists_ne_zero_bounded_pairing {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (A : Adm χ ν P S) {T}
    (t : IsGKModuleMap (MonoidHom.id _) P (MatrixCoefficientModule σ a) T) (t0 : ∃ f ∈ P, T f ≠ 0) :
    ∃ p ∈ P, p ≠ 0 ∧ ∀ f ∈ P, ∃ B : ℝ, ∀ g, ‖Lr.pr p f g‖ ≤ B := by
  obtain ⟨f, hf, f0⟩ := t0
  obtain ⟨u, hu⟩ := (t f hf).1
  have u0 : u.1 ≠ 0 := fun e => f0 (by rw [← hu, show u = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, e⟩ := standardModule_coefficients ext Lr.inv n σ a χ P T ha A.qc A.le A.gk t u
  refine ⟨p, hp, ?_, fun y hy => ?_⟩
  · rintro rfl
    have := e f hf u hu.symm 1
    rw [show σ.ρ 1 u.1 = u.1 from (ur σ).one _] at this
    exact u0 (by simpa [Lr.pr] using this)
  · obtain ⟨w, hw⟩ := (t y hy).1
    refine ⟨‖u.1‖ * ‖w.1‖, fun g => ?_⟩
    rw [← e y hy w hw.symm g]
    refine (norm_inner_le_norm _ _).trans ?_
    simp

theorem part_bd (A : Adm χ ν P S) {p} (hp : p ∈ P) (p0 : p ≠ 0) (bd : ∀ f ∈ P, ∃ B : ℝ, ∀ g, ‖Lr.pr p f g‖ ≤ B)
    (b : Brk ν j) : sj j ν ≤ sj j (fun a : Fin n => (rhoB n a).re) := by
  have hE : Ext 𝕜 := ext
  have hM : Mon 𝕜 := mon
  have hG : GK 𝕜 := gk
  have hP : Psi 𝕜 := psi
  have hI : Lr.Inv 𝕜 := Lr.inv
  have hB : Big 𝕜 := big
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A hp b k hb, z k hk, mul_zero]; rfl
  have tr : ∀ a f : G 𝕜 n → ℂ, Lr.pr (rt k0 a) f = fun g => Lr.pr a f (k0⁻¹ * g) := fun a f => funext fun g => by
    have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
    exact this
  have g0 := (A.gk _ hp).2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨B, hB'⟩ := bd f hf
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  by_contra! lt
  set e := dk 𝕜 * (sj j ν - sj j (fun a : Fin n => (rhoB n a).re))
  have e0 : 0 < e := mul_pos (by exact_mod_cast realDegree_pos₁₁) (by linarith)
  have I0 := norm_pos_iff.2 nz
  have key : ∀ t : ℝ, 0 < t → c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖ ≤ B * t ^ e := fun t ht => by
    have h1 := F t ht 1
    have h2 := hB' ((k0⁻¹ * (at' 𝕜 n j t * 1)⁻¹))
    have h3 := coefficient_inv_eq_integral_compact hI A x hf (at' 𝕜 n j t * 1)
    rw [tr] at h3
    rw [h1] at h3
    simp only at h3
    rw [h3, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le] at h2
    have q : t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) * t ^ e = 1 := by
      rw [← Real.rpow_add ht]; simp [e]; ring_nf; simp
    have p0 := Real.rpow_pos_of_pos ht e
    calc c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖
        = c * t ^ (dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖ * t ^ e := by
          rw [mul_right_comm, mul_assoc c, q, mul_one]
      _ ≤ B * t ^ e := mul_le_mul_of_nonneg_right h2 p0.le
  have t0 : Tendsto (fun t : ℝ => B * t ^ e) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow e0.ne'] using (((Real.continuousAt_rpow_const 0 e (.inr e0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul B)
  refine absurd (le_of_tendsto_of_tendsto ((L 1).2.norm.const_mul c) t0 ?_) (not_le.2 (mul_pos c0 I0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact key t ht

theorem sum_fin (n : ℕ) : ∑ a : Fin n, (a : ℝ) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

theorem partialSum_re_rho_eq_zero (n : ℕ) : sj n (fun a : Fin n => (rhoB n a).re) = 0 := by
  simp only [sj, rhoB]
  rw [Finset.filter_true_of_mem (fun a _ => a.2)]
  have h := sum_fin n
  have : ∀ a : Fin n, (((n : ℂ) - 1) / 2 - (a : ℂ)).re = ((n : ℝ) - 1) / 2 - a := fun a => by simp
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul] at h
  nlinarith

theorem isBreak_top (ν : Fin n → ℝ) : Brk ν n := ⟨le_rfl, fun _ b _ h => absurd b.2 (not_lt.2 h)⟩

theorem exp_zero_of_bdd {x C B : ℝ} (hC : 0 < C) (h : ∀ t : ℝ, 0 < t → C * t ^ x ≤ B) : x = 0 := by
  by_contra hx
  have hB : 0 < |B| + 1 := by positivity
  set y := 2 * (|B| + 1) / C
  have y0 : 0 < y := by positivity
  have := h (y ^ (1 / x)) (Real.rpow_pos_of_pos y0 _)
  rw [← Real.rpow_mul y0.le, one_div_mul_cancel hx, Real.rpow_one] at this
  simp only [y] at this
  rw [mul_div_cancel₀ _ hC.ne'] at this
  linarith [le_abs_self B]

theorem sum_zero (A : Adm χ ν P S) {p} (hp : p ∈ P) (p0 : p ≠ 0) (bd : ∀ f ∈ P, ∃ B : ℝ, ∀ g, ‖Lr.pr p f g‖ ≤ B) :
    sj n ν = 0 := by
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A hp b k hb, z k hk, mul_zero]; rfl
  obtain ⟨B, hB⟩ := bd p hp
  have I : (0 : ℝ) < ∫ k : MaximalCompactGL 𝕜 n, ‖p k‖ ^ 2 ∂hm _ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ⟨k0, hk⟩) (by have := fc A hp; fun_prop)
      (.of_compactSpace _) (fun _ => by positivity) (by simpa using h2)
  have e1 : ∀ t : ℝ, 0 < t → Lr.pr p p (at' 𝕜 n n t) = cB χ (at' 𝕜 n n t) * ((∫ k : MaximalCompactGL 𝕜 n, ‖p k‖ ^ 2 ∂hm _ : ℝ) : ℂ) :=
    fun t ht => by
    rw [Lr.pr, ← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext k
    rw [at_K ht (k := k.1) ⟨k.2, fun a b h1 h2 => absurd a.2 (not_lt.2 h2)⟩, fe A hp _ _ (at_tri ht), ← mul_assoc,
      mul_comm (conj (p k)), mul_assoc, Complex.conj_mul']
    push_cast; ring
  have e2 : ∀ t : ℝ, 0 < t → ‖cB χ (at' 𝕜 n n t)‖ = t ^ (dk 𝕜 * sj n ν) := fun t ht => by
    rw [cB, Finset.prod_mul_distrib, norm_mul]
    have : ∏ a, χ a ((at' 𝕜 n n t).val a a) = ∏ a : Fin n with a.val < n, χ a (t : 𝕜) := by
      rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun a _ => by rw [at_val ht, diagonal_apply_eq]; simp [a.2]
    rw [this, A.cen n (isBreak_top ν) t ht, norm_prod,
      Finset.prod_congr rfl fun a _ => Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (tri_ne (at_tri ht) a)) _, at_pow ht]
    have : sj n (fun a : Fin n => ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a).re) = 0 := by
      have := partialSum_re_rho_eq_zero n
      simp only [sj, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at this ⊢
      rw [← Finset.mul_sum, this, mul_zero]
    rw [this, Real.rpow_zero, mul_one]; rfl
  have key : ∀ t : ℝ, 0 < t → (∫ k : MaximalCompactGL 𝕜 n, ‖p k‖ ^ 2 ∂hm _) * t ^ (dk 𝕜 * sj n ν) ≤ B := fun t ht => by
    have := hB (at' 𝕜 n n t)
    rw [e1 t ht, norm_mul, e2 t ht, Complex.norm_real, Real.norm_of_nonneg I.le, mul_comm] at this
    exact this
  have := exp_zero_of_bdd I key
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast realDegree_pos₁₁.ne')

theorem rho_le (a : Fin n) : (rhoB n a).re ≤ ((n : ℝ) - 1) / 2 := by simp [rhoB]
theorem rho_ge (a : Fin n) : -(((n : ℝ) - 1) / 2) ≤ (rhoB n a).re := by
  have := a.2; simp [rhoB]
  have : (a : ℝ) ≤ n - 1 := by
    have : (a : ℕ) + 1 ≤ n := this
    have : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  linarith

theorem nu_bd (an : Antitone ν) (s0 : sj n ν = 0) (h : ∀ j, Brk ν j → sj j ν ≤ sj j (fun a : Fin n => (rhoB n a).re))
    (i : Fin n) : |ν i| ≤ ((n : ℝ) - 1) / 2 := by
  classical
  have tot : ∀ f : Fin n → ℝ, sj n f = ∑ a, f a := fun f => by
    simp only [sj]; rw [Finset.filter_true_of_mem (fun a _ => a.2)]
  rw [abs_le]; constructor
  · let j := (Finset.univ.filter fun c => ν i < ν c).card
    have hj : ∀ c : Fin n, c.val < j ↔ ν i < ν c := fun c =>
      Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hx.trans_le (an l)
    have b : Brk ν j := ⟨by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _, fun x y h1 h2 =>
      (not_lt.1 (mt (hj y).2 (not_lt.2 h2))).trans_lt ((hj x).1 h1)⟩
    have H := h j b
    have e1 := tot ν; have e2 := tot (fun a : Fin n => (rhoB n a).re)
    rw [s0] at e1; rw [partialSum_re_rho_eq_zero] at e2
    have sp := fun f : Fin n → ℝ => Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => a.val < j) f
    have s1 := sp ν; have s2 := sp (fun a : Fin n => (rhoB n a).re)
    have ne : (Finset.univ.filter fun a : Fin n => ¬ a.val < j).Nonempty := ⟨i, by simp [hj]⟩
    have : ∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ a.val < j), (ν a - (rhoB n a).re) ≤
        ∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ a.val < j), (ν i + ((n : ℝ) - 1) / 2) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have : ν a ≤ ν i := not_lt.1 (mt (hj a).2 (Finset.mem_filter.1 ha).2)
      linarith [rho_ge a]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    simp only [sj] at H
    have c0 : (0 : ℝ) < (Finset.univ.filter fun a : Fin n => ¬ a.val < j).card := by exact_mod_cast ne.card_pos
    nlinarith
  · let j := (Finset.univ.filter fun c => ν i ≤ ν c).card
    have hj : ∀ c : Fin n, c.val < j ↔ ν i ≤ ν c := fun c =>
      Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hx.trans (an l)
    have b : Brk ν j := ⟨by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _, fun x y h1 h2 =>
      (not_le.1 (mt (hj y).2 (not_lt.2 h2))).trans_le ((hj x).1 h1)⟩
    have H := h j b
    simp only [sj] at H
    have ne : (Finset.univ.filter fun a : Fin n => a.val < j).Nonempty := ⟨i, by simp [hj]⟩
    have : ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < j), (ν i - ((n : ℝ) - 1) / 2) ≤
        ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < j), (ν a - (rhoB n a).re) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have : ν i ≤ ν a := (hj a).1 (Finset.mem_filter.1 ha).2
      linarith [rho_le a]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    have c0 : (0 : ℝ) < (Finset.univ.filter fun a : Fin n => a.val < j).card := by exact_mod_cast ne.card_pos
    nlinarith

theorem adm_bd {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (A : Adm χ ν P S) {T}
    (t : IsGKModuleMap (MonoidHom.id _) P (MatrixCoefficientModule σ a) T) (t0 : ∃ f ∈ P, T f ≠ 0) (i : Fin n) :
    |ν i| ≤ ((n : ℝ) - 1) / 2 := by
  obtain ⟨p, hp, p0, bd⟩ := exists_ne_zero_bounded_pairing ha A t t0
  exact nu_bd A.anti (sum_zero A hp p0 bd) (fun j b => part_bd A hp p0 bd b) i
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}

def IdentityDiagonalMatrix (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun _ => 1

def ue (s : ℝ) : 𝕜ˣ := Units.mk0 (Real.exp s : 𝕜) (by simp [Real.exp_ne_zero])

theorem expG_identityDiagonalMatrix (s : ℝ) : matrixExpGL (IdentityDiagonalMatrix 𝕜 n) s = GeneralLinearGroup.scalar (Fin n) (ue s) := Units.ext (by
  rw [expG_val, IdentityDiagonalMatrix, ← diagonal_smul, exp_diagonal]
  ext i k
  simp [ue, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def]
  split_ifs
  · rw [Algebra.smul_def, mul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) (RCLike.continuous_ofReal) s).symm
  · rfl)

theorem sc_tri (z : 𝕜ˣ) : (GeneralLinearGroup.scalar (Fin n) z).val.BlockTriangular id := by
  intro a b h
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, diagonal_apply, this]

theorem sc_comm (z : 𝕜ˣ) (g : G 𝕜 n) : g * GeneralLinearGroup.scalar (Fin n) z = GeneralLinearGroup.scalar (Fin n) z * g :=
  Units.ext (by
    simp only [Units.val_mul, GeneralLinearGroup.scalar, Units.coe_map, MonoidHom.coe_coe]
    exact ((Matrix.scalar_commute (z : 𝕜) (fun r => Commute.all _ r) g.val).eq).symm)

theorem norm_borelCharacter_scalar (A : Adm χ ν P S) (s : ℝ) :
    ‖cB χ (GeneralLinearGroup.scalar (Fin n) (ue (𝕜 := 𝕜) s))‖ = Real.exp (s * (dk 𝕜 * sj n ν)) := by
  have ht := Real.exp_pos s
  have : GeneralLinearGroup.scalar (Fin n) (ue (𝕜 := 𝕜) s) = at' 𝕜 n n (Real.exp s) := Units.ext (by
    rw [at_val ht]; ext a b; simp [ue, GeneralLinearGroup.scalar, diagonal_apply, Matrix.scalar_apply, a.2])
  rw [this, cB, Finset.prod_mul_distrib, norm_mul]
  have e : ∏ a, χ a ((at' 𝕜 n n (Real.exp s)).val a a) = ∏ a : Fin n with a.val < n, χ a (Real.exp s : 𝕜) := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun a _ => by rw [at_val ht, diagonal_apply_eq]; simp [a.2]
  rw [e, A.cen n (isBreak_top ν) _ ht, norm_prod,
    Finset.prod_congr rfl fun a _ => Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (tri_ne (at_tri ht) a)) _, at_pow ht]
  have : sj n (fun a : Fin n => ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a).re) = 0 := by
    have := partialSum_re_rho_eq_zero n
    simp only [sj, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at this ⊢
    rw [← Finset.mul_sum, this, mul_zero]
  rw [this, Real.rpow_zero, mul_one, ← Real.exp_mul]; rfl

theorem cen_sum (A : Adm χ ν P S) {H : Type} [Group H] (j : G 𝕜 n →* H) {V : Submodule ℂ (H → ℂ)} (om : 𝕜ˣ → ℂ)
    (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (GeneralLinearGroup.scalar _ z)) = om z * φ g) (hom : ∀ z, ‖om z‖ = 1)
    (h : Maps j P V) : sj n ν = 0 := by
  obtain ⟨T, t, f, hf, t0⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t0
  have f0 : f ≠ 0 := by rintro rfl; exact t0 (map_zero T)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
  simp only [Pi.zero_apply] at hx hg
  let c : ℝ → ℂ := fun s => cB χ (GeneralLinearGroup.scalar (Fin n) (ue (𝕜 := 𝕜) s))
  have fs : ∀ y s, f (y * matrixExpGL (IdentityDiagonalMatrix 𝕜 n) s) = c s * f y := fun y s => by
    rw [expG_identityDiagonalMatrix, sc_comm]; exact (A.le hf).2.2 _ y (sc_tri _)
  have sm := (A.le hf).1
  have dx := hasDerivAt_lD_of_smoothG sm (IdentityDiagonalMatrix 𝕜 n) x
  simp only [fs] at dx
  set κ := lD (IdentityDiagonalMatrix 𝕜 n) f x / f x
  have dc : HasDerivAt c κ 0 := by
    have := dx.mul_const (f x)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hx, mul_one] at this
    exact this
  have lD_eq' : lD (IdentityDiagonalMatrix 𝕜 n) f = κ • f := funext fun y => by
    have := hasDerivAt_lD_of_smoothG sm (IdentityDiagonalMatrix 𝕜 n) y
    simp only [fs] at this
    exact this.unique (dc.mul_const (f y))
  have d := (t f hf).2.2 (IdentityDiagonalMatrix 𝕜 n) g
  rw [show lieDerivativeAlong (MonoidHom.id _) (IdentityDiagonalMatrix 𝕜 n) f = κ • f from lD_eq', map_smul] at d
  have om1 : om 1 = 1 := by
    have := hV _ (t f hf).1 1 g
    simp only [map_one, mul_one] at this
    exact (mul_eq_right₀ hg).1 this.symm
  simp only [expG_identityDiagonalMatrix, hV _ (t f hf).1] at d
  have d2 : HasDerivAt (fun s => om (ue s)) κ 0 := by
    have := d.mul_const (T f g)⁻¹
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hg, mul_one] at this
    exact this
  have n1 : HasDerivAt (fun s => ‖om (ue (𝕜 := 𝕜) s)‖ ^ 2) (2 * (starRingEnd ℂ (om (ue 0)) * κ).re) 0 := by
    have := d2.norm_sq
    simpa [RCLike.inner_apply, mul_comm] using this
  have n2 : HasDerivAt (fun s => ‖c s‖ ^ 2) (2 * (starRingEnd ℂ (c 0) * κ).re) 0 := by
    have := dc.norm_sq
    simpa [RCLike.inner_apply, mul_comm] using this
  have u0 : ue (𝕜 := 𝕜) 0 = 1 := Units.ext (by simp [ue])
  have c0 : c 0 = 1 := by
    simp only [c, u0, map_one]
    simp [cB, (A.qc _).one]
  rw [u0, om1] at n1
  rw [c0] at n2
  simp only [hom, one_pow] at n1
  have z1 := n1.unique (hasDerivAt_const _ _)
  simp only [map_one, one_mul] at z1 n2
  have n3 : HasDerivAt (fun s => ‖c s‖ ^ 2) (2 * (dk 𝕜 * sj n ν)) 0 := by
    have e : (fun s => ‖c s‖ ^ 2) = fun s => Real.exp (s * (2 * (dk 𝕜 * sj n ν))) := funext fun s => by
      simp only [c]; rw [norm_borelCharacter_scalar A, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (dk 𝕜 * sj n ν))).exp
  have := n2.unique n3
  rw [z1] at this
  have : dk 𝕜 * sj n ν = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast realDegree_pos₁₁.ne')
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem adm_sum {𝕜 : Type} [RCLike 𝕜] {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ} {P : Submodule ℂ (G 𝕜 n → ℂ)}
    {S : Subgroup (G 𝕜 n)} {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (A : Adm χ ν P S) {T}
    (t : IsGKModuleMap (MonoidHom.id _) P (MatrixCoefficientModule σ a) T) (t0 : ∃ f ∈ P, T f ≠ 0) : ∑ i, ν i = 0 := by
  obtain ⟨p, hp, p0, bd⟩ := exists_ne_zero_bounded_pairing ha A t t0
  have := sum_zero A hp p0 bd
  simp only [sj] at this; rwa [Finset.filter_true_of_mem (fun a _ => a.2)] at this

theorem norm_centralCharacter_eq_one_of_unitary {π : Cusp K (Fin n)} (hu : π.Unitary) {ω : Hecke K} (hω : π.IsCC ω) (x) : ‖(ω.χ x : ℂ)‖ = 1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := (heckeAbs K).2 ω
  obtain ⟨s, hs, hc⟩ := hu
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((hω φ p _ g).symm.trans (hc φ p 1 g))
  have r0 : r = 0 := by
    have := hr (aI 1)
    rw [a, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, Complex.norm_exp] at this
    have h1 : Real.exp ((dK K : ℝ) * 1) ^ r = 1 := by rw [← this]; simp [hs]
    rw [← Real.exp_mul, Real.exp_eq_one_iff] at h1
    have : (0 : ℝ) < dK K := by exact_mod_cast dK_pos
    nlinarith
  rw [hr, r0, Real.rpow_zero]

theorem msC {π : Cusp K (Fin n)} (hu : π.Unitary) (w : CP K) {φ} (h : HasComplexParameter (jC w) π.1 φ) :
    ∀ y ∈ φ, |y.2.re| ≤ ((n : ℝ) - 1) / 2 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨a, a1, rfl, m⟩ := h
  rw [span_principalSeriesKFinite] at m
  have A := admissible_principalSeries_complex (fun i => (a i).1) (fun i => (a i).2) a1
  have s0 : ∑ i, (a i).2.re = 0 := by
    have := cen_sum A (jC w) (V := π.1) (fun z => (ω.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
      (fun φ h z g => by rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) m
    simp only [sj] at this; rwa [Finset.filter_true_of_mem (fun a _ => a.2)] at this
  obtain ⟨M, hT, -, k⟩ := coreC π w
  have gk : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  have mM := (k _ gk).1 m
  have pM : HasComplexParameter (MonoidHom.id _) M (Finset.univ.val.map a) := ⟨a, a1, rfl, by rw [span_principalSeriesKFinite]; exact mM⟩
  obtain ⟨σ, a₀, s, ha, rfl⟩ := hT
  have q : ∀ g : G ℂ n, charCompDet (complexCharHom 0 (-s / 2)) g * Complex.exp (s * Real.log ‖g.val.det‖) = (1 : G ℂ n → ℂ) g :=
    fun g => by
    rw [cdet_apply_eq_det]
    refine (congrArg (· * _) (complexChar_eq_zpow_mul_exp _ _ g.det_ne_zero)).trans ?_
    rw [zpow_zero, one_mul, ← Complex.exp_add]
    simp only [Pi.one_apply]
    rw [show (Real.log ‖g.val.det‖ : ℂ) * (2 * (-s / 2)) + s * Real.log ‖g.val.det‖ = 0 by ring, Complex.exp_zero]
  have p' := complexParameter_twist₂ (n := n) (j := MonoidHom.id _) 0 (-s / 2) (charCompDet (complexCharHom 0 (-s / 2))) (fun g => rfl) (tw_mem q) pM
  obtain ⟨a', a1', e', T, t, f, hf, t0⟩ := p'
  rw [span_principalSeriesKFinite] at hf
  have A' := admissible_principalSeries_complex (fun i => (a' i).1) (fun i => (a' i).2) a1'
  have b := fun i => adm_bd ha A' (P := PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2) (by rw [← span_principalSeriesKFinite]; exact t) ⟨f, hf, t0⟩ i
  have s1 := adm_sum ha A' (P := PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2) (by rw [← span_principalSeriesKFinite]; exact t) ⟨f, hf, t0⟩
  rw [Multiset.map_map] at e'
  have e2 := congrArg (fun m : Multiset (ℤ × ℂ) => (m.map fun y => y.2.re).sum) e'
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val] at e2
  simp only [Complex.add_re, Finset.sum_add_distrib, s0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, zero_add] at e2
  have s2 : (n : ℝ) * s.re = 0 := by
    simp only [s1, Complex.div_ofNat_re, Complex.neg_re] at e2; linarith
  intro y hy
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp at hy
  have sr : s.re = 0 := by
    rcases mul_eq_zero.1 s2 with h | h
    · exact absurd h (by positivity)
    · exact h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
  have := congrArg (fun m => ((a i).1 + 0, (a i).2 + -s / 2) ∈ m) e'
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, eq_iff_iff] at this
  obtain ⟨i', hi'⟩ := this.1 ⟨i, rfl⟩
  have := b i'
  rw [hi'] at this
  simpa [sr] using this

theorem blk_sum (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
    (F : SymmetricPowerDeduction.RI × ℝ → ℝ) : ∑ i, F (a (β.blk i)) = ((Finset.univ.val.map a).map fun y => (y.1.dim : ℝ) * F y).sum := by
  rw [Multiset.map_map, Finset.sum_map_val, ← Fintype.sum_fiberwise β.blk]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (g := fun _ => F (a b)) fun x _ => by rw [x.2], Finset.sum_const, Finset.card_univ, a0 b,
    nsmul_eq_mul]

theorem msR {π : Cusp K (Fin n)} (hu : π.Unitary) (w : RP K) {φ} (h : HasRealParameter (jR w) π.1 φ) :
    ∀ y ∈ φ, |y.2| ≤ ((n : ℝ) - 1) / 2 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨β, a, ε, a0, a1, rfl, m⟩ := h
  obtain ⟨S, A⟩ := admissible_real ext Lr.inv n β a ε a0 a1
  have s0 : ∑ i, (a (β.blk i)).2 = 0 := by
    have := cen_sum A (jR w) (V := π.1) (fun z => (ω.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
      (fun φ h z g => by rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) m
    simp only [sj] at this; rwa [Finset.filter_true_of_mem (fun a _ => a.2)] at this
  obtain ⟨M, hT, -, k⟩ := exists_irrGK_maps_iff_real_place π w
  have gk : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  have mM := (k _ gk).1 m
  have pM : HasRealParameter (MonoidHom.id _) M (Finset.univ.val.map a) := ⟨β, a, ε, a0, a1, rfl, mM⟩
  obtain ⟨σ, a₀, s, ha, rfl⟩ := hT
  have e : ∀ (s : ℂ) (g : G ℝ n), charCompDet (realCharHom 0 s) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun s g => by
    rw [cdet_apply_eq_det, realCharHom_apply, chR, ofReal_cpow_eq_exp_log (abs_pos.2 g.det_ne_zero)]; simp [mul_comm]
  have q : ∀ g : G ℝ n, charCompDet (realCharHom 0 (-s)) g * Complex.exp (s * Real.log ‖g.val.det‖) = (1 : G ℝ n → ℂ) g := fun g => by
    rw [e, ← Complex.exp_add]; simp
  have p' := parR_mul (n := n) (j := MonoidHom.id _) false (-s).im (-s).re (charCompDet (realCharHom 0 (-s))) (fun g => by
    rw [Complex.re_add_im]; exact realCharHom_apply _ _ _) (tw_mem q) pM
  rw [tensorParameter_eq] at p'
  obtain ⟨β', a', ε', a0', a1', e', T, t, f, hf, t0⟩ := p'
  obtain ⟨S', A'⟩ := admissible_real ext Lr.inv n β' a' ε' a0' a1'
  have b := fun i => adm_bd ha A' t ⟨f, hf, t0⟩ i
  have s1 := adm_sum ha A' t ⟨f, hf, t0⟩
  have d0 := blk_sum β a a0 (fun _ => 1)
  have d1 := blk_sum β a a0 Prod.snd
  have d2 := blk_sum β' a' a0' Prod.snd
  rw [← e', Multiset.map_map] at d2
  rw [s0] at d1
  rw [s1] at d2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at d0
  have dt : ∀ y : SymmetricPowerDeduction.RI × ℝ, (tw (-s).im (-s).re y).1.dim = y.1.dim ∧ (tw (-s).im (-s).re y).2 = y.2 + (-s).re := by
    rintro ⟨c | c, x⟩ <;> exact ⟨rfl, rfl⟩
  simp only [Function.comp_def, dt, mul_add, Multiset.sum_map_add] at d2
  rw [← d1, zero_add] at d2
  have : (((Finset.univ.val.map a).map fun y => (y.1.dim : ℝ) * (-s).re)).sum = n * (-s).re := by
    rw [Multiset.sum_map_mul_right, ← d0]
  rw [this] at d2
  intro y hy
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨x, -⟩ := β.surj i
    exact x.elim0
  have sr : (-s).re = 0 := by
    rcases mul_eq_zero.1 d2.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
  have : tw (-s).im (-s).re (a i) ∈ Finset.univ.val.map a' := by
    rw [← e']; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (by simp))
  obtain ⟨i', -, hi'⟩ := Multiset.mem_map.1 this
  obtain ⟨c, rfl⟩ := β'.surj i'
  have := b c
  rw [hi', (dt _).2, sr, add_zero] at this
  exact this

theorem ms0 : CrudeArchimedeanBound := fun K _ _ n π hu =>
  ⟨fun w φ h y hy => (msR hu w h y hy).trans (by linarith), fun w φ h y hy => (msC hu w h y hy).trans (by linarith)⟩
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors ShintaniLocalBaseChange
variable {n : ℕ}

theorem maps_refl {𝕜 : Type} [RCLike 𝕜] {M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) :
    Maps (MonoidHom.id _) M M := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 hM.2.1
  exact ⟨LinearMap.id, fun g hg => ⟨hg, fun k _ => rfl, fun X x => hasDerivAt_lD_of_smoothG (hM.1 g hg).1 X x⟩, f, hf, f0⟩

abbrev ComplexPrincipalSeries (a : Fin n → ℤ × ℂ) : Submodule ℂ (GL (Fin n) ℂ → ℂ) := PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2

theorem maps_complexPrincipalSeries_swap {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (a : Fin n → ℤ × ℂ) (i j : Fin n) (ij : i.val + 1 = j.val)
    (e : (a i).2.re = (a j).2.re) (h : Maps (MonoidHom.id _) (ComplexPrincipalSeries a) M) :
    Maps (MonoidHom.id _) (ComplexPrincipalSeries (a ∘ Equiv.swap i j)) M :=
  swap_complex_of_ext ext n M (fun a' => (a a').1) (fun a' => (a a').2) i j ij e h

theorem move (a : Fin n → ℤ × ℂ) (i : ℕ) : ∀ (d : ℕ) (c : Fin n → ℤ × ℂ) (hd : i + d < n), Antitone (fun l => (c l).2.re) →
    (∀ l : Fin n, i ≤ l.val → l.val ≤ i + d → (c l).2.re = (c ⟨i + d, hd⟩).2.re) →
    ∃ c' : Fin n → ℤ × ℂ, Antitone (fun l => (c' l).2.re) ∧ univ.val.map c' = univ.val.map c ∧
      (∀ l : Fin n, l.val < i → c' l = c l) ∧ c' ⟨i, by omega⟩ = c ⟨i + d, hd⟩ ∧
      ∀ M : Submodule ℂ (GL (Fin n) ℂ → ℂ), Maps (MonoidHom.id _) (ComplexPrincipalSeries c) M → Maps (MonoidHom.id _) (ComplexPrincipalSeries c') M
  | 0, c, hd, an, _ => ⟨c, an, rfl, fun _ _ => rfl, rfl, fun _ h => h⟩
  | d + 1, c, hd, an, eq => by
    let p : Fin n := ⟨i + d, by omega⟩
    let q : Fin n := ⟨i + d + 1, hd⟩
    let c1 := c ∘ Equiv.swap p q
    have epq : (c p).2.re = (c q).2.re := eq p (by simp [p]) (by simp [p])
    have c1p : c1 p = c q := by simp [c1]
    have c1q : c1 q = c p := by simp [c1]
    have c1o : ∀ l, l ≠ p → l ≠ q → c1 l = c l := fun l h1 h2 => by simp [c1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have an1 : Antitone fun l => (c1 l).2.re := by
      intro x y hxy
      have re1 : ∀ l, (c1 l).2.re = (c l).2.re := fun l => by
        by_cases h1 : l = p
        · subst h1; rw [c1p, epq]
        by_cases h2 : l = q
        · subst h2; rw [c1q, epq]
        rw [c1o l h1 h2]
      simp only [re1]; exact an hxy
    have eq1 : ∀ l : Fin n, i ≤ l.val → l.val ≤ i + d → (c1 l).2.re = (c1 p).2.re := fun l h1 h2 => by
      rw [c1p]
      have re1 : (c1 l).2.re = (c l).2.re := by
        by_cases h1 : l = p
        · subst h1; rw [c1p, epq]
        rw [c1o l h1 (by intro e; subst e; simp [q] at h2)]
      rw [re1]; exact eq l h1 (by omega)
    obtain ⟨c', a1, a2, a3, a4, a5⟩ := move a i d c1 (by omega) an1 eq1
    refine ⟨c', a1, ?_, fun l hl => ?_, ?_, fun M h => a5 M (maps_complexPrincipalSeries_swap c p q rfl epq h)⟩
    · rw [a2]
      show Multiset.map (c ∘ ⇑(Equiv.swap p q)) univ.val = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    · rw [a3 l hl]; exact c1o l (by intro e; subst e; simp [p] at hl) (by intro e; subst e; simp [q] at hl; omega)
    · rw [a4]; exact c1p

theorem reorder (a b : Fin n → ℤ × ℂ) (ha : Antitone fun l => (a l).2.re) (hb : Antitone fun l => (b l).2.re)
    (e : univ.val.map a = univ.val.map b) {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    (h : Maps (MonoidHom.id _) (ComplexPrincipalSeries b) M) : Maps (MonoidHom.id _) (ComplexPrincipalSeries a) M := by
  classical
  have key : ∀ k ≤ n, ∃ c : Fin n → ℤ × ℂ, Antitone (fun l => (c l).2.re) ∧ univ.val.map c = univ.val.map a ∧
      (∀ l : Fin n, l.val < k → c l = a l) ∧ Maps (MonoidHom.id _) (ComplexPrincipalSeries c) M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨b, hb, e.symm, fun _ h => absurd h (Nat.not_lt_zero _), h⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, an, ec, pc, mc⟩ := ih (by omega)
      let p : Fin n → Prop := fun l => l.val < k
      have split : ∀ f : Fin n → ℤ × ℂ, univ.val.map f = (univ.val.filter p).map f + (univ.val.filter fun l => ¬ p l).map f :=
        fun f => by rw [← Multiset.map_add, Multiset.filter_add_not]
      have pre : (univ.val.filter p).map c = (univ.val.filter p).map a :=
        Multiset.map_congr rfl fun l hl => pc l (Multiset.mem_filter.1 hl).2
      have suf : (univ.val.filter fun l => ¬ p l).map c = (univ.val.filter fun l => ¬ p l).map a := by
        have := ec
        rw [split c, split a, pre] at this
        exact add_left_cancel this
      let kk : Fin n := ⟨k, by omega⟩
      have mem : a kk ∈ (univ.val.filter fun l => ¬ p l).map c := by
        rw [suf]; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨by simp, by simp [p, kk]⟩)
      obtain ⟨m, hm, cm⟩ := Multiset.mem_map.1 mem
      have km : k ≤ m.val := by simpa [p] using (Multiset.mem_filter.1 hm).2
      have memk : c kk ∈ (univ.val.filter fun l => ¬ p l).map a := by
        rw [← suf]; exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨by simp, by simp [p, kk]⟩)
      obtain ⟨j, hj, cj⟩ := Multiset.mem_map.1 memk
      have kj : k ≤ j.val := by simpa [p] using (Multiset.mem_filter.1 hj).2
      have r1 : (c kk).2.re ≤ (c m).2.re := by
        rw [← cj, cm]; exact ha (Fin.le_def.2 kj)
      have hd : k + (m.val - k) < n := by omega
      have mm : (⟨k + (m.val - k), hd⟩ : Fin n) = m := Fin.ext (by simp; omega)
      obtain ⟨c', a1, a2, a3, a4, a5⟩ := move a k (m.val - k) c hd an (fun l h1 h2 => by
        rw [mm]
        have h2' : l.val ≤ m.val := by omega
        exact le_antisymm ((an (show kk ≤ l from Fin.le_def.2 h1)).trans r1) (an (Fin.le_def.2 h2')))
      refine ⟨c', a1, a2.trans ec, fun l hl => ?_, a5 M mc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [a3 l h, pc l h]
      · have : l = ⟨k, by omega⟩ := Fin.ext h
        rw [this, a4, mm, cm]
  obtain ⟨c, -, -, pc, mc⟩ := key n le_rfl
  rwa [show c = a from funext fun l => pc l l.2] at mc
end RankinSelbergTheory.UnitaryExponents
end
end
