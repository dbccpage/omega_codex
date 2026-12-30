import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.ContractingOperator
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
theorem cs {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (h : ∀ a b, B a b = conj (B b a))
    (p : ∀ a, a ≠ 0 → 0 < (B a a).re) (x z : V) : ‖B x z‖ ^ 2 ≤ ‖B x x‖ * ‖B z z‖ := by
  let c : PreInnerProductSpace.Core ℂ V :=
    { inner := fun a b => B b a
      conj_inner_symm := fun a b => (h b a).symm
      re_inner_nonneg := fun a => by
        by_cases e : a = 0
        · simp [e]
        · exact (p a e).le
      add_left := fun a b d => by simp
      smul_left := fun a b r => by simp }
  have := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ V _ _ _ c x z
  change ‖B z x‖ * ‖B x z‖ ≤ (B x x).re * (B z z).re at this
  rw [h z x, Complex.norm_conj, ← sq] at this
  refine this.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_re_le_norm _) (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {m : ℕ}
theorem mu_anti (c : ℤ) (a : Fin (n - 1) → ℕ) : Antitone (mu c a) := fun x y e => by
  have : x.val ≤ y.val := e
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> omega
theorem mu_add (c d : ℤ) (a b : Fin (n - 1) → ℕ) : mu (c + d) (a + b) = mu c a + mu d b := funext fun x => by
  simp only [mu, Pi.add_apply, add_add_add_comm c _ d, ← Finset.sum_add_distrib]
  congr 2; ext i; split_ifs <;> simp
theorem mu_zero (c : ℤ) : mu c (0 : Fin (n - 1) → ℕ) = fun _ => c := funext fun x => by simp [mu]
theorem mu_single (i : Fin (n - 1)) : mu 0 (Pi.single i 1 : Fin (n - 1) → ℕ) = TemperedCasselmanBound₂.mu n (i + 1) 1 := funext fun x => by
  simp only [mu, TemperedCasselmanBound₂.mu, zero_add]
  rw [Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]; simp
theorem uOperator_add_of_antitone (hs : SymplecticTransfer.Smooth ρ.π) (hm : 0 < m) {μ ν : Fin n → ℤ} (h : Antitone μ) (h' : Antitone ν) :
    (glD v (Fin n)).Uop hs m (μ + ν) = (glD v _).Uop hs m μ * (glD v _).Uop hs m ν :=
  (glD v _).Uop_add hs hm trivial trivial (κ := fun a => -(a.val : ℤ)) trivial
    (fun p hp a b e => hp a b (by
      have : a < b ∨ b ≤ a := lt_or_ge _ _
      have e : ν b < ν a := by simpa using e
      have : a < b := this.resolve_right fun x => (h' x).not_gt e
      simpa using this))
    fun p hp a b e => ((glD v _).U_le _ hp) a b (by
      have : b < a := lt_of_not_ge fun x => (h x).not_gt e
      simpa using this)
theorem eig (hs : SymplecticTransfer.Smooth ρ.π) (hm : 0 < m) (jb : CasselmanExponentBound₂ ρ) {i : ℕ} (i0 : 0 < i) (hi : i < n) {c : ℂ}
    (h : ((glD v (Fin n)).Uop hs m (TemperedCasselmanBound₂.mu n i 1)).HasEigenvalue c) : ‖c‖ * √(q v) ^ (i * (n - i)) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  set D := glD v (Fin n)
  set μ := TemperedCasselmanBound₂.mu n i 1
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have et : D.t μ = blockScalarDiagonal i (SymplecticTransfer.unif v) := (D.φ_t trivial).trans (Units.ext (by
    simp only [blockScalarDiagonal, uniformizerTorus_val]; congr; ext a; simp only [μ, TemperedCasselmanBound₂.mu]; split_ifs <;> simp))
  refine jb i i0 hi _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif x.1 c (fun hv => ?_) ?_
  · rw [TemperedCasselmanBound₂.jacquetModuleKernel_eq_coinvariantKernel Nat.one_pos] at hv
    obtain ⟨J, a, b, d⟩ := (D.exh (μ := μ) trivial).cv hv
    obtain ⟨k, hk⟩ := D.shrink b a hm
    have e := ej_eq_zero_of_mem_cv hs (D.J_cpt m) (action_mem_coinvariantsKer_of_conj (hk _ trivial (D.gap_nsmul μ k)) d)
    rw [← D.Uop_val, D.Uop_pow hs hm trivial, hx.pow_apply] at e
    exact hx.2 ((smul_eq_zero.1 (Subtype.ext e)).resolve_left (pow_ne_zero _ c0))
  · rw [TemperedCasselmanBound₂.jacquetModuleKernel_eq_coinvariantKernel Nat.one_pos, ← et]
    have := cv_mono inf_le_left (D.Uop_sub hs hm (ν := μ) (μ := μ) trivial trivial le_rfl x)
    rw [hx.apply_eq_smul] at this
    show _ ∈ cv ρ.π (D.U μ)
    simpa using neg_mem this
theorem dec (sp : Spec) : Dec := fun K _ _ n v ρ B ad jb inv he pos y y' r hr => by
  have hs := ad.1
  set D := glD v (Fin n)
  obtain ⟨m1, h1, hy⟩ := D.exists_mem_fixedVectors_congruence hs y
  obtain ⟨m2, -, hy'⟩ := D.exists_mem_fixedVectors_congruence hs y'
  replace hy := D.fixedVectors_congruence_mono (Nat.le_add_right m1 m2) hy
  replace hy' := D.fixedVectors_congruence_mono (Nat.le_add_left m2 m1) hy'
  have hm : 0 < m1 + m2 := by omega
  generalize m1 + m2 = m at *
  have := (D.adm_iff.1 ad).2 m hm
  have q0 := Real.sqrt_nonneg (q v)
  have r0 : 0 < r := by by_contra h; nlinarith
  have S := sp _ _ (fun a => D.Uop hs m (mu 0 a)) (fun i => r ^ ((i.val + 1) * (n - (i.val + 1))))
    (by rw [mu_zero]; exact D.Uop_zero hs)
    (fun a b => by rw [← uOperator_add_of_antitone hs hm (mu_anti _ _) (mu_anti _ _), ← mu_add, add_zero]) (fun i => by positivity)
    (fun i c h => by
      rw [mu_single] at h
      have i1 := i.2
      have e := eig hs hm jb i.val.succ_pos (by omega) h
      have e' := one_lt_pow₀ hr (n := (i.val + 1) * (n - (i.val + 1))) (mul_ne_zero (by omega) (by omega))
      rw [mul_pow] at e'
      exact lt_of_mul_lt_mul_right (e.trans_lt e') (by positivity))
    ((B.domRestrict _).compl₂ (fx ρ.π (D.J m)).subtype)
  choose C hC using S
  let C' : ρ.Y → ℝ := fun x => if h : x ∈ fx ρ.π (D.J m) then C ⟨x, h⟩ else 0
  obtain ⟨C0, h0⟩ := ((orb_fin hs D.K_cpt y).image C').bddAbove
  refine ⟨√(C0 * ‖B y' y'‖), ?_⟩
  rintro a _ ⟨c, k, hk, k', hk', rfl⟩
  have hx := D.compact_apply_mem_fixed hk' hy
  have e0 : C ⟨_, hx⟩ ≤ C0 := by simpa [C', hx] using h0 ⟨_, ⟨k', hk', rfl⟩, rfl⟩
  have e1 := hC ⟨_, hx⟩ a
  have cen := D.t_cen (μ := mu c 0) trivial (fun _ _ _ => by rw [mu_zero])
  set z := ρ.π (k * D.t (mu c 0))⁻¹ y'
  have hz : z ∈ fx ρ.π (D.J m) := fun j hj => by
    have := D.compact_apply_mem_fixed (inv_mem hk) hy' j hj
    simp only [z, _root_.mul_inv_rev, pi_mul]
    rw [← pi_mul j, ← (Commute.inv_left (cen j)).eq, pi_mul, this]
  have e2 : B (ρ.π (k * D.t (mu c a) * k') y) y' = B (D.Uop hs m (mu 0 a) ⟨_, hx⟩).1 z := by
    have : mu c a = mu c 0 + mu 0 a := by rw [← mu_add]; simp
    rw [this, D.t_add trivial trivial, ← inv (k * D.t (mu c 0))⁻¹, ← pi_mul, D.Uop_val, eq_comm, ← sub_eq_zero,
      show (k * D.t (mu c 0))⁻¹ * (k * (D.t (mu c 0) * D.t (mu 0 a)) * k') = D.t (mu 0 a) * k' by group, pi_mul,
      ← LinearMap.sub_apply, ← map_sub]
    refine coinvariantsKer_le₂ (S := LinearMap.ker (B.flip z)) (fun j hj ξ => ?_) (ej_sub_mem_cv hs _ _)
    have := inv j ξ z
    rw [hz j hj] at this
    simpa [sub_eq_zero] using this
  have e3 := cs B he pos (D.Uop hs m (mu 0 a) ⟨_, hx⟩).1 z
  rw [inv] at e3
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at e1
  rw [e2, ← Real.sqrt_sq (pow_pos r0 (wt a)).le, ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le (e3.trans ?_)
  rw [mul_right_comm, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_trans e1 (mul_le_mul_of_nonneg_right e0 (by positivity))) (norm_nonneg _)
end RamanujanSelberg.CoefficientDecayFromExponents
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents.MatrixCoefficientDecay
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
abbrev PrincipalCongruenceSubgroupOne (v : Pl K) (n : ℕ) : Subgroup (GLv (Fin n) v) := (glD v (Fin n)).J 1
def Small (N : ℕ) (t : GLv (Fin n) v) : Prop :=
  ∃ T : Finset (GLv (Fin n) v), T.card ≤ N ∧ ∀ j ∈ PrincipalCongruenceSubgroupOne v n, ∃ g ∈ T, ∃ j' ∈ PrincipalCongruenceSubgroupOne v n, j * t = g * j'
theorem Small.mul {N M : ℕ} {s t : GLv (Fin n) v} (hs : Small N s) (ht : Small M t) : Small (N * M) (s * t) := by
  obtain ⟨S, hS, h⟩ := hs
  obtain ⟨T, hT, h'⟩ := ht
  refine ⟨Finset.image₂ (· * ·) S T, (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul hS hT), fun j hj => ?_⟩
  obtain ⟨g, hg, j1, h1, e1⟩ := h j hj
  obtain ⟨g', hg', j2, h2, e2⟩ := h' j1 h1
  exact ⟨g * g', Finset.mem_image₂_of_mem hg hg', j2, h2, by rw [← mul_assoc, e1, mul_assoc, e2]; group⟩
theorem small_cen {t : GLv (Fin n) v} (h : ∀ g, t * g = g * t) : Small 1 t :=
  ⟨{t}, by simp, fun j hj => ⟨t, by simp, j, hj, (h j).symm⟩⟩
theorem small_one : Small 1 (1 : GLv (Fin n) v) := small_cen (by simp)
theorem Small.pow {N : ℕ} {t : GLv (Fin n) v} (h : Small N t) (k : ℕ) : Small (N ^ k) (t ^ k) := by
  induction k with
  | zero => simpa using small_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem small_e {i : ℕ} (hi : i ≤ n) :
    Small (Ideal.absNorm v.asIdeal ^ (i * (n - i))) ((glD v (Fin n)).t (TemperedCasselmanBound₂.mu n i 1)) := by
  obtain ⟨hcard, hun, hO, ⟨hfin, hrep⟩, -⟩ := GT.locF K v
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hb₀ : GT.Reps fun b : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (Fv K v) b.out := hrep
  have hb := UnipotentHeckeOperator.reps_pi (P := Blk n i) hb₀
  have hdisc : ∀ x : Fv K v, ‖x‖ < 1 → ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ := fun x hx => by
    have := ((hun (SymplecticTransfer.unif v)).1.2 (SymplecticTransfer.norm_unif v)).2 x hx
    rwa [SymplecticTransfer.norm_unif v] at this
  set D := glD v (Fin n) with hD
  set μ := TemperedCasselmanBound₂.mu n i 1 with hμd
  have hμ : μ ∈ D.Λ := trivial
  set tt := D.t μ with htt
  refine ⟨Finset.univ.image fun f : Blk n i → 𝓞 K ⧸ v.asIdeal =>
    tt * (uni fun p => algebraMap (𝓞 K) (Fv K v) (f p).out : GLv (Fin n) v), Finset.card_image_le.trans ?_, fun j hj => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, hcard _ _ hb₀, UnipotentHeckeOperator.card_blk hi]
  obtain ⟨u, ⟨hu, huJ⟩, p, ⟨hp, hpJ⟩, rfl⟩ := D.iwahori one_pos hμ hj
  have hp' : tt⁻¹ * p * tt ∈ D.J 1 := by
    have := D.conj_P one_pos (neg_mem hμ) hp hpJ
    rwa [D.t_neg hμ, inv_inv] at this
  have hw : (tt⁻¹ * u * tt).val = SymplecticTransfer.LB.Cj (-μ) u.val := by
    have := D.t_conj (neg_mem hμ) u
    rwa [D.t_neg hμ, inv_inv] at this
  set w := tt⁻¹ * u * tt with hwd
  have hcong : SymplecticTransfer.Cong v 1 u.val := (D.mem_J one_pos).1 huJ
  have hrad : ∀ a b : Fin n, ¬ (a.val < i ∧ i ≤ b.val) → u.val a b = (1 : Matrix _ _ _) a b := fun a b h =>
    SymplecticTransfer.mem_unipotentRadicalGL.1 hu a b (by simp only [hμd, TemperedCasselmanBound₂.mu]; split_ifs <;> first | omega | simp)
  let y : Blk n i → Fv K v := fun p => w.val p.1.1 p.1.2
  have hy : ∀ p, ‖y p‖ ≤ 1 := fun p => by
    have h := SymplecticTransfer.LB.norm_torusConj_sub_one (v := v) (-μ) u.val p.1.1 p.1.2
    have hne : p.1.1 ≠ p.1.2 := fun e => by have := p.2; rw [e] at this; omega
    have m1 : μ p.1.1 = 1 := if_pos p.2.1
    have m2 : μ p.1.2 = 0 := if_neg (by have := p.2; omega)
    have e1 : y p = (SymplecticTransfer.LB.Cj (-μ) u.val - 1) p.1.1 p.1.2 := by
      show w.val _ _ = _
      rw [hw, Matrix.sub_apply, one_apply_ne hne, sub_zero]
    have e2 : ((-μ) p.1.2 - (-μ) p.1.1 : ℤ) = 1 := by simp [m1, m2]
    rw [e1, h, e2, zpow_one]
    have h3 := hcong p.1.1 p.1.2
    rw [pow_one] at h3
    calc _ ≤ SymplecticTransfer.qv v * (SymplecticTransfer.qv v)⁻¹ := mul_le_mul_of_nonneg_left h3 (SymplecticTransfer.residueCard_pos₃ v).le
      _ = 1 := mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ v)
  have hwu : w = uni y := Units.ext (Matrix.ext fun a b => by
    by_cases h : a.val < i ∧ i ≤ b.val
    · have hne : a ≠ b := by rintro rfl; omega
      show w.val a b = (1 + blk y : Matrix _ _ _) a b
      rw [Matrix.add_apply, one_apply_ne hne, zero_add]
      simp only [blk, of_apply, dif_pos h]; rfl
    · show w.val a b = (1 + blk y : Matrix _ _ _) a b
      rw [hw, Matrix.add_apply]
      simp only [SymplecticTransfer.LB.Cj, of_apply, blk, dif_neg h, add_zero]
      rw [hrad a b h]
      by_cases e : a = b
      · subst e; simp
      · simp [e])
  obtain ⟨f, hf, -⟩ := hb.2 y hy
  set bf : Blk n i → Fv K v := fun p => algebraMap (𝓞 K) (Fv K v) (f p).out with hbf
  have hc : (uni (y - bf) : GLv (Fin n) v) ∈ D.J 1 := (D.mem_J one_pos).2 fun a b => by
    have q0 : (0 : ℝ) ≤ (SymplecticTransfer.qv v)⁻¹ := (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)).le
    show ‖(1 + blk (y - bf) - 1 : Matrix _ _ _) a b‖ ≤ _
    rw [add_sub_cancel_left, pow_one]
    by_cases h : a.val < i ∧ i ≤ b.val
    · simp only [blk, of_apply, dif_pos h]
      exact hdisc _ (hf _)
    · simpa [blk, dif_neg h] using q0
  have hsp : (uni y : GLv (Fin n) v) = uni bf * uni (y - bf) := by
    rw [UnipotentHeckeOperator.uni_add]; congr 1; abel
  refine ⟨tt * uni bf, Finset.mem_image.2 ⟨f, Finset.mem_univ _, rfl⟩, uni (y - bf) * (tt⁻¹ * p * tt),
    mul_mem hc hp', ?_⟩
  calc u * p * tt = tt * w * (tt⁻¹ * p * tt) := by rw [hwd]; group
    _ = _ := by rw [hwu, hsp]; simp only [mul_assoc]
end RamanujanSelberg.CoefficientDecayFromExponents.MatrixCoefficientDecay
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents.MatrixCoefficientDecay
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem mu_eq (c : ℤ) (a : Fin (n - 1) → ℕ) :
    mu c a = (fun _ => c) + ∑ i, a i • TemperedCasselmanBound₂.mu n (i.val + 1) 1 := funext fun x => by
  simp only [mu, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, TemperedCasselmanBound₂.mu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp
theorem small_sum (a : Fin (n - 1) → ℕ) (s : Finset (Fin (n - 1))) :
    Small (∏ i ∈ s, (Ideal.absNorm v.asIdeal ^ ((i.val + 1) * (n - (i.val + 1)))) ^ a i)
      ((glD v (Fin n)).t (∑ i ∈ s, a i • TemperedCasselmanBound₂.mu n (i.val + 1) 1)) := by
  induction s using Finset.induction_on with
  | empty => simpa [(glD v (Fin n)).t_zero] using small_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, (glD v (Fin n)).t_add trivial trivial, (glD v (Fin n)).t_nsmul trivial]
    exact ((small_e (by omega)).pow _).mul ih
theorem small_mu (a : Fin (n - 1) → ℕ) :
    Small (Ideal.absNorm v.asIdeal ^ wt a) ((glD v (Fin n)).t (∑ i, a i • TemperedCasselmanBound₂.mu n (i.val + 1) 1)) := by
  have := small_sum (v := v) a Finset.univ
  rwa [show ∏ i, (Ideal.absNorm v.asIdeal ^ ((i.val + 1) * (n - (i.val + 1)))) ^ a i = Ideal.absNorm v.asIdeal ^ wt a by
    simp only [wt, ← pow_mul, Finset.prod_pow_eq_pow_sum]] at this
def Zs (v : Pl K) (n : ℕ) : Set (GLv (Fin n) v) :=
  {x | ∃ c : ℤ, ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), x = (glD v (Fin n)).t (fun _ => c) * k}
theorem t_cen (c : ℤ) (g : GLv (Fin n) v) : (glD v (Fin n)).t (fun _ => c) * g = g * (glD v (Fin n)).t (fun _ => c) :=
  (glD v (Fin n)).t_cen trivial (fun _ _ _ => rfl) g
theorem exists_reps : ∃ R : Finset (GLv (Fin n) v), ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∃ r ∈ R, ∃ j ∈ PrincipalCongruenceSubgroupOne v n, k = r * j := by
  have := (glD v (Fin n)).tg
  obtain ⟨R, -, h⟩ := (glD v (Fin n)).K_cpt.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ PrincipalCongruenceSubgroupOne v n}) fun x _ =>
    (((glD v (Fin n)).J_open 1).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine ⟨R, fun k hk => ?_⟩
  obtain ⟨r, hr, e⟩ := Set.mem_iUnion₂.1 (h hk)
  exact ⟨r, hr, r⁻¹ * k, e, (mul_inv_cancel_left r k).symm⟩
theorem cover (R : Finset (GLv (Fin n) v)) (hR : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∃ r ∈ R, ∃ j ∈ PrincipalCongruenceSubgroupOne v n, k = r * j)
    (a : Fin (n - 1) → ℕ) : ∃ P : Finset (GLv (Fin n) v), P.card ≤ R.card * Ideal.absNorm v.asIdeal ^ wt a ∧
      ∀ g, Cell v a g → ∃ h ∈ P, h⁻¹ * g ∈ Zs v n := by
  obtain ⟨T, hT, h⟩ := small_mu (v := v) a
  refine ⟨Finset.image₂ (· * ·) R T, (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ hT), ?_⟩
  rintro g ⟨c, k, hk, k', hk', rfl⟩
  obtain ⟨r, hr, j, hj, rfl⟩ := hR k hk
  obtain ⟨g0, hg0, j', hj', e⟩ := h j hj
  refine ⟨r * g0, Finset.mem_image₂_of_mem hr hg0, ?_⟩
  refine ⟨c, j' * k', mul_mem ((glD v (Fin n)).J_le 1 hj') hk', ?_⟩
  rw [mu_eq, (glD v (Fin n)).t_add trivial trivial]
  have hc1 := t_cen (v := v) c j
  have hc2 := t_cen (v := v) c g0
  generalize (glD v (Fin n)).t (fun _ => c) = τ at *
  generalize (glD v (Fin n)).t (∑ i, a i • TemperedCasselmanBound₂.mu n (i.val + 1) 1) = σ at *
  calc _ = g0⁻¹ * ((j * τ) * σ) * k' := by group
    _ = g0⁻¹ * (τ * (j * σ)) * k' := by rw [← hc1]; group
    _ = g0⁻¹ * (τ * g0) * j' * k' := by rw [e]; group
    _ = _ := by rw [hc2]; group
theorem inv_mul_mem_Zs {h x y : GLv (Fin n) v} (hx : h⁻¹ * x ∈ Zs v n) (hy : h⁻¹ * y ∈ Zs v n) : x⁻¹ * y ∈ Zs v n := by
  obtain ⟨c, k, hk, e⟩ := hx
  obtain ⟨d, k', hk', e'⟩ := hy
  refine ⟨d - c, k⁻¹ * k', mul_mem (inv_mem hk) hk', ?_⟩
  have e1 : (glD v (Fin n)).t (fun _ => d - c) = ((glD v (Fin n)).t (fun _ => c))⁻¹ * (glD v (Fin n)).t (fun _ => d) := by
    rw [← (glD v (Fin n)).t_neg trivial, ← (glD v (Fin n)).t_add trivial trivial]; congr 1; ext; simp [sub_eq_add_neg, add_comm]
  have e2 : x⁻¹ * y = (h⁻¹ * x)⁻¹ * (h⁻¹ * y) := by group
  have e3 := t_cen (v := v) (d - c) k⁻¹
  rw [e2, e, e']
  calc _ = k⁻¹ * (((glD v (Fin n)).t (fun _ => c))⁻¹ * (glD v (Fin n)).t (fun _ => d)) * k' := by group
    _ = _ := by rw [← e1, ← e3, mul_assoc]
theorem mem_integralGL_of_mem_Zs_of_det_eq_one {x : GLv (Fin n) v} (hx : x ∈ Zs v n) (hd : x.val.det = 1) : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : x = 1 := Units.ext (Subsingleton.elim _ _)
    rw [this]; exact one_mem _
  obtain ⟨c, k, hk, rfl⟩ := hx
  have hk1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk).2
  have et : (glD v (Fin n)).t (fun _ => c) = tG v (fun _ => c) := (glD v _).φ_t trivial
  have h1 : ‖((glD v (Fin n)).t (fun _ => c) * k).val.det‖ = 1 := by rw [hd, norm_one]
  rw [Units.val_mul, det_mul, norm_mul, hk1, mul_one, et, uniformizerTorus_val, det_diagonal, norm_prod] at h1
  simp only [SymplecticTransfer.norm_unif_zpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [← zpow_natCast, ← _root_.zpow_mul] at h1
  have h2 := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' (h1.trans (zpow_zero _).symm)
  have h3 : c = 0 := by simpa [hn.ne'] using h2
  subst h3
  rw [show (fun _ : Fin n => (0 : ℤ)) = 0 from rfl, (glD v (Fin n)).t_zero, one_mul]
  exact hk
end RamanujanSelberg.CoefficientDecayFromExponents.MatrixCoefficientDecay
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac MatrixCoefficientDecay
namespace MatrixCoefficientDecay
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem ker_compact : IsCompact {x : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker | x.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)} := by
  have hc : IsClosed ((GeneralLinearGroup.det : GLv (Fin n) v →* _).ker : Set (GLv (Fin n) v)) := by
    have : ((GeneralLinearGroup.det : GLv (Fin n) v →* _).ker : Set (GLv (Fin n) v)) = {g | g.val.det = 1} :=
      Set.ext fun g => by simp [MonoidHom.mem_ker, Units.ext_iff]
    rw [this]
    exact isClosed_eq (Continuous.matrix_det Units.continuous_val) continuous_const
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage SymplecticTransfer.integralGLSubgroup_compact
end MatrixCoefficientDecay
theorem vol : Vol := fun K _ _ n v => by
  letI : MeasurableSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := borel _
  haveI : BorelSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := ⟨rfl⟩
  intro ν hν
  haveI := hν
  have := (glD v (Fin n)).tg
  obtain ⟨R, hR⟩ := exists_reps (n := n) (v := v)
  set W := {x : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker | x.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)} with hW
  have hfin : ν W ≠ ⊤ := (ker_compact.measure_lt_top).ne
  refine ⟨R.card * (ν W).toReal, fun a => ?_⟩
  obtain ⟨P, hP, h⟩ := cover R hR a
  have hS : ∀ h : GLv (Fin n) v, ν {x | h⁻¹ * x.1 ∈ Zs v n} ≤ ν W := fun h => by
    rcases Set.eq_empty_or_nonempty {x : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker | h⁻¹ * x.1 ∈ Zs v n} with e | ⟨x0, h0⟩
    · simp [e]
    · rw [← measure_preimage_mul ν x0⁻¹ W]
      refine measure_mono fun x hx => ?_
      exact mem_integralGL_of_mem_Zs_of_det_eq_one (inv_mul_mem_Zs h0 hx) (congrArg Units.val (MonoidHom.mem_ker.1 (x0⁻¹ * x).2))
  have hsub : {x : (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker | Cell v a x.1} ⊆
      ⋃ g ∈ P, {x | g⁻¹ * x.1 ∈ Zs v n} := fun x hx => by
    obtain ⟨g, hg, e⟩ := h _ hx
    exact Set.mem_biUnion hg e
  have hq : (P.card : ℝ) ≤ R.card * q v ^ wt a := by
    have : ((P.card : ℕ) : ℝ) ≤ ((R.card * Ideal.absNorm v.asIdeal ^ wt a : ℕ) : ℝ) := Nat.cast_le.2 hP
    simpa [q] using this
  calc _ ≤ ν (⋃ g ∈ P, {x | g⁻¹ * x.1 ∈ Zs v n}) := measure_mono hsub
    _ ≤ ∑ g ∈ P, ν {x | g⁻¹ * x.1 ∈ Zs v n} := measure_biUnion_finset_le _ _
    _ ≤ P.card • ν W := Finset.sum_le_card_nsmul _ _ _ fun g _ => hS g
    _ = ENNReal.ofReal (P.card * (ν W).toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin, nsmul_eq_mul, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (ν W).toReal := ENNReal.toReal_nonneg
      nlinarith [mul_le_mul_of_nonneg_right hq this])
end RamanujanSelberg.CoefficientDecayFromExponents
end
end
section
namespace RamanujanSelberg
theorem l2F : L2F := CoefficientDecayFromExponents.asm CoefficientDecayFromExponents.cov CoefficientDecayFromExponents.vol (CoefficientDecayFromExponents.dec CoefficientDecayFromExponents.spec)
end RamanujanSelberg
end
