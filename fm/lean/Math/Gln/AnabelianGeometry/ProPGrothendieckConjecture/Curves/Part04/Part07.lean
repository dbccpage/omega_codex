import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part08
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Finset IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} (hp : p.Prime) {ζ w : K} (hζ : IsPrimitiveRoot ζ p)
  {y : F} (hy : y ^ p = algebraMap K F w) {σ : F ≃ₐ[K] F} (hσ : σ y = algebraMap K F ζ * y)
include hp hζ hy hσ

theorem galois_pow_apply_mem_adjoin_and_trace_mem_range {a : F} (ha : a ∈ K⟮y⟯) : (∀ i : ℕ, (σ ^ i) a ∈ K⟮y⟯) ∧ (σ ^ p) a = a ∧
    ∑ i ∈ range p, (σ ^ i) a ∈ (algebraMap K F).range := by
  have hi : IsIntegral K y := IsIntegral.of_pow hp.pos (hy ▸ isIntegral_algebraMap)
  have s1 : ∀ i : ℕ, (σ ^ i) y = algebraMap K F (ζ ^ i) * y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_mul, AlgEquiv.commutes, ih, pow_succ, map_mul]; ring
  have ha' : a ∈ K⟮y⟯.toSubalgebra := ha
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨q, rfl⟩ := ha'
  clear ha
  change (∀ i : ℕ, (σ ^ i) (aeval y q) ∈ K⟮y⟯) ∧ (σ ^ p) (aeval y q) = (aeval y q) ∧
    ∑ i ∈ range p, (σ ^ i) (aeval y q) ∈ (algebraMap K F).range
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, sum_add_distrib]
    exact ⟨fun i => add_mem (hq.1 i) (hr.1 i), by rw [hq.2.1, hr.2.1], add_mem hq.2.2 hr.2.2⟩
  | monomial k b =>
    have s2 : ∀ i : ℕ, (σ ^ i) (aeval y (monomial k b)) = algebraMap K F (b * (ζ ^ k) ^ i) * y ^ k := by
      intro i
      rw [aeval_monomial, map_mul, map_pow, s1, AlgEquiv.commutes]
      simp only [map_mul, map_pow]; ring
    simp only [s2]
    refine ⟨fun i => mul_mem (_root_.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self K y) _), ?_, ?_⟩
    · rw [pow_right_comm, hζ.pow_eq_one, one_pow, mul_one, aeval_monomial]
    · rw [← sum_mul, ← map_sum, ← mul_sum]
      by_cases hk : p ∣ k
      · obtain ⟨j, rfl⟩ := hk
        rw [pow_mul y, hy, ← map_pow, ← map_mul]; exact ⟨_, rfl⟩
      · rw [(hζ.pow_of_coprime k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk).symm).geom_sum_eq_zero hp.one_lt]
        simp

theorem prod_pow_apply_mem_algebraMap_range [CharZero K] {a : F} (ha : a ∈ K⟮y⟯) : ∏ i ∈ range p, (σ ^ i) a ∈ (algebraMap K F).range := by
  obtain ⟨h1, h2, -⟩ := galois_pow_apply_mem_adjoin_and_trace_mem_range hp hζ hy hσ ha
  by_cases a0 : a = 0
  · subst a0; simp [hp.ne_zero]
  have e : σ (∏ i ∈ range p, (σ ^ i) a) = ∏ i ∈ range p, (σ ^ i) a := by
    have := (prod_range_succ' (fun i => (σ ^ i) a) p).symm.trans (prod_range_succ (fun i => (σ ^ i) a) p)
    simp only [h2, pow_zero, AlgEquiv.one_apply, pow_succ', AlgEquiv.mul_apply] at this
    rw [map_prod]; exact mul_right_cancel₀ a0 this
  have m : ∏ i ∈ range p, (σ ^ i) a ∈ K⟮y⟯ := prod_mem fun i _ => h1 i
  generalize ∏ i ∈ range p, (σ ^ i) a = n at e m
  have e' : ∀ i : ℕ, (σ ^ i) n = n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, e, ih]
  obtain ⟨b, hb⟩ := (galois_pow_apply_mem_adjoin_and_trace_mem_range hp hζ hy hσ m).2.2
  simp only [e', sum_const, card_range, nsmul_eq_mul] at hb
  refine ⟨(p : K)⁻¹ * b, ?_⟩
  rw [map_mul, hb, ← map_natCast (algebraMap K F), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), map_one, one_mul]
end

theorem abv_div_le_of_le_mul {F : Type} [Field F] {v : AbsoluteValue F ℝ} {a b : F} {r : ℝ} (hr : 0 ≤ r) (h : v a ≤ r * v b) : v (a / b) ≤ r := by
  rw [map_div₀]; exact div_le_of_le_mul₀ (v.nonneg _) hr h

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
  {L : IntermediateField (Qb p) F} (h : IsNonarchimedean v)
include h

theorem abv_one_add_pow_smul_eq_one (p2 : p ≠ 2) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {η : Qb p} {G : F} (hG : v G ≤ 1) (h1 : ‖η‖ ≤ 1)
    (h2 : ‖η‖ < 1 ∨ ResidueNotPthPower v L G) : v (1 + η ^ p • G) = 1 := by
  have p0 := hp.out.ne_zero
  rw [Algebra.smul_def, map_pow]
  rcases h1.lt_or_eq with h3 | h3
  · refine abv_eq_one_of_residueCongruent h (residueCongruent_add_of_abv_lt_one h (by simp) ?_) (by simp)
    rw [mul_comm]; refine abv_mul_lt_one hG ?_
    rw [map_pow, hc]; exact pow_lt_one₀ (norm_nonneg _) h3 p0
  · have h4 := (h2.resolve_left h3.not_lt).2.2 _ (_root_.algebraMap_mem L (-η⁻¹))
    have h5 : v (algebraMap _ F η) = 1 := by rw [hc, h3]
    have h6 : algebraMap _ F η ≠ 0 := by intro e; simp [e] at h5
    refine le_antisymm (abv_add_le_of_le h (by simp) (abv_mul_le_one (abv_pow_le_one h5.le _) hG)) (h4.trans_eq ?_)
    rw [← one_mul (v _), ← one_pow p, ← h5, ← map_pow, ← map_mul, map_neg, map_inv₀, (hp.out.odd_of_ne_two p2).neg_pow,
      sub_neg_eq_add, mul_add, ← mul_pow, mul_inv_cancel₀ h6, one_pow, add_comm]

theorem residueCongruent_deriv_div_deriv_pow (hv : v (p : F) < 1) {G z H N : F} {δ : ℝ} (hG : IsSmoothWithCoordinate v D L G) (z0 : D z ≠ 0) (hz : v z ≤ 1) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (e1 : v (z ^ p - G) ≤ δ) (e2 : v (D G) = δ * v (D z)) (b : Fin p → L) (hH : H = ∑ i, (b i).1 * z ^ i.1)
    (hb : ∀ i, v (b i) ≤ 1) (hN : N ∈ L) (e3 : residueCongruent v N (H ^ p)) : residueCongruent v ((D H / D z) ^ p) (D N / D G) := by
  obtain ⟨⟨Gm, G1, -⟩, -, -, G0, hD⟩ := hG
  have zG : ∀ k : ℕ, residueCongruent v ((z ^ k) ^ p) (G ^ k) := fun k => by
    rw [pow_right_comm]; exact residueCongruent_pow h ⟨abv_pow_le_one hz _, e1.trans_lt d1⟩ k
  have bG : ∀ i, v (D (b i) / D G) ≤ 1 := fun i => (abv_div_le_of_le_mul (v.nonneg _) (hD _ (b i).2).2).trans (hb i)
  have bz : ∀ i, v (D (b i) / D z) < 1 := fun i => by
    rw [show D (b i) / D z = D (b i) / D G * (D G / D z) by field_simp]
    exact abv_mul_lt_one (bG i) ((abv_div_le_of_le_mul d0 e2.le).trans_lt d1)
  have n1 : ∀ k : ℕ, v (k : F) ≤ 1 := fun k => (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one h)
  have t1 : ∀ i : Fin p, v ((b i).1 * (i.1 * z ^ (i.1 - 1))) ≤ 1 := fun i => abv_mul_le_one (hb i) (abv_mul_le_one (n1 _) (abv_pow_le_one hz _))
  have a1 : residueCongruent v (D H / D z) (∑ i, (b i).1 * (i.1 * z ^ (i.1 - 1))) := by
    rw [hH, map_sum, sum_div]
    refine residueCongruent_sum h _ _ _ fun i _ => ?_
    rw [show D ((b i).1 * z ^ i.1) / D z = (b i).1 * (i.1 * z ^ (i.1 - 1)) + z ^ i.1 * (D (b i) / D z) by
      rw [D.leibniz, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp]
    exact residueCongruent_add_of_abv_lt_one h (t1 i) (abv_mul_lt_one (abv_pow_le_one hz _) (bz i))
  have a2 : residueCongruent v ((D H / D z) ^ p) (∑ i, (b i).1 ^ p * (i.1 * G ^ (i.1 - 1))) := by
    refine residueCongruent_trans h (residueCongruent_trans h (residueCongruent_pow h a1 p) (frobenius_residueCongruent_sum_pow_prime h hp.out hv _ _ fun i _ => t1 i)) (residueCongruent_sum h _ _ _ fun i _ => ?_)
    rw [mul_pow, mul_pow]
    exact residueCongruent_mul h (residueCongruent_refl (abv_pow_le_one (hb i) _)) (residueCongruent_mul h (frobenius_residueCongruent_natCast_pow_prime h hp.out hv _) (zG _))
  have a3 : residueCongruent v N (∑ i, (b i).1 ^ p * G ^ i.1) := by
    refine residueCongruent_trans h e3 ?_
    rw [hH]
    refine residueCongruent_trans h (frobenius_residueCongruent_sum_pow_prime h hp.out hv _ _ fun i _ => abv_mul_le_one (hb i) (abv_pow_le_one hz _)) (residueCongruent_sum h _ _ _ fun i _ => ?_)
    rw [mul_pow]; exact residueCongruent_mul h (residueCongruent_refl (abv_pow_le_one (hb i) _)) (zG _)
  have a4 : residueCongruent v (D (∑ i, (b i).1 ^ p * G ^ i.1) / D G) (∑ i, (b i).1 ^ p * (i.1 * G ^ (i.1 - 1))) := by
    rw [map_sum, sum_div]
    refine residueCongruent_sum h _ _ _ fun i _ => ?_
    rw [show D ((b i).1 ^ p * G ^ i.1) / D G = (b i).1 ^ p * (i.1 * G ^ (i.1 - 1)) + G ^ i.1 * (b i).1 ^ (p - 1) * (D (b i) / D G) * p by
      rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp]
    exact residueCongruent_add_of_abv_lt_one h (abv_mul_le_one (abv_pow_le_one (hb i) _) (abv_mul_le_one (n1 _) (abv_pow_le_one G1 _)))
      (abv_mul_lt_one (abv_mul_le_one (abv_mul_le_one (abv_pow_le_one G1 _) (abv_pow_le_one (hb i) _)) (bG i)) hv)
  have mL : ∑ i, (b i).1 ^ p * G ^ i.1 ∈ L := sum_mem fun i _ => mul_mem (pow_mem (b i).2 _) (pow_mem Gm _)
  refine residueCongruent_trans h a2 (residueCongruent_trans h (residueCongruent_symm h a4) ⟨a4.1, ?_⟩)
  rw [← sub_div, ← map_sub]
  exact (abv_div_le_of_le_mul (v.nonneg _) (hD _ (sub_mem mL hN)).2).trans_lt (residueCongruent_symm h a3).2
end

theorem meanOfTwoLeadingTerms_of (h0 : S0) (hN : KummerNormalForm) (hS : ST) : MeanOfTwoLeadingTerms := by
  intro p hp F _ _ v D L p2 h hc ζ η G y z σ sp hη f hf n hn hyp
  obtain ⟨sz, e1, e2, hL⟩ := hS p F v D L p2 h hc ζ η G y z σ _ _ sp rfl rfl
  obtain ⟨hζ, l1, l2, sG, hy, hyz, hσ⟩ := sp
  have inj := (algebraMap (Qb p) F).injective
  have cz : CharZero F := charZero_of_injective_algebraMap inj
  have t0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt l1
  have m0 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have p0 := hp.out.ne_zero
  have tm0 : 0 < ‖η‖ ^ (p - 1) := pow_pos t0 _
  have tm : ‖η‖ ^ (p - 1) ≤ ‖η‖ := pow_le_of_le_one t0.le l2 m0
  have hP : v (p : F) < ‖η‖ ^ (p - 1) * ‖η‖ ^ (p - 1) := by
    refine (abv_prime_le_abv_primitiveRoot_sub_one_pow h hp.out (hζ.map_of_injective inj)).trans_lt ?_
    rw [← map_one (algebraMap (Qb p) F), ← map_sub, hc, ← mul_pow, ← sq]
    exact pow_lt_pow_left₀ hη (norm_nonneg _) m0
  have Pt : v (p : F) < ‖η‖ := by nlinarith
  have hv : v (p : F) < 1 := Pt.trans_le l2
  have d0 : 0 ≤ v (p : F) / ‖η‖ ^ (p - 1) := div_nonneg (v.nonneg _) tm0.le
  have dm : v (p : F) / ‖η‖ ^ (p - 1) < ‖η‖ ^ (p - 1) := (div_lt_iff₀ tm0).2 hP
  generalize v (p : F) / ‖η‖ ^ (p - 1) = δ at *
  have Gm := sG.1.1
  have G0 := sG.2.2.2.1
  have hD := sG.2.2.2.2
  have z0 := sz.2.2.2.1
  have hζ' := hζ.map_of_injective (algebraMap (Qb p) L).injective
  have hy' : y ^ p = algebraMap L F ⟨1 + η ^ p • G, add_mem (one_mem _) (L.smul_mem Gm)⟩ := hy
  have hσ' : σ y = algebraMap L F (algebraMap (Qb p) L ζ) * y := by rw [hσ, Algebra.smul_def]; rfl
  have nL : ∀ a ∈ L⟮y⟯, ∏ i ∈ range p, (σ ^ i) a ∈ L := fun a ha => by
    obtain ⟨b, hb⟩ := prod_pow_apply_mem_algebraMap_range hp.out hζ' hy' hσ' ha
    rw [← hb]; exact b.2
  have sE : ∀ a ∈ L⟮y⟯, v a ≤ 1 → ∀ i : ℕ, residueCongruent v ((σ ^ i) a) a := fun a ha a1 i => by
    induction i with
    | zero => exact residueCongruent_refl a1
    | succ i ih =>
      refine residueCongruent_trans h (residueCongruent_symm h ⟨ih.1, ?_⟩) ih
      have := (hL _ ((galois_pow_apply_mem_adjoin_and_trace_mem_range hp.out hζ' hy' hσ' ha).1 i)).2.1
      rw [v.map_sub, pow_succ', AlgEquiv.mul_apply]
      have := mul_le_of_le_one_right (norm_nonneg (ζ - 1)) ih.1
      exact lt_of_mul_lt_mul_right (by linarith) t0.le
  have nE : ∀ a ∈ L⟮y⟯, v a ≤ 1 → residueCongruent v (∏ i ∈ range p, (σ ^ i) a) (a ^ p) := fun a ha a1 => by
    simpa using residueCongruent_prod h (range p) _ (fun _ => a) fun i _ => sE a ha a1 i
  have yp : v (y ^ p) = 1 := hy ▸ abv_one_add_pow_smul_eq_one h p2 hc sG.1.2.1 l2 (Or.inr sG.1)
  have y1 : v y = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) p0).1 (by rw [← map_pow, yp])
  have y0 : y ≠ 0 := by rintro rfl; simp at y1
  have ve := hc η
  have Dy : D y = algebraMap _ F η * D z := by rw [hyz, map_add, D.map_one_eq_zero, zero_add, D.map_smul, Algebra.smul_def]
  have Dp : p * D y / y = algebraMap _ F η ^ p * D G / y ^ p := by
    have := congrArg D hy
    rw [D.leibniz_pow, map_add, D.map_one_eq_zero, zero_add, D.map_smul, Algebra.smul_def (η ^ p), map_pow] at this
    rw [← this, ← pow_sub_one_mul p0 y, nsmul_eq_mul, smul_eq_mul]; field_simp
  generalize algebraMap _ F η = e at ve Dy Dp
  have e0 : e ≠ 0 := by rintro rfl; rw [← ve] at t0; simp at t0
  have pF : (p : F) ≠ 0 := Nat.cast_ne_zero.2 p0
  have w0 : p * D y / y ≠ 0 := by rw [Dy]; exact div_ne_zero (mul_ne_zero pF (mul_ne_zero e0 z0)) y0
  have n0 : n ≠ 0 := by rintro rfl; rw [div_zero, map_zero, eq_comm, v.eq_zero] at hyp; exact w0 hyp
  have f0 : f ≠ 0 := by rintro rfl; simp [p0] at hn; exact n0 hn
  obtain ⟨g, gL, H, HL, θ, hf1, H1, hθ⟩ := hN p F v D _ p2 h hc z ζ sz hζ f hf f0
  have l3 := l1.trans_le l2
  have θ1 : ‖θ‖ ≤ 1 := hθ.elim (fun k => k ▸ l3.le) fun k => k.2.1
  have u1 := abv_one_add_pow_smul_eq_one h p2 hc H1 θ1 (hθ.elim (fun k => Or.inl (by rw [k]; exact l3)) fun k => Or.inr k.2.2)
  have Dc : ∀ a, D (algebraMap _ F (θ ^ p) * a) = algebraMap _ F (θ ^ p) * D a := fun a => by
    rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]
  have Dc' : ∀ a, D (algebraMap _ F (θ ^ p) ^ p * a) = algebraMap _ F (θ ^ p) ^ p * D a := fun a => by
    rw [← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]
  have sc : ∀ i : ℕ, (σ ^ i) (algebraMap _ F (θ ^ p)) = algebraMap _ F (θ ^ p) := fun i => (σ ^ i).commutes (algebraMap (Qb p) L (θ ^ p))
  have cL : algebraMap _ F (θ ^ p) ∈ L⟮y⟯ := _root_.algebraMap_mem _ (algebraMap (Qb p) L (θ ^ p))
  have vc := hc (θ ^ p)
  rw [Algebra.smul_def] at hf1 u1
  rw [norm_pow] at vc
  generalize algebraMap _ F (θ ^ p) = c at *
  have c1 : v c ≤ 1 := vc ▸ pow_le_one₀ (norm_nonneg _) θ1
  have hL' : c * H ∈ L⟮y⟯ := mul_mem cL HL
  have uL : 1 + c * H ∈ L⟮y⟯ := add_mem (one_mem _) hL'
  have ch := abv_mul_le_one c1 H1
  have nw := abv_prod_one_add_sub_le_of_newton_sums h hp.out hv (fun i => (σ ^ i) (c * H)) (fun i => (sE _ hL' ch i).1) (mul_nonneg d0 (v.nonneg c)) fun k k0 => by
    simp only [← map_pow]
    refine (hL _ (pow_mem hL' k)).2.2.trans (mul_le_mul_of_nonneg_left ?_ d0)
    rw [map_pow]
    refine (pow_le_of_le_one (v.nonneg _) ch k0.ne').trans ?_
    rw [map_mul]; exact mul_le_of_le_one_right (v.nonneg _) H1
  have EL := sub_mem (sub_mem (nL _ uL) (one_mem _)) (nL _ hL')
  have n1 := nE _ uL u1.le
  obtain ⟨b, hb, hb1⟩ := (hL H HL).1
  have core := residueCongruent_deriv_div_deriv_pow h hv sG z0 sz.1.2.1 d0 (by linarith) e1 e2 b hb (fun i => (hb1 i).trans H1) (nL H HL) (nE H HL H1)
  have gN := nL g gL
  rw [hf1] at hn
  simp only [map_mul, map_pow, map_add, map_one, sc, prod_mul_distrib, prod_pow, prod_const, card_range] at hn EL nw n1
  generalize ∏ i ∈ range p, (1 + c * (σ ^ i) H) = U at *
  generalize ∏ i ∈ range p, (σ ^ i) H = N at *
  generalize ∏ i ∈ range p, (σ ^ i) g = M at *
  have up : v ((1 + c * H) ^ p) = 1 := by rw [map_pow, u1, one_pow]
  have U1 := abv_eq_one_of_residueCongruent h n1 up
  have g0 : g ≠ 0 := by rintro rfl; simp [p0] at hf1; exact f0 hf1
  have M0 : M ≠ 0 := by rintro rfl; simp [p0] at hn; exact n0 hn
  have u0 : 1 + c * H ≠ 0 := by intro k; simp [k] at u1
  have U0 : U ≠ 0 := by intro k; simp [k] at U1
  have lg : ∀ a u : F, a ≠ 0 → u ≠ 0 → D (a ^ p * u) / (a ^ p * u) = p * (D a / a) + D u / u := fun a u a0 u0 => by
    rw [D.leibniz, D.leibniz_pow, ← pow_sub_one_mul p0 a]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp; ring
  have XH : v (D H / D z) ≤ 1 := (abv_div_le_of_le_mul (v.nonneg _) (sz.2.2.2.2 H HL).2).trans H1
  have vX : v (D H / D z * (y * (1 + c * H)⁻¹)) = v (D H / D z) := by rw [map_mul, map_mul, map_inv₀, y1, u1]; simp
  have qA : D f / f / (D y / y) = D g / D z / g * y * (p / e) + c / e * (D H / D z * (y * (1 + c * H)⁻¹)) := by
    rw [hf1, lg _ _ g0 u0, map_add, D.map_one_eq_zero, Dc, Dy]; field_simp; ring
  have qB : D n / n / (p * D y / y) = D M / D G / M * y * (D G / D z / e) + (c / e) ^ p * (D N / D G * (y ^ p * U⁻¹))
      + D (U - 1 - c ^ p * N) / D G * (y ^ p * U⁻¹) / e ^ p := by
    rw [hn, lg _ _ M0 U0, add_div, add_assoc]
    congr 1
    · rw [Dy]; field_simp
    · rw [Dp, map_sub, map_sub, D.map_one_eq_zero, Dc', div_pow]; field_simp; ring
  have hB : v (D n / n / (p * D y / y)) = 1 := by rw [map_div₀, hyp, div_self (v.ne_zero w0)]
  rw [qB] at hB
  rw [qA, qB]
  have vk : v (c / e) = v c / ‖η‖ := by rw [map_div₀, ve]
  refine abv_add_mul_pow_sub_lt_one h hp.out (q := δ / ‖η‖ ^ (p - 1)) ?_ (vX ▸ XH) ?_ ?_ ((div_lt_one tm0).2 dm) ?_ ?_ hB
  · rw [mul_pow, mul_pow, inv_pow]
    exact residueCongruent_mul h core (residueCongruent_mul h (residueCongruent_refl yp.le) (residueCongruent_symm h (residueCongruent_inv h n1 up)))
  · refine abv_mul_lt_one (abv_mul_le_one (abv_div_le_of_le_mul zero_le_one ?_) y1.le) ?_
    · rw [one_mul]; exact abv_div_le_of_le_mul (v.nonneg _) (sz.2.2.2.2 g gL).2
    · rw [map_div₀, ve]; exact (div_lt_one t0).2 Pt
  · refine abv_mul_lt_one (abv_mul_le_one (abv_div_le_of_le_mul zero_le_one ?_) y1.le) ?_
    · rw [one_mul]; exact abv_div_le_of_le_mul (v.nonneg _) (hD M gN).2
    · rw [map_div₀, ve, div_lt_one t0]
      exact (abv_div_le_of_le_mul d0 e2.le).trans_lt (dm.trans_le tm)
  · rw [vk, div_mul_div_comm, pow_sub_one_mul p0, map_div₀, map_pow, ve, map_mul, map_mul, yp, map_inv₀, U1, inv_one, mul_one, mul_one]
    exact div_le_div_of_nonneg_right ((abv_div_le_of_le_mul (v.nonneg _) (hD _ EL).2).trans nw) (pow_pos t0 _).le
  · intro k1
    rcases hθ with rfl | k
    · exfalso
      rw [vk, vc, one_lt_div t0] at k1
      have := pow_le_of_le_one (norm_nonneg _) l3.le p0
      linarith
    · have := (((h0 p F v D _ p2 h hc z sz).2 H HL).2.1 H1).1 k.2.2
      rw [vX, map_div₀, this, div_self (v.ne_zero z0)]
end ProPGrothendieck.CurveTowers.F
