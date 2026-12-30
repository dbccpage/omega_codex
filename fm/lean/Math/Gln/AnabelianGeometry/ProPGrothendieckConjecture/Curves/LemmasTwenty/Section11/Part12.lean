import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Finset IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem mp_of : MeanOfTwoForms := by
  intro q
  by_cases q1 : ¬ 1 < q
  · exact ⟨0, one_pos, fun p hp _ _ _ _ _ _ _ _ _ e => absurd (e ▸ hp.out.one_lt) q1⟩
  replace q1 : (1 : ℝ) < q := by exact_mod_cast not_not.1 q1
  refine ⟨Real.exp (-(Real.log q / (20 * q ^ 2))), Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos (Real.log_pos q1) (by positivity))), ?_⟩
  rintro p hp F _ _ v D L p2 h hc rfl ζ η G y z σ r sp hr f hf n hn hy1 hy2
  obtain ⟨sz, e1, e2, hL⟩ := y_ST p F v D L p2 h hc ζ η G y z σ _ _ sp rfl rfl
  obtain ⟨hζ, l1, l2, sG, hy, hyz, hσ⟩ := sp
  have inj := (algebraMap (Qb p) F).injective
  have cz : CharZero F := charZero_of_injective_algebraMap inj
  have t0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt l1
  have m0 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have p0 := hp.out.ne_zero
  have tm0 : 0 < ‖η‖ ^ (p - 1) := pow_pos t0 _
  have l0 := (norm_sub_one_pos_and_lt_one hζ).1
  have vp : v (p : F) = ‖ζ - 1‖ ^ (p - 1) := by rw [← map_natCast (algebraMap (Qb p) F), hc, C.norm_prime_eq_norm_primitiveRoot_sub_one_pow hζ]
  have s1 : ‖ζ - 1‖ / ‖η‖ < 1 := (div_lt_one t0).2 l1
  have γ0 : 0 < v (D G) := v.pos sG.2.2.2.1
  have re := fun a => mp_re (n := p - 1) (R := r / v (D G)) (by have := hp.out.two_le; omega) q1 t0 l0 (by
    rw [← C.norm_prime_eq_norm_primitiveRoot_sub_one_pow hζ, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, inv_mul_cancel₀ (by positivity)]) a (by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos γ0 _)]; exact hr)
  rw [Nat.sub_add_cancel hp.out.pos, ← Nat.cast_add_one, Nat.sub_add_cancel hp.out.pos, div_pow, ← vp] at re
  obtain ⟨s, hs⟩ : ∃ s : Set.Icc (0 : ℝ) 1, ‖ζ - 1‖ / ‖η‖ = s := ⟨⟨_, by positivity, s1.le⟩, rfl⟩
  have ds : v (p : F) / ‖η‖ ^ (p - 1) ≤ s := by rw [vp, ← div_pow, hs]; exact pow_le_of_le_one s.2.1 s.2.2 m0
  have pd : v (p : F) ≤ v (p : F) / ‖η‖ ^ (p - 1) := le_div_self (v.nonneg _) tm0 (pow_le_one₀ t0.le l2)
  have vz : v (p * D z) = v (D G) * ‖η‖ ^ (p - 1) := by rw [e2, map_mul]; field_simp
  have d0 := (v.nonneg _).trans pd
  rw [hs] at s1 re
  have hv := (pd.trans ds).trans_lt s1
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
  have sE : ∀ a ∈ L⟮y⟯, v a ≤ 1 → ∀ i : ℕ, mp_E v s ((σ ^ i) a) a := fun a ha a1 i => by
    induction i with
    | zero => exact mp_refl a1
    | succ i ih =>
      refine mp_trans h (mp_symm h ⟨ih.1, ?_⟩) ih
      have := (hL _ ((galois_pow_apply_mem_adjoin_and_trace_mem_range hp.out hζ' hy' hσ' ha).1 i)).2.1
      rw [v.map_sub, pow_succ', AlgEquiv.mul_apply, ← hs, le_div_iff₀ t0]
      exact this.trans (mul_le_of_le_one_right (norm_nonneg (ζ - 1)) ih.1)
  have nE : ∀ a ∈ L⟮y⟯, v a ≤ 1 → mp_E v s (∏ i ∈ range p, (σ ^ i) a) (a ^ p) := fun a ha a1 => by
    simpa using mp_prod h (range p) _ (fun _ => a) fun i _ => sE a ha a1 i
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
  have r0 : 0 ≤ r := (v.nonneg _).trans hy1
  replace re := re (by rwa [Dp, map_div₀, yp, div_one, map_mul, map_pow, ve, ← le_div_iff₀ γ0] at hy2)
  have wz : (p * D y / y) ^ (p - 1) = (p * D z) ^ p / D G := mul_right_cancel₀ w0 (by
    rw [pow_sub_one_mul p0]
    conv_rhs => rw [Dp]
    rw [Dy, div_pow, mul_left_comm, mul_pow]
    field_simp)
  by_cases f0 : f = 0
  · subst f0
    obtain rfl : n = 0 := by simp [hn, p0]
    simp only [div_zero, zero_pow p0, mul_zero, sub_zero, map_zero]
    positivity
  have n0 : n ≠ 0 := hn ▸ prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 f0
  obtain ⟨g, gL, H, HL, θ, hf1, H1, hθ⟩ := kummerNormalForm_holds p F v D _ p2 h hc z ζ sz hζ f hf f0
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
  have core := mp_core h (pd.trans ds) sG z0 sz.1.2.1 d0 ds e1 e2 b hb (fun i => (hb1 i).trans H1) (nL H HL) (nE H HL H1)
  have gN := nL g gL
  rw [hf1] at hn
  simp only [map_mul, map_pow, map_add, map_one, sc, prod_mul_distrib, prod_pow, prod_const, card_range] at hn EL nw n1
  generalize ∏ i ∈ range p, (1 + c * (σ ^ i) H) = U at *
  generalize ∏ i ∈ range p, (σ ^ i) H = N at *
  generalize ∏ i ∈ range p, (σ ^ i) g = M at *
  have up : v ((1 + c * H) ^ p) = 1 := by rw [map_pow, u1, one_pow]
  have U1 := abv_eq_one_of_residueCongruent h ⟨n1.1, n1.2.trans_lt s1⟩ up
  have g0 : g ≠ 0 := by rintro rfl; simp [p0] at hf1; exact f0 hf1
  have M0 : M ≠ 0 := by rintro rfl; simp [p0] at hn; exact n0 hn
  have u0 : 1 + c * H ≠ 0 := by intro k; simp [k] at u1
  have U0 : U ≠ 0 := by intro k; simp [k] at U1
  have lg : ∀ a u : F, a ≠ 0 → u ≠ 0 → D (a ^ p * u) / (a ^ p * u) = p * (D a / a) + D u / u := fun a u a0 u0 => by
    rw [D.leibniz, D.leibniz_pow, ← pow_sub_one_mul p0 a]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp; ring
  have XH : v (D H / D z) ≤ 1 := (abv_div_le_of_le_mul (v.nonneg _) (sz.2.2.2.2 H HL).2).trans H1
  have vX : v (D H / D z * (1 + c * H)⁻¹) = v (D H / D z) := by rw [map_mul, map_inv₀, u1]; simp
  have qA : p * D f / f = p * D z * (D g / D z / g * p + c * (D H / D z * (1 + c * H)⁻¹)) := by
    rw [mul_div_assoc, hf1, lg _ _ g0 u0, map_add, D.map_one_eq_zero, Dc]; field_simp; ring
  have qB : D n / n / D G = D M / D G / M * p + c ^ p * (D N / D G * U⁻¹) + U⁻¹ * (D (U - 1 - c ^ p * N) / D G) := by
    rw [hn, lg _ _ M0 U0, map_sub, map_sub, D.map_one_eq_zero, Dc']; field_simp; ring
  have hB : v (D n / n / D G) ≤ r / v (D G) := by rw [map_div₀]; gcongr
  have co : mp_E v s ((D H / D z * (1 + c * H)⁻¹) ^ p) (D N / D G * U⁻¹) := by
    rw [mul_pow, inv_pow]
    exact mp_mul h core (mp_symm h (mp_inv n1 U1 up))
  rw [qB] at hB
  have fin := mp_fin h (A := D g / D z / g * p) (ds.trans s.2.2) co (vX ▸ XH) c1 (absoluteValue_mul_le_of_le_one (abv_div_le_of_le_mul zero_le_one (by rw [one_mul]; exact abv_div_le_of_le_mul (v.nonneg _) (sz.2.2.2.2 g gL).2)) pd)
    (absoluteValue_mul_le_of_le_one (abv_div_le_of_le_mul zero_le_one (by rw [one_mul]; exact abv_div_le_of_le_mul (v.nonneg _) (hD M gN).2)) pd)
    (absoluteValue_mul_le_of_le_one (by simp [U1]) (((abv_div_le_of_le_mul (v.nonneg _) (hD _ EL).2).trans nw).trans (mul_le_of_le_one_right d0 c1))) (hθ.imp (fun k => ?_) fun k => ?_) hB
  · rw [← qB] at fin
    rw [qA, wz, div_mul_comm ((p * D z) ^ p), mul_pow (p * D z), mul_comm _ ((p * D z) ^ p), ← mul_sub, map_mul, map_pow, vz, mul_pow (v (D G)), mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left fin (pow_pos tm0 _).le).trans re) (pow_pos γ0 _).le).trans_eq ?_
    rw [← mul_pow, mul_left_comm, mul_div_cancel₀ r γ0.ne']
  · refine (pow_le_of_le_one (v.nonneg _) c1 p0).trans (.trans ?_ pd)
    rw [vc, vp, k]
    exact pow_le_pow_of_le_one l0.le l3.le (Nat.sub_le _ _)
  · have := (((s0_holds p F v D _ p2 h hc z sz).2 H HL).2.1 H1).1 k.2.2
    have co' := mp_symm h co
    exact abv_eq_one_of_residueCongruent h ⟨co'.1, co'.2.trans_lt s1⟩ (by rw [map_pow, vX, map_div₀, this, div_self (v.ne_zero z0), one_pow])
theorem mp_holds : MeanOfTwoForms := mp_of
end ProPGrothendieck.CurveTowers.T.K
