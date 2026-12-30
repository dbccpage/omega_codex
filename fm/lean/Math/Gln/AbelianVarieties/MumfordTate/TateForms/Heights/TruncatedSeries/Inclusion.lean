import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.SizedPolynomials
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
theorem inclusion_of_moving (h : S.GeneratorAndPrimePowerElement) : S.CentresMovedIntoField := by
  intro K _ _ p _ io P V _ _ d
  classical
  obtain ⟨θ, ϖ, f, C₀, e, he0, hfm, hfθ, hf'θ, hϖ0, hϖp, hint, hrep, hdiv, happ⟩ := h K p io
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hnp := padicComplex_norm_prime₁₃ p
  have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have heK : ‖io (e : K)‖ ≠ 0 := by
    rw [map_natCast]; exact norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr he0)
  obtain ⟨e₀, he₀⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm heK)) hpi
  have hϖK : (ϖ : K) ≠ 0 := fun h0 => hϖ0 (IsFractionRing.injective (𝓞 K) K (by rw [map_zero]; exact h0))
  have hϖn : 0 < ‖io ϖ‖ := norm_pos_iff.mpr ((map_ne_zero io).mpr hϖK)
  obtain ⟨e₁, he₁⟩ := exists_pow_lt_of_lt_one hϖn hpi
  obtain ⟨sϖ, hsϖ⟩ := exists_houseBound ϖ
  set nP := Fintype.card P with hnP
  set nV := Fintype.card V with hnV
  set c₁ := 2 * d * e₁ + 1 with hc₁
  set G := p + d + e + C₀ + c₁ + nP + nV + sϖ + e₀ + 1 with hG
  refine ⟨θ, f, 1000 * G ^ 4, hfm, hfθ, hf'θ, ?_⟩
  intro L r s M o w ho hw
  have hG1 : 1 ≤ G := by omega
  obtain ⟨ar1, ar2, ar3, ar4, ar5, ar6, ar7, ar8⟩ := monomialDivision_size_inequalities G p d e C₀ c₁ nP nV sϖ s r L M hG1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set R' := c₁ * (r + 1) + L * (s + 1) with hR'
  set Hy := C₀ * (R' + L + 1) with hHy
  set Lz := p ^ L with hLz
  have hLz0 : Lz ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set bx := exponentBox₂ (fun i => (2 * d + 1) * o i) with hbx
  have hcl : ∀ x ∈ closure (Set.range io), ((p : ℂ_[p]) ^ L) * x ∈ closure (Set.range io) := by
    intro x hx
    refine map_mem_closure (continuous_const.mul continuous_id) hx ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(p : K) ^ L * k, by simp⟩
  have hpL : (0 : ℝ) < (p : ℝ) ^ L := pow_pos hp0 L
  have hx1 : ∀ u β, ‖((p : ℂ_[p]) ^ L) * MvPowerSeries.coeff β (w u)‖ ≤ 1 := by
    intro u β
    rw [norm_mul, norm_pow, hnp, inv_pow]
    have := (hw u β).2
    calc ((p : ℝ) ^ L)⁻¹ * ‖MvPowerSeries.coeff β (w u)‖ ≤ ((p : ℝ) ^ L)⁻¹ * (p : ℝ) ^ L := by
          gcongr
      _ = 1 := inv_mul_cancel₀ hpL.ne'
  choose y hyH hyN using fun (u : V) (β : P →₀ ℕ) => happ _ (hcl _ (hw u β).1) (hx1 u β) (R' + L)
  set A : V → MvPolynomial P (𝓞 K) := fun u => ∑ β ∈ bx, monomial β (y u β) with hA
  set a : V → MvPolynomial P K := fun u => C ((Lz : K)⁻¹) * map (algebraMap (𝓞 K) K) (A u) with ha
  have hca : ∀ u β, (a u).coeff β = if β ∈ bx then (Lz : K)⁻¹ * (y u β : K) else 0 := by
    intro u β
    simp only [ha, hA, coeff_C_mul, map_sum, map_monomial, coeff_sum, coeff_monomial]
    try (rw [Finset.sum_ite_eq']; split_ifs <;> simp)
  have hRr : r ≤ R' := by
    have : r + 1 ≤ c₁ * (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have happrox : ∀ u β, β ∈ bx → ‖io ((a u).coeff β) - MvPowerSeries.coeff β (w u)‖ ≤ ((p : ℝ) ^ R')⁻¹ := by
    intro u β hmem
    rw [hca, if_pos hmem]
    have hpC : ((p : ℂ_[p]) ^ L) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have e1 : io ((Lz : K)⁻¹ * (y u β : K)) - MvPowerSeries.coeff β (w u) =
        ((p : ℂ_[p]) ^ L)⁻¹ * (io (y u β : K) - (p : ℂ_[p]) ^ L * MvPowerSeries.coeff β (w u)) := by
      rw [map_mul, map_inv₀, map_natCast, hLz]
      push_cast
      field_simp
    rw [e1, norm_mul, norm_inv, norm_pow, hnp, inv_pow, inv_inv]
    calc (p : ℝ) ^ L * ‖io (y u β : K) - (p : ℂ_[p]) ^ L * MvPowerSeries.coeff β (w u)‖
        ≤ (p : ℝ) ^ L * ((p : ℝ) ^ (R' + L))⁻¹ := mul_le_mul_of_nonneg_left (hyN u β) (by positivity)
      _ = ((p : ℝ) ^ R')⁻¹ := by rw [pow_add]; field_simp
  have hdegbx : ∀ β ∈ bx, β.degree ≤ (2 * d + 1) * M * nP := by
    intro β hβ
    rw [hbx, mem_exponentBox₂] at hβ
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, β i ≤ ∑ _i : P, (2 * d + 1) * M := Finset.sum_le_sum fun i _ =>
          (hβ i).le.trans (Nat.mul_le_mul le_rfl (ho i))
      _ = (2 * d + 1) * M * nP := by simp [hnP, mul_comm]
  have hcard : bx.card ≤ 2 ^ ((2 * d + 1) * M * nP) := by
    refine (card_exponentBox_le₂ _ ((2 * d + 1) * M) fun i => Nat.mul_le_mul le_rfl (ho i)).trans ?_
    exact pow_le_two_pow_mul₃ _ _
  refine ⟨((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K), (e : 𝓞 K) * ϖ ^ r, a, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hN : io (((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K) : K) =
        (e : ℂ_[p]) ^ (2 * d + 1) * (p : ℂ_[p]) ^ (L * (s + 1)) := by simp
    rw [map_natCast] at he₀
    rw [hN, norm_mul, norm_pow, norm_pow, hnp, pow_add, mul_inv, inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hG1 : 1 ≤ G := by omega
    have hc : e₀ * (2 * d + 1) ≤ 1000 * G ^ 4 := by
      have h1 : e₀ ≤ G := by omega
      have h2 : 2 * d + 1 ≤ 3 * G := by omega
      have h3 : G ^ 2 ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
      calc e₀ * (2 * d + 1) ≤ G * (3 * G) := Nat.mul_le_mul h1 h2
        _ = 3 * G ^ 2 := by ring
        _ ≤ 1000 * G ^ 4 := by omega
    calc ((p : ℝ) ^ (1000 * G ^ 4))⁻¹ = ((p : ℝ)⁻¹) ^ (1000 * G ^ 4) := (inv_pow _ _).symm
      _ ≤ ((p : ℝ)⁻¹) ^ (e₀ * (2 * d + 1)) := pow_le_pow_of_le_one (by positivity) hpi.le hc
      _ = (((p : ℝ)⁻¹) ^ e₀) ^ (2 * d + 1) := pow_mul _ _ _
      _ ≤ ‖(e : ℂ_[p])‖ ^ (2 * d + 1) := pow_le_pow_left₀ (by positivity) he₀.le _
  ·
    have hN : io (((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K) : K) =
        (e : ℂ_[p]) ^ (2 * d + 1) * (p : ℂ_[p]) ^ (L * (s + 1)) := by simp
    have he1 : ‖(e : ℂ_[p])‖ ≤ 1 := by simpa using hint (e : 𝓞 K)
    rw [hN, norm_mul, norm_pow, norm_pow, hnp, inv_pow]
    calc ‖(e : ℂ_[p])‖ ^ (2 * d + 1) * ((p : ℝ) ^ (L * (s + 1)))⁻¹ ≤ 1 * ((p : ℝ) ^ L)⁻¹ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) he1) (inv_anti₀ (by positivity)
            (pow_le_pow_right₀ hp1.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)))) (by positivity) zero_le_one
      _ = _ := one_mul _
  ·
    have he1 : ‖(e : ℂ_[p])‖ ≤ 1 := by simpa using hint (e : 𝓞 K)
    have hE : io (((e : 𝓞 K) * ϖ ^ r : 𝓞 K) : K) = (e : ℂ_[p]) * io (ϖ : K) ^ r := by simp
    rw [hE, norm_mul, norm_pow, ← inv_pow]
    calc ‖(e : ℂ_[p])‖ * ‖io (ϖ : K)‖ ^ r ≤ 1 * (p : ℝ)⁻¹ ^ r :=
          mul_le_mul he1 (pow_le_pow_left₀ (norm_nonneg _) hϖp _) (by positivity) zero_le_one
      _ = _ := one_mul _
  ·
    intro u β hβ
    have hmem : β ∈ bx := by
      rw [hbx, mem_exponentBox₂]
      intro i
      have := hβ i
      have : o i ≤ (2 * d + 1) * o i := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact (happrox u β hmem).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le hRr))
  · dsimp only
    have hθ : ∀ F : Polynomial ℤ, ((Polynomial.aeval θ F : 𝓞 K) : K) = Polynomial.aeval (θ : K) F :=
      ringOfIntegers_coe_aeval θ
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      have hh : e ^ (2 * d + 1) * p ^ (L * (s + 1)) ≤ 2 ^ (e * (2 * d + 1) + p * L * (s + 1)) := by
        calc e ^ (2 * d + 1) * p ^ (L * (s + 1)) ≤ 2 ^ (e * (2 * d + 1)) * 2 ^ (p * (L * (s + 1))) :=
              Nat.mul_le_mul (pow_le_two_pow_mul₃ _ _) (pow_le_two_pow_mul₃ _ _)
          _ = 2 ^ (e * (2 * d + 1) + p * L * (s + 1)) := by rw [← pow_add, mul_assoc p]
      have e1 : ((((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K)) : K) = ((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : K) :=
        map_natCast _ _
      rw [e1]
      exact sized_natCast_const _ _ _ _ hh ar1
    ·
      intro j
      rcases j with _ | i
      · have hHou : HouseBound (r * sϖ) (ϖ ^ r) := fun σ => by
          have e0 : ((ϖ ^ r : 𝓞 K) : K) = (ϖ : K) ^ r := by push_cast; ring
          rw [e0, map_pow, norm_pow, mul_comm, pow_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (hsϖ σ) r
        obtain ⟨F, hFd, hFc, hFe⟩ := hrep _ _ hHou
        have hε : (((e : 𝓞 K) * ϖ ^ r : 𝓞 K) : K) = Polynomial.aeval (θ : K) F := by rw [← hθ, ← hFe]
        show Szd (P := P) (θ : K) (1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1)) (C (((e : 𝓞 K) * ϖ ^ r : 𝓞 K) : K))
        rw [hε]
        exact sized_of_natDegree_le_of_abs_coeff_le _ F C₀ (r * sϖ + C₀) _ hFd hFc (by omega)
      · show Szd (P := P) (θ : K) (1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1)) (X i ^ o i)
        exact sized_X_pow _ i (o i) _ (by have := ho i; omega)
    ·
      choose F' hF'd hF'c hF'e using fun u β => hrep _ (y u β) (hyH u β)
      intro u
      have hpK : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hk : (e ^ (2 * d) * p ^ (L * s) : ℕ) ≤ 2 ^ (2 * d * e + p * L * s) := by
        calc e ^ (2 * d) * p ^ (L * s) ≤ 2 ^ (e * (2 * d)) * 2 ^ (p * (L * s)) :=
              Nat.mul_le_mul (pow_le_two_pow_mul₃ _ _) (pow_le_two_pow_mul₃ _ _)
          _ = 2 ^ (2 * d * e + p * L * s) := by rw [← pow_add, mul_assoc p, mul_comm e]
      have := sized_sum_of_degree_le_of_card_mul_le (P := P) (θ : K) bx ((e ^ (2 * d) * p ^ (L * s) : ℕ) : ℤ) (F' u) id (Hy + C₀) C₀
        ((2 * d + 1) * M * nP) (1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1))
        (fun β _ => ⟨hF'd u β, hF'c u β⟩)
        (fun β hβ => hdegbx β hβ)
        (by omega)
        (by
          have h1 := nat_succ_le_two_pow C₀
          rw [Int.natAbs_natCast]
          calc bx.card * ((e ^ (2 * d) * p ^ (L * s)) * ((C₀ + 1) * 2 ^ (Hy + C₀)))
              ≤ 2 ^ ((2 * d + 1) * M * nP) * (2 ^ (2 * d * e + p * L * s) * (2 ^ C₀ * 2 ^ (Hy + C₀))) :=
                Nat.mul_le_mul hcard (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ h1))
            _ = 2 ^ ((2 * d + 1) * M * nP + (2 * d * e + p * L * s) + (C₀ + (Hy + C₀))) := by
                rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ar4)
      convert this using 1
      exact smul_sum_monomial_eq_sum_C_mul_monomial bx (y u) (F' u) θ e p L s d hpK (hF'e u)
    ·
      intro g hg htiny α hα
      have hg1 : g.totalDegree ≤ s := hg.1
      set K₁ := (2 * d + 1) * M * nP with hK₁
      have hB1 : (1 : ℝ) ≤ 2 ^ (K₁ + Hy + 1) := one_le_pow₀ one_le_two
      have hB : ∀ (σ : K →+* ℂ) u, sizeL1Norm (fun x : ℂ => ‖x‖) (map (σ.comp (algebraMap (𝓞 K) K)) (A u)) + 1 ≤
          (2 : ℝ) ^ (K₁ + Hy + 1) := by
        intro σ u
        have h1 : sizeL1Norm (fun x : ℂ => ‖x‖) (map (σ.comp (algebraMap (𝓞 K) K)) (A u)) ≤ (bx.card : ℝ) * 2 ^ Hy := by
          simp only [hA, map_sum, map_monomial]
          refine (sizeL1Norm_sum_le isSizeFunction_complex_norm _ _).trans ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun β _ => ?_
          rw [sizeL1Norm_monomial isSizeFunction_complex_norm.zero]
          exact hyH u β σ
        have h2 : (bx.card : ℝ) ≤ 2 ^ K₁ := by exact_mod_cast hcard
        have h3 : (1 : ℝ) ≤ 2 ^ K₁ * 2 ^ Hy := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
        calc _ ≤ (bx.card : ℝ) * 2 ^ Hy + 1 := by linarith
          _ ≤ 2 ^ K₁ * 2 ^ Hy + 1 := by gcongr
          _ ≤ 2 ^ K₁ * 2 ^ Hy * 2 := by linarith
          _ = 2 ^ (K₁ + Hy + 1) := by rw [pow_succ, pow_add]
      obtain ⟨E, hEeq, hEb⟩ := exists_integral_jet_coeff_embedding_norm_le A Lz s hLz0 g hg1 α _ hB1 hB
      rw [← ha] at hEeq
      set Q := (jt a g).coeff α with hQ
      set Sz := p * L * d + s * (nV + 1) + p * L * s + s * (K₁ + Hy + 1) with hSz
      have hzH : ∀ β, HouseBound Sz (E.coeff β) := by
        intro β σ
        refine (hEb σ β).trans ?_
        have h1 : Lz ^ α.degree ≤ 2 ^ (p * L * d) := by
          calc Lz ^ α.degree ≤ (2 ^ (p * L)) ^ α.degree := Nat.pow_le_pow_left (pow_le_two_pow_mul₃ p L) _
            _ ≤ (2 ^ (p * L)) ^ d := Nat.pow_le_pow_right Nat.one_le_two_pow hα.le
            _ = 2 ^ (p * L * d) := (pow_mul _ _ _).symm
        have h2 : mvPolynomialLength (degreeScaledPolynomial g s Lz) ≤ 2 ^ (s * (nV + 1)) * 2 ^ (p * L * s) := by
          refine (mvPolynomialLength_degreeScaledPolynomial_le g s Lz (by rw [Int.natAbs_natCast]; exact Nat.one_le_iff_ne_zero.mpr hLz0)).trans ?_
          rw [Int.natAbs_natCast]
          refine Nat.mul_le_mul (mvPolynomialLength_le_two_pow_of_low s g hg) ?_
          calc Lz ^ s ≤ (2 ^ (p * L)) ^ s := Nat.pow_le_pow_left (pow_le_two_pow_mul₃ p L) _
            _ = 2 ^ (p * L * s) := (pow_mul _ _ _).symm
        calc (Lz : ℝ) ^ α.degree * (mvPolynomialLength (degreeScaledPolynomial g s Lz) : ℝ) * (2 ^ (K₁ + Hy + 1)) ^ s
            ≤ (2 : ℝ) ^ (p * L * d) * ((2 : ℝ) ^ (s * (nV + 1)) * 2 ^ (p * L * s)) * (2 ^ (K₁ + Hy + 1)) ^ s := by
              gcongr
              · exact_mod_cast h1
              · exact_mod_cast h2
          _ = 2 ^ Sz := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, hSz]
              congr 1
              ring
      have hEc : ∀ β, ((E.coeff β : 𝓞 K) : K) = (Lz : K) ^ s * Q.coeff β := by
        intro β
        have := congrArg (fun F : MvPolynomial P K => F.coeff β) hEeq
        rw [coeff_map, coeff_C_mul] at this
        exact this
      have hpad : ∀ β, (∀ i, β i < 2 * d * o i) →
          ‖io (Q.coeff β) - MvPowerSeries.coeff β ((jt w g).coeff α)‖ ≤ ((p : ℝ) ^ R')⁻¹ * ((p : ℝ) ^ L) ^ s := by
        intro β hβ
        have hbx2 : ∀ β : P →₀ ℕ, (∀ i, β i < 2 * d * o i) → β ∈ bx := fun β hβ => by
          rw [hbx, mem_exponentBox₂]
          intro i
          have := hβ i
          have : 2 * d * o i ≤ (2 * d + 1) * o i := Nat.mul_le_mul_right _ (by omega)
          omega
        refine padic_norm_jet_coeff_sub_le io a w (fun i => 2 * d * o i) ((p : ℝ) ^ L) ((p : ℝ) ^ R')⁻¹ (one_le_pow₀ hp1.le)
          (by positivity) ?_ (fun u β _ => (hw u β).2) (fun u β hβ => happrox u β (hbx2 β hβ)) g s hg1 α β hβ
        intro u β _
        rw [hca]
        split_ifs
        · rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, hLz]
          push_cast
          rw [norm_pow, hnp, inv_pow, inv_inv]
          calc (p : ℝ) ^ L * ‖io (y u β : K)‖ ≤ (p : ℝ) ^ L * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
            _ = _ := mul_one _
        · simp
      have hsmallnorm : ∀ β, (∀ i, β i < 2 * d * o i) →
          ‖io ((E.coeff β : 𝓞 K) : K)‖ ≤ ‖io (ϖ : K)‖ ^ (2 * d * r) := by
        intro β hβ
        rw [hEc, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
        have hnLz : ‖((Lz : ℕ) : ℂ_[p])‖ = ((p : ℝ) ^ L)⁻¹ := by
          rw [hLz]; push_cast; rw [norm_pow, hnp, inv_pow]
        rw [hnLz]
        have hq : ‖io (Q.coeff β)‖ ≤ max (((p : ℝ) ^ R')⁻¹ * ((p : ℝ) ^ L) ^ s) ((p : ℝ) ^ (1000 * G ^ 4 * (r + 1)))⁻¹ := by
          have h1 := hpad β hβ
          have h2 := htiny α β hα hβ
          calc ‖io (Q.coeff β)‖ = ‖(io (Q.coeff β) - MvPowerSeries.coeff β ((jt w g).coeff α)) +
                MvPowerSeries.coeff β ((jt w g).coeff α)‖ := by rw [sub_add_cancel]
            _ ≤ max ‖io (Q.coeff β) - MvPowerSeries.coeff β ((jt w g).coeff α)‖
                ‖MvPowerSeries.coeff β ((jt w g).coeff α)‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ _ := max_le_max h1 h2
        have hc1 : c₁ * (r + 1) ≤ R' := by omega
        have hc2 : c₁ * (r + 1) ≤ 1000 * G ^ 4 * (r + 1) := by
          have : c₁ ≤ 1000 * G ^ 4 := by
            have : G ≤ G ^ 4 := by
              calc G = G ^ 1 := (pow_one G).symm
                _ ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
            omega
          exact Nat.mul_le_mul_right _ this
        have hpp : (0 : ℝ) < (p : ℝ) ^ L := hpL
        have key : ((p : ℝ) ^ L)⁻¹ ^ s * ‖io (Q.coeff β)‖ ≤ ((p : ℝ)⁻¹) ^ (c₁ * (r + 1)) := by
          refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
          rw [mul_max_of_nonneg _ _ (by positivity)]
          refine max_le ?_ ?_
          · have e1 : ((p : ℝ) ^ L)⁻¹ ^ s * (((p : ℝ) ^ R')⁻¹ * ((p : ℝ) ^ L) ^ s) = ((p : ℝ)⁻¹) ^ R' := by
              rw [inv_pow, inv_pow]; field_simp
            rw [e1]
            exact pow_le_pow_of_le_one (by positivity) hpi.le hc1
          · calc ((p : ℝ) ^ L)⁻¹ ^ s * ((p : ℝ) ^ (1000 * G ^ 4 * (r + 1)))⁻¹ ≤ 1 * ((p : ℝ) ^ (1000 * G ^ 4 * (r + 1)))⁻¹ := by
                  refine mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) ?_) (by positivity)
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
              _ = ((p : ℝ)⁻¹) ^ (1000 * G ^ 4 * (r + 1)) := by rw [one_mul, inv_pow]
              _ ≤ ((p : ℝ)⁻¹) ^ (c₁ * (r + 1)) := pow_le_pow_of_le_one (by positivity) hpi.le hc2
        have key2 : ((p : ℝ)⁻¹) ^ (c₁ * (r + 1)) ≤ ‖io (ϖ : K)‖ ^ (2 * d * r) := by
          have h3 : e₁ * (2 * d * r) ≤ c₁ * (r + 1) := by
            have : e₁ * (2 * d * r) = (2 * d * e₁) * r := by ring
            rw [this, hc₁]
            exact Nat.mul_le_mul (by omega) (by omega)
          calc ((p : ℝ)⁻¹) ^ (c₁ * (r + 1)) ≤ ((p : ℝ)⁻¹) ^ (e₁ * (2 * d * r)) := pow_le_pow_of_le_one (by positivity) hpi.le h3
            _ = (((p : ℝ)⁻¹) ^ e₁) ^ (2 * d * r) := pow_mul _ _ _
            _ ≤ ‖io (ϖ : K)‖ ^ (2 * d * r) := pow_le_pow_left₀ (by positivity) he₁.le _
        exact key.trans key2
      have hsm : ∀ β : P →₀ ℕ, ∃ F : Polynomial ℤ, (∀ i, β i < 2 * d * o i) → F.natDegree ≤ C₀ ∧
          (∀ i, |F.coeff i| ≤ 2 ^ (Sz + C₀ * (2 * d * r) + C₀)) ∧
          ((E.coeff β : 𝓞 K) : K) * (e : K) = (ϖ : K) ^ (2 * d * r) * Polynomial.aeval (θ : K) F := by
        intro β
        by_cases hβ : ∀ i, β i < 2 * d * o i
        · obtain ⟨-, z, hz, hzH'⟩ := hdiv Sz (2 * d * r) (E.coeff β) (hzH β) (hsmallnorm β hβ)
          obtain ⟨F, hFd, hFc, hFe⟩ := hrep _ z hzH'
          refine ⟨F, fun _ => ⟨hFd, hFc, ?_⟩⟩
          rw [hz, ← hθ, ← hFe]
          push_cast
          ring
        · exact ⟨0, fun h => absurd h hβ⟩
      choose Fs hFs using hsm
      have hbg : ∀ β : P →₀ ℕ, ∃ F : Polynomial ℤ, F.natDegree ≤ C₀ ∧ (∀ i, |F.coeff i| ≤ 2 ^ (Sz + C₀)) ∧
          (e : K) * ((E.coeff β : 𝓞 K) : K) = Polynomial.aeval (θ : K) F := by
        intro β
        obtain ⟨F, hFd, hFc, hFe⟩ := hrep _ (E.coeff β) (hzH β)
        exact ⟨F, hFd, hFc, by rw [← hθ, ← hFe]; push_cast; ring⟩
      choose Fb hFbd hFbc hFbe using hbg
      have hN : (((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K) : K) =
          (e : K) ^ (2 * d) * (p : K) ^ L * ((e : K) * (Lz : K) ^ s) := by
        rw [hLz]; push_cast; ring
      have hspl := eq_sum_add_sum_X_pow_mul_dividingVariable Q (fun i => 2 * d * o i) ((((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K) : K))
        ((((e : 𝓞 K) * ϖ ^ r : 𝓞 K) : K) ^ (2 * d))
        (fun β => (((p ^ L : ℕ) : ℤ) : K) * Polynomial.aeval (θ : K) (Fs β))
        (fun β => (((e ^ (2 * d) * p ^ L : ℕ) : ℤ) : K) * Polynomial.aeval (θ : K) (Fb β))
        (fun β _ hβ => by
          obtain ⟨-, -, h3⟩ := hFs β hβ
          rw [hEc] at h3
          rw [hN]
          push_cast
          linear_combination ((e : K) ^ (2 * d) * (p : K) ^ L) * h3)
        (fun β _ => by
          have h3 := hFbe β
          rw [hEc] at h3
          rw [hN]
          push_cast
          linear_combination ((e : K) ^ (2 * d) * (p : K) ^ L) * h3)
      have hW : ∀ u, weightedMonomialCount (a u) + 1 ≤ (2 : ℝ) ^ (2 * K₁ + 1) := by
        intro u
        have hsub : (a u).support ⊆ bx := by
          intro β hβ
          rw [mem_support_iff, hca] at hβ
          by_contra hc
          exact hβ (if_neg hc)
        have h1 : weightedMonomialCount (a u) ≤ (bx.card : ℝ) * 2 ^ K₁ := by
          unfold weightedMonomialCount
          calc ∑ β ∈ (a u).support, (2 : ℝ) ^ β.degree ≤ ∑ β ∈ bx, (2 : ℝ) ^ β.degree :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ _β ∈ bx, (2 : ℝ) ^ K₁ := Finset.sum_le_sum fun β hβ =>
                pow_le_pow_right₀ one_le_two (hdegbx β hβ)
            _ = (bx.card : ℝ) * 2 ^ K₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : (bx.card : ℝ) ≤ 2 ^ K₁ := by exact_mod_cast hcard
        have h3 : (1 : ℝ) ≤ 2 ^ K₁ * 2 ^ K₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
        have h4 : (bx.card : ℝ) * 2 ^ K₁ ≤ 2 ^ K₁ * 2 ^ K₁ := mul_le_mul_of_nonneg_right h2 (by positivity)
        calc weightedMonomialCount (a u) + 1 ≤ 2 ^ K₁ * 2 ^ K₁ + 1 := by linarith
          _ ≤ 2 ^ K₁ * 2 ^ K₁ * 2 := by linarith
          _ = 2 ^ (2 * K₁ + 1) := by rw [pow_succ, two_mul, pow_add]
      obtain ⟨Dq, hDq⟩ : ∃ Dq, Dq = s * (nV + 1) + s * (2 * K₁ + 1) := ⟨_, rfl⟩
      have hwc : weightedMonomialCount Q ≤ (2 : ℝ) ^ Dq := by
        refine (weightedMonomialCount_jet_coeff_le a _ (one_le_pow₀ one_le_two) hW g s hg1 α).trans ?_
        have h1 : (mvPolynomialLength g : ℝ) ≤ 2 ^ (s * (nV + 1)) := by exact_mod_cast mvPolynomialLength_le_two_pow_of_low s g hg
        calc (mvPolynomialLength g : ℝ) * (2 ^ (2 * K₁ + 1)) ^ s ≤ 2 ^ (s * (nV + 1)) * (2 ^ (2 * K₁ + 1)) ^ s := by gcongr
          _ = 2 ^ Dq := by rw [← pow_mul, ← pow_add, hDq, mul_comm (2 * K₁ + 1) s]
      have hcardQ : Q.support.card ≤ 2 ^ Dq := by
        have := (card_support_le_weightedMonomialCount Q).trans hwc
        exact_mod_cast this
      have hdegQ : ∀ β ∈ Q.support, β.degree ≤ Dq := fun β hβ =>
        (pow_le_pow_iff_right₀ one_lt_two).mp ((two_pow_degree_le_weightedMonomialCount Q hβ).trans hwc)
      refine ⟨fun j => j.elim
        (∑ β ∈ Q.support with dividingVariable (fun i => 2 * d * o i) β = none,
          C ((((p ^ L : ℕ) : ℤ) : K) * Polynomial.aeval (θ : K) (Fs β)) * monomial (id β) 1)
        (fun i => ∑ β ∈ Q.support with dividingVariable (fun i => 2 * d * o i) β = some i,
          C ((((e ^ (2 * d) * p ^ L : ℕ) : ℤ) : K) * Polynomial.aeval (θ : K) (Fb β)) *
            monomial (β - Finsupp.single i (2 * d * o i)) 1), ?_, ?_⟩
      · intro j
        rcases j with _ | i
        · refine sized_sum_of_degree_le_of_card_mul_le (θ : K) _ ((p ^ L : ℕ) : ℤ) Fs id (Sz + C₀ * (2 * d * r) + C₀) C₀ Dq _
            (fun β hβ => ?_) (fun β hβ => ?_) (by omega) ?_
          · rw [Finset.mem_filter] at hβ
            exact ⟨(hFs β (lt_of_dividingVariable_eq_none _ β hβ.2)).1, (hFs β (lt_of_dividingVariable_eq_none _ β hβ.2)).2.1⟩
          · rw [Finset.mem_filter] at hβ
            exact hdegQ β hβ.1
          · have h1 := nat_succ_le_two_pow C₀
            have hc : (Q.support.filter fun β => dividingVariable (fun i => 2 * d * o i) β = none).card ≤ 2 ^ Dq :=
              (Finset.card_filter_le _ _).trans hcardQ
            rw [Int.natAbs_natCast]
            calc _ ≤ 2 ^ Dq * (2 ^ (p * L) * (2 ^ C₀ * 2 ^ (Sz + C₀ * (2 * d * r) + C₀))) :=
                  Nat.mul_le_mul hc (Nat.mul_le_mul (pow_le_two_pow_mul₃ p L) (Nat.mul_le_mul_right _ h1))
              _ = 2 ^ (Dq + p * L + (C₀ + (Sz + C₀ * (2 * d * r) + C₀))) := by
                  rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
              _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        · refine sized_sum_of_degree_le_of_card_mul_le (θ : K) _ ((e ^ (2 * d) * p ^ L : ℕ) : ℤ) Fb
            (fun β => β - Finsupp.single i (2 * d * o i)) (Sz + C₀) C₀ Dq _
            (fun β _ => ⟨hFbd β, hFbc β⟩) (fun β hβ => ?_) (by omega) ?_
          · rw [Finset.mem_filter] at hβ
            refine le_trans ?_ (hdegQ β hβ.1)
            rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
            exact Finset.sum_le_sum fun j _ => by simp
          · have h1 := nat_succ_le_two_pow C₀
            have hc : (Q.support.filter fun β => dividingVariable (fun i => 2 * d * o i) β = some i).card ≤ 2 ^ Dq :=
              (Finset.card_filter_le _ _).trans hcardQ
            have hk : e ^ (2 * d) * p ^ L ≤ 2 ^ (2 * d * e + p * L) := by
              calc e ^ (2 * d) * p ^ L ≤ 2 ^ (e * (2 * d)) * 2 ^ (p * L) :=
                    Nat.mul_le_mul (pow_le_two_pow_mul₃ _ _) (pow_le_two_pow_mul₃ _ _)
                _ = 2 ^ (2 * d * e + p * L) := by rw [← pow_add, mul_comm e]
            rw [Int.natAbs_natCast]
            calc _ ≤ 2 ^ Dq * (2 ^ (2 * d * e + p * L) * (2 ^ C₀ * 2 ^ (Sz + C₀))) :=
                  Nat.mul_le_mul hc (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ h1))
              _ = 2 ^ (Dq + (2 * d * e + p * L) + (C₀ + (Sz + C₀))) := by
                  rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
              _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [hspl, Fintype.sum_option]
        simp only [Option.elim, id]
        congr 1
        · rw [map_pow]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul, mul_comm (o i) (2 * d)]

end MumfordTateTateForms.LU.S
