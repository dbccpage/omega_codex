import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.SmallValue
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.RankSystem
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem circleExp_intCast₂ (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have : (2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem thetaTranslate_smul (b : Fin (g + g) → ℝ) (c : ℂ) (F : (Fin (g + g) → ℝ) → ℂ) :
    tr b (c • F) = c • tr b F := by
  funext x
  simp only [tr, Pi.smul_apply, smul_eq_mul]
  ring

theorem thetaTranslate_add_eight_smul (hF : Facts g) {Ω : Mat ℂ g} (hΩ : Sieg Ω) (β : CharacteristicVector₂ (g + g)) (l : Fin (g + g) → ℤ) :
    tr (ch β + zr (8 • l)) (thetaConstantWithChar Ω) = tr (ch β) (thetaConstantWithChar Ω) := by
  have hq := (quasiperiodic_twist_and_thetaCoordinate hF hΩ (fun b => (b, 0))).2 β l
  simp only [X0] at hq
  rw [tr_tr] at hq
  have hk : RealAlternatingForm (ch β) (zr (8 • l)) / 2 = ((∑ i : Fin g, ((β (Fin.castAdd g i) : ℕ) : ℤ) * l (Fin.natAdd g i)
      - ∑ i : Fin g, ((β (Fin.natAdd g i) : ℕ) : ℤ) * l (Fin.castAdd g i) : ℤ) : ℝ) := by
    rw [realSymplecticForm_eq_dotProduct_sub]
    simp only [fs, sn, ch, zr, dotProduct, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hk, circleExp_intCast₂, one_smul, add_comm (zr (8 • l)) (ch β)] at hq
  exact hq

theorem Pt.conj_X0 (hF : Facts g) (P : Pt g) (γ : ℂ ≃ₐ[P.K] ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∃ U : Mat ℤ (g + g), U.map (Int.cast : ℤ → ZMod N) = P.X.r N γ ∧ ∀ β m,
      γ ((P.c • X0 (per (cx P.k))) β (rr N m)) = (P.c • X0 (per (cx P.k))) β (rr N (U *ᵥ m)) := by
  have h4 : 4 * N ≠ 0 := by omega
  obtain ⟨U, χ, hC, h32, hr, -⟩ := P.law γ (4 * N) h4
  have hΩ : Sieg (per (cx P.k)) := InU.sieg ⟨P.k, P.sp, Sim.refl _⟩
  refine ⟨U, ?_, ?_⟩
  · rw [← P.X.rep_castHom_compatible (dvd_mul_left N 4) h4 γ, ← hr, Matrix.map_map]
    congr 1
    funext z
    simp
  · intro β m
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    let β' : Fin (g + g) → ℤ := fun i => ((β i : ℕ) : ℤ)
    have hT := hC.tr h4 ((N : ℤ) • β')
    have h1 := hT.1 ((4 : ℤ) • m)
    have hb : rr (4 * N) ((N : ℤ) • β') = ch β := by
      funext i
      simp only [rr, ch, Pi.smul_apply, smul_eq_mul, β']
      push_cast
      field_simp
    have hm : ∀ m' : Fin (g + g) → ℤ, rr (4 * N) ((4 : ℤ) • m') = rr N m' := by
      intro m'
      funext i
      simp only [rr, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    have hdvd : ∀ i, (32 : ℤ) ∣ ((U - 1) *ᵥ β') i := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (h32 i j) _
    choose vv hvv using hdvd
    have hUb : rr (4 * N) (U *ᵥ ((N : ℤ) • β')) = ch β + zr (8 • vv) := by
      clear hC hr h32 hΩ hF h1 hT hb hm
      funext i
      have hi : (U *ᵥ β') i = β' i + 32 * vv i := by
        have h5 := hvv i
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h5
        linarith
      rw [Matrix.mulVec_smul]
      simp only [rr, ch, zr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hi]
      simp only [β']
      push_cast
      field_simp
      simp only [nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat]
      ring
    rw [hb, hm, hUb, Matrix.mulVec_smul, hm, thetaTranslate_smul, thetaTranslate_smul, thetaTranslate_add_eight_smul hF hΩ] at h1
    simpa [X0] using h1

theorem tensorAction_smul {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (a : S)
    (w : (J → Fin n) → S) (T : Matrix (Fin n) (Fin n) S) : ev (a • w) T = a • ev w T := by
  funext I
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem galoisRep_isUnit_character {K : IntermediateField ℚ ℂ} (X : GalRep K n) (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) :
    IsUnit (X.χ N γ) :=
  (Group.isUnit γ).map (X.χ N)

theorem entrySumNorm_one : nm (1 : Mat ℝ n) = n := by
  unfold nm
  simp [one_apply, apply_ite]

theorem eventually_mul_three_pow_lt_exp_sq (K₀ : ℝ) (hK : 0 ≤ K₀) (Mc : ℕ) : ∃ ν₂ : ℕ, ∀ ν : ℕ, ν₂ ≤ ν →
    K₀ * (ν : ℝ) ^ 12 * 3 ^ (ν * Mc) < Real.exp ((ν : ℝ) ^ 2) := by
  refine ⟨2 * Mc + 1 + ⌈(Nat.factorial 13 : ℝ) * K₀⌉₊ + 1, fun ν hν => ?_⟩
  have hν1 : (2 * Mc + 1 : ℝ) ≤ ν := by exact_mod_cast (show 2 * Mc + 1 ≤ ν by omega)
  have hceil : (Nat.factorial 13 : ℝ) * K₀ < ν := by
    have h1 := Nat.le_ceil ((Nat.factorial 13 : ℝ) * K₀)
    have h2 : ((⌈(Nat.factorial 13 : ℝ) * K₀⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by
      exact_mod_cast (show ⌈(Nat.factorial 13 : ℝ) * K₀⌉₊ + 1 ≤ ν by omega)
    push_cast at h2
    linarith
  have hνpos : (0 : ℝ) < ν := by linarith
  have h3 : (3 : ℝ) ^ (ν * Mc) ≤ Real.exp (2 * ((ν * Mc : ℕ) : ℝ)) := by
    rw [mul_comm (2 : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 2; linarith) _
  have h4 : K₀ * (ν : ℝ) ^ 12 < Real.exp ν := by
    have h5 := Real.pow_div_factorial_le_exp _ hνpos.le 13
    have hp : (0 : ℝ) < (ν : ℝ) ^ 12 := by positivity
    have h6 : K₀ * (ν : ℝ) ^ 12 < (ν : ℝ) ^ 13 / (Nat.factorial 13) := by
      rw [lt_div_iff₀ (by positivity)]
      have h7 := mul_lt_mul_of_pos_right hceil hp
      have h8 : (ν : ℝ) ^ 13 = ν * ν ^ 12 := by ring
      rw [h8]
      linarith
    linarith
  have h7 : Real.exp ν * Real.exp (2 * ((ν * Mc : ℕ) : ℝ)) ≤ Real.exp ((ν : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hν1 hνpos.le]
  calc K₀ * (ν : ℝ) ^ 12 * 3 ^ (ν * Mc) ≤ K₀ * (ν : ℝ) ^ 12 * Real.exp (2 * ((ν * Mc : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ < Real.exp ν * Real.exp (2 * ((ν * Mc : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
    _ ≤ _ := h7

theorem small_theta_value_at_torsion_point (P : Pt g) {N : ℕ} (hN : N ≠ 0) (β : CharacteristicVector₂ (g + g)) (m : Fin (g + g) → ℤ) :
    IsSmallAlgebraicInteger (Real.exp (max 1 P.H)) ((P.c • X0 (per (cx P.k))) β (rr N m)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h4 : 4 * N ≠ 0 := by omega
  have hpt : rr N m + ch β = rr (4 * N) (fun i => 4 * m i + (N : ℤ) * ((β i : ℕ) : ℤ)) := by
    funext i
    simp only [rr, ch, Pi.add_apply]
    push_cast
    field_simp
  have hs := P.size (4 * N) (fun i => 4 * m i + (N : ℤ) * ((β i : ℕ) : ℤ)) h4
  rw [← hpt] at hs
  obtain ⟨q, hq⟩ : ∃ q : ℚ, RealAlternatingForm (ch β) (rr N m) / 2 = (q : ℝ) :=
    ⟨(∑ i : Fin g, (((β (Fin.castAdd g i) : ℕ) : ℚ) / 4) * ((m (Fin.natAdd g i) : ℚ) / N)
      - ∑ i : Fin g, (((β (Fin.natAdd g i) : ℕ) : ℚ) / 4) * ((m (Fin.castAdd g i) : ℚ) / N)) / 2, by
      rw [realSymplecticForm_eq_dotProduct_sub]
      simp only [fs, sn, ch, rr, dotProduct]
      push_cast
      first | rfl | ring⟩
  have heq : (P.c • X0 (per (cx P.k))) β (rr N m)
      = ee (q : ℝ) * (P.c * thetaConstantWithChar (per (cx P.k)) (rr N m + ch β)) := by
    simp only [Pi.smul_apply, X0, tr, smul_eq_mul, hq]
    ring
  rw [heq]
  refine ((sm_ee q).mul hs).mono ?_
  rw [one_mul]
  have h1 := Real.add_one_le_exp (max 1 P.H)
  have h2 := le_max_right 1 P.H
  linarith

theorem transport (hF : Facts g) (hg : 0 < g) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ r₀ > (0 : ℝ), ∀ (P P' : Pt g) (j : ℕ) (W : Submodule ℚ (Ten ℚ J (g + g))), TateAll P.X j W →
      Step (bc ℝ W) r₀ P.k P'.k → ∀ w : Ten ℤ J (g + g), (fun i => (w i : ℚ)) ∈ W →
        TateAt P'.X 3 j w := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨r₀, hr₀, core⟩ := core_small hF hg J
  refine ⟨r₀, hr₀, fun P P' j W hW hS w hw => ?_⟩
  by_contra hn
  haveI := P'.fin
  obtain ⟨P₁, hk, hA⟩ := P.exists_allFix hW
  obtain ⟨C, hC⟩ := core P₁ j W hA Unit 3 1
  obtain ⟨ν₁, h₁⟩ := exists_long_orbit P'.cont hn C
  have hΩ : Sieg (per (cx P'.k)) := InU.sieg ⟨P'.k, P'.sp, Sim.refl _⟩
  obtain ⟨ε, c, hε, hc, hang⟩ := exists_angle hF hΩ (p := 3) (by norm_num)
  have hz : nm (per (cx P'.k) - per (cx P'.k)) ≤ ε := by
    rw [sub_self, eq_zero_of_nm_eq_zero.2 rfl]; exact hε.le
  have ang := hang _ _ hΩ hΩ hz hz
  obtain ⟨ν₂, h₂⟩ := exists_sys (J := J) (T := Unit) (p := 3) hg (by norm_num) hc
  obtain ⟨B, hB0, hB⟩ := Sys.auxiliaryFunction_bound₂ (J := J) (T := Unit) g 3
  set L := max 1 P'.H with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  set f : ℕ := Module.finrank ℚ P'.K with hf
  set Mc := Fintype.card (J → Fin (g + g)) with hMc
  obtain ⟨ν₃, h₃⟩ := eventually_mul_three_pow_lt_exp_sq (‖P'.c‖ * (5 * ((g + g : ℕ) : ℝ)) + B * L * f) (by positivity) Mc
  obtain ⟨ν, a0, a1, a2, a3, a4, a5, a6⟩ : ∃ ν : ℕ, C ≤ ν ∧ ν₁ ≤ ν ∧ ν₂ ≤ ν ∧ ν₃ ≤ ν ∧ g + g ≤ ν ∧
      1 ≤ ν ∧ ∑ i, (w i).natAbs ≤ ν :=
    ⟨C + ν₁ + ν₂ + ν₃ + (g + g) + 1 + ∑ i, (w i).natAbs, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
  have hN : 3 ^ ν ≠ 0 := by positivity
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast a5
  obtain ⟨γ, ψ, hinj, hψ⟩ := h₁ ν a1
  set ψ₀ : Unit → Ten (ZMod (3 ^ ν)) J (g + g) := md (3 ^ ν) fun _ => w with hψ₀
  have car : ∀ (δ : ℂ ≃ₐ[P'.K] ℂ) (φ : Ten (ZMod (3 ^ ν)) J (g + g)),
      ev φ (P'.X.r (3 ^ ν) δ) = P'.X.χ (3 ^ ν) δ ^ j • (fun s => (w s : ZMod (3 ^ ν))) →
      Carries j ψ₀ (fun _ => φ) (P'.X.r (3 ^ ν) δ) := fun δ φ h =>
    ⟨_, galoisRep_isUnit_character _ _ _, P'.similitude hN δ, fun _ => h⟩
  obtain ⟨S, hOk, hlow⟩ := h₂ ν a2 (ν ^ C) j (fun _ => X0 (per (cx P'.k))) ψ₀ (fun i _ => ψ i)
    (fun _ _ => ang) (fun a b h => hinj (congrFun h ())) (fun i => ⟨_, car _ _ (hψ i)⟩)
  obtain ⟨e, he0, he1, hsm⟩ := hC ν a0 S ψ₀ hOk
  have hq1 : qr (1 : Mat ℚ (g + g)) = 1 := Matrix.map_one _ (by simp) (by simp)
  have hR0 : Reach (bc ℝ W) r₀ 0 P.k P.k := ⟨fun _ => P.k, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  have hR : Reach (bc ℝ W) r₀ ν P₁.k P'.k := by
    rw [hk]; exact (hR0.snoc hS).mono P.sp hr₀.le (by omega)
  have small := hsm P'.k 1 1 (fun _ i => (w i : ℚ)) (fun _ => w) hR isSymplectic_one
    ⟨one_ne_zero, 1, by rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ (by simp) (by simp)⟩
    (by simpa using a5)
    (by
      rw [hq1, entrySumNorm_one]
      have h1 : ((g + g : ℕ) : ℝ) ≤ ν := by exact_mod_cast a4
      have := Real.add_one_le_exp (ν : ℝ)
      linarith)
    (fun _ => hw)
    (fun _ i => by
      have h1 : (w i).natAbs ≤ ν :=
        (Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans a6
      have h2 : (((w i).natAbs : ℕ) : ℝ) ≤ ν := by exact_mod_cast h1
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      simpa using h2)
    (fun _ => ev_one _)
  rw [hq1, mul_one, ← hψ₀] at small
  have hQP : AuxiliaryFunctionProperty (P'.c • X0 (per (cx P'.k))) := fun β l => by
    rw [Pi.smul_apply, thetaTranslate_smul, (quasiperiodic_twist_and_thetaCoordinate hF hΩ fun b => (b, 0)).2 β l]
  have cj : ∀ (δ : ℂ ≃ₐ[P'.K] ℂ) (φ : Ten (ZMod (3 ^ ν)) J (g + g)),
      ev φ (P'.X.r (3 ^ ν) δ) = P'.X.χ (3 ^ ν) δ ^ j • (fun s => (w s : ZMod (3 ^ ν))) →
      δ (S.fe j ψ₀ e (P'.c • X0 (per (cx P'.k))) ψ₀)
        = S.fe j ψ₀ e (P'.c • X0 (per (cx P'.k))) fun _ => φ := fun δ φ h => by
    obtain ⟨U, hU, hv⟩ := P'.conj_X0 hF δ hN
    exact Sys.auxiliaryFunction_conj (σ := δ.toRingEquiv) hOk (P'.fixes_I hg δ) hQP hv (hU ▸ car δ φ h)
  have hQ1 : (1 : ℝ) ≤ (ν : ℝ) ^ 4 := one_le_pow₀ hν1
  have hSm := (hB ν (ν ^ C) j S ψ₀ ψ₀ e (P'.c • X0 (per (cx P'.k))) _ L hOk hQ1 hL1 he1).2
    fun β m => small_theta_value_at_torsion_point P' hN β m
  have hE : 0 ≤ B * ((ν : ℝ) ^ 4) ^ 3 * L := by positivity
  let Z : Finset ℂ := Finset.univ.image fun φ : Ten (ZMod (3 ^ ν)) J (g + g) =>
    S.fe j ψ₀ e (P'.c • X0 (per (cx P'.k))) fun _ => φ
  have hZ : Z.card ≤ 3 ^ (ν * Mc) := Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, pow_mul])
  have zero : S.fe j ψ₀ e (P'.c • X0 (per (cx P'.k))) ψ₀ = 0 := by
    refine eq_zero_of_orbit (K := P'.K) hSm (Real.one_le_exp hE) Z (fun δ => ?_) ?_
    · refine Finset.mem_image.2 ⟨P'.X.χ (3 ^ ν) δ ^ j •
        ev (fun s => (w s : ZMod (3 ^ ν))) (P'.X.r (3 ^ ν) δ⁻¹), Finset.mem_univ _, (cj δ _ ?_).symm⟩
      rw [tensorAction_smul, ev_mul, ← map_mul, inv_mul_cancel, map_one, ev_one]
    · rw [Sys.auxiliaryFunction_smul, norm_mul, norm_pow, ← Real.exp_nat_mul, ← hf]
      have hD : (S.D : ℝ) ≤ (ν : ℝ) ^ 4 := hOk.2.2.2.1
      have h3 : (1 : ℝ) ≤ 3 ^ (ν * Mc) := one_le_pow₀ (by norm_num)
      have hZ' : (Z.card : ℝ) ≤ 3 ^ (ν * Mc) := by exact_mod_cast hZ
      have b1 : ‖P'.c‖ ^ (5 * (g + g) * ν * S.D)
          ≤ Real.exp (((5 * (g + g) * ν * S.D : ℕ) : ℝ) * ‖P'.c‖) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by have := Real.add_one_le_exp ‖P'.c‖; linarith) _
      have b2 : (ν : ℝ) * S.D ≤ (ν : ℝ) ^ 12 * 3 ^ (ν * Mc) :=
        calc (ν : ℝ) * S.D ≤ ν * (ν : ℝ) ^ 4 := by gcongr
          _ = (ν : ℝ) ^ 5 * 1 := by ring
          _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hν1 (by norm_num)) h3 zero_le_one (by positivity)
      have b3 : ((5 * (g + g) * ν * S.D : ℕ) : ℝ) * ‖P'.c‖
          ≤ ‖P'.c‖ * (5 * ((g + g : ℕ) : ℝ)) * ((ν : ℝ) ^ 12 * 3 ^ (ν * Mc)) :=
        calc _ = ‖P'.c‖ * (5 * ((g + g : ℕ) : ℝ)) * ((ν : ℝ) * S.D) := by push_cast; ring
          _ ≤ _ := by gcongr
      have b4 : ((f * Z.card : ℕ) : ℝ) * (B * ((ν : ℝ) ^ 4) ^ 3 * L)
          ≤ B * L * f * (ν : ℝ) ^ 12 * 3 ^ (ν * Mc) :=
        calc _ = B * L * f * (ν : ℝ) ^ 12 * Z.card := by push_cast; ring
          _ ≤ _ := by gcongr
      have b5 := h₃ ν a3
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul b1 small (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he0
  have h5 := cj (γ i) (ψ i) (hψ i)
  rw [zero, map_zero, Sys.auxiliaryFunction_smul] at h5
  have h6 := (mul_eq_zero.1 h5.symm).resolve_left (pow_ne_zero _ P'.c_ne)
  have h7 := hlow e he1 i hi
  rw [h6, norm_zero] at h7
  exact absurd h7 (by norm_num)

end MumfordTateTateForms
