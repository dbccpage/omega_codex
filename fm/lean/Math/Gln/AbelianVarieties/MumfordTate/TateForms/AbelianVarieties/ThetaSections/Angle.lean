import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.StrictCauchySchwarz

open Complex Matrix Filter Topology
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem quasiperiodic_twist_and_thetaCoordinate (hF : Facts g) {Ω : Mat ℂ g} (h : Sieg Ω) (τ) : AuxiliaryFunctionProperty (tw τ Ω) ∧ AuxiliaryFunctionProperty (X0 Ω) := by
  refine ⟨fun β l => ?_, quasiperiodic_thetaCoordinate hF h⟩
  show tr (zr (8 • l)) (ee (((τ β).2 : ℕ) / 32) • X0 Ω (τ β).1) = ee (((τ β).2 : ℕ) / 32) • X0 Ω (τ β).1
  rw [theta_translate_smul, quasiperiodic_thetaCoordinate hF h]

theorem exists_tw (hF : Facts g) (U : Mat ℤ (g + g)) (h : Fin (g + g) → ℤ) : ∃ τ, ∀ Ω, Sieg Ω → ∀ β,
    tr (rr 4 (U *ᵥ fun i => ((β i : ℕ) : ℤ))) (tr (rr 2 h) (thetaConstantWithChar Ω)) = tw τ Ω β := by
  have key : ∀ β : CharacteristicVector₂ (g + g), ∃ pr : CharacteristicVector₂ (g + g) × Fin 32, ∀ Ω, Sieg Ω →
      tr (rr 4 (U *ᵥ fun i => ((β i : ℕ) : ℤ))) (tr (rr 2 h) (thetaConstantWithChar Ω)) =
        ee (((pr.2 : ℕ) : ℝ) / 32) • X0 Ω pr.1 := by
    intro β
    obtain ⟨v, hv⟩ : ∃ v : Fin (g + g) → ℤ, v = U *ᵥ fun i => ((β i : ℕ) : ℤ) := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin (g + g) → ℤ, m = fun i => v i + 2 * h i := ⟨_, rfl⟩
    have hb : ∀ i, (m i % 4).toNat < 4 := by
      intro i
      have h0 : 0 ≤ m i % 4 := Int.emod_nonneg _ (by norm_num)
      have h1 : m i % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    let b2 : CharacteristicVector₂ (g + g) := fun i => ⟨(m i % 4).toNat, hb i⟩
    let q : Fin (g + g) → ℤ := fun i => m i / 4
    have hsplit : rr 4 v + rr 2 h = ch b2 + zr q := by
      funext i
      have h0 : 0 ≤ m i % 4 := Int.emod_nonneg _ (by norm_num)
      have h2 : (((m i % 4).toNat : ℕ) : ℤ) = m i % 4 := Int.toNat_of_nonneg h0
      have h3 : (((m i % 4).toNat : ℕ) : ℝ) = ((m i % 4 : ℤ) : ℝ) := by exact_mod_cast h2
      have h4 : ((m i : ℤ) : ℝ) = ((m i % 4 : ℤ) : ℝ) + 4 * ((m i / 4 : ℤ) : ℝ) := by
        exact_mod_cast (Int.emod_add_mul_ediv (m i) 4).symm
      have h5 : ((m i : ℤ) : ℝ) = (v i : ℝ) + 2 * (h i : ℝ) := by rw [hm]; push_cast; ring
      simp only [rr, ch, zr, Pi.add_apply, b2, q, Fin.val_mk]
      rw [h3]; push_cast
      linarith
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = fs q ⬝ᵥ sn q := ⟨_, rfl⟩
    let b2z : Fin (g + g) → ℤ := fun i => ((b2 i : ℕ) : ℤ)
    have hE1 : RealAlternatingForm (rr 2 h) (rr 4 v) = ((fs h ⬝ᵥ sn v - sn h ⬝ᵥ fs v : ℤ) : ℝ) / (((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) :=
      symplecticForm_intCast_div h v _ _
    have hE2 : RealAlternatingForm (zr q) (ch b2) = ((fs q ⬝ᵥ sn b2z - sn q ⬝ᵥ fs b2z : ℤ) : ℝ) / ((1 : ℝ) * 4) := by
      rw [← symplecticForm_intCast_div]; congr 1
      funext i; simp [zr]
    obtain ⟨j, hj⟩ := exists_expTwoPiI_div_thirtyTwo_eq (2 * (fs h ⬝ᵥ sn v - sn h ⬝ᵥ fs v) -
      4 * (fs q ⬝ᵥ sn b2z - sn q ⬝ᵥ fs b2z) + 16 * e)
    refine ⟨(b2, j), fun Ω hΩ => ?_⟩
    have hper : tr (zr q) (thetaConstantWithChar Ω) = (-1 : ℂ) ^ e • thetaConstantWithChar Ω := by rw [hF.per Ω hΩ, he]
    have h6 := tr_tr (ch b2) (zr q) (thetaConstantWithChar Ω)
    rw [hper, theta_translate_smul] at h6
    have h7 : tr (ch b2 + zr q) (thetaConstantWithChar Ω) = ee (-(RealAlternatingForm (zr q) (ch b2) / 2)) • (-1 : ℂ) ^ e • X0 Ω b2 := by
      show _ = ee (-(RealAlternatingForm (zr q) (ch b2) / 2)) • (-1 : ℂ) ^ e • tr (ch b2) (thetaConstantWithChar Ω)
      rw [h6, smul_smul, ← expTwoPiI_add_eq_mul, neg_add_cancel, expTwoPiI_zero_eq_one, one_smul]
    rw [← hv, tr_tr, hsplit, h7, smul_smul, smul_smul]
    simp only
    congr 1
    rw [← hj, neg_one_zpow_eq_exp_half, ← expTwoPiI_add_eq_mul, ← expTwoPiI_add_eq_mul, hE1, hE2]
    congr 1
    push_cast; ring
  choose τ hτ using key
  exact ⟨τ, fun Ω hΩ β => hτ β Ω hΩ⟩


theorem exists_angle (hF : Facts g) {Ω₀ : Mat ℂ g} (h : Sieg Ω₀) {p : ℕ} (hp : p ≠ 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ Ω Ω', Sieg Ω → Sieg Ω' → nm (Ω - Ω₀) ≤ ε → nm (Ω' - Ω₀) ≤ ε →
      Angle p c (X0 Ω) (X0 Ω') := by
  obtain ⟨H, hH1, hreg⟩ := Sieg.exists_reg h
  have hH : 0 ≤ H := by linarith
  have hV : ∀ y₀, ContinuousAt (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => thetaCoordinateVector q.1 q.2) (Ω₀, y₀) :=
    fun y₀ => continuousAt_pi.2 fun β => continuousAt_thetaCoordinate hH hreg β y₀
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  let C : Set (Fin (g + g) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 8)
  have hCc : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  let D : Set (Fin (g + g) → ℝ) :=
    Set.range (fun r : Fin (g + g) → Fin (8 * p) => fun i => ((r i : ℕ) : ℝ) / p) ∩ {d | ¬ ∃ l, d = zr l}
  have hDc : IsCompact D := ((Set.finite_range _).subset Set.inter_subset_left).isCompact
  have hKc : IsCompact (C ×ˢ D) := hCc.prod hDc
  let Gf : Mat ℂ g × Mat ℂ g → (Fin (g + g) → ℝ) × (Fin (g + g) → ℝ) → ℝ := fun z y =>
    characteristicNormSqSum (thetaCoordinateVector z.1 y.1) * characteristicNormSqSum (thetaCoordinateVector z.2 (y.1 + y.2))
  let Ff : Mat ℂ g × Mat ℂ g → (Fin (g + g) → ℝ) × (Fin (g + g) → ℝ) → ℝ := fun z y =>
    ‖characteristicInnerProduct (thetaCoordinateVector z.1 y.1) (thetaCoordinateVector z.2 (y.1 + y.2))‖ ^ 2
  have hG0 : ∀ y, 0 < Gf (Ω₀, Ω₀) y := fun y => mul_pos (thetaCoordinateVector_normSq_pos hF h _) (thetaCoordinateVector_normSq_pos hF h _)
  have hGc : ∀ y, ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
      Gf q.1 q.2) ((Ω₀, Ω₀), y) ∧
      ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
      Ff q.1 q.2) ((Ω₀, Ω₀), y) := by
    intro y
    have hu : ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
        thetaCoordinateVector q.1.1 q.2.1) ((Ω₀, Ω₀), y) := by
      have hf : ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
          (q.1.1, q.2.1)) ((Ω₀, Ω₀), y) := by fun_prop
      have := (hV y.1).comp_of_eq hf rfl
      exact this
    have hw : ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
        thetaCoordinateVector q.1.2 (q.2.1 + q.2.2)) ((Ω₀, Ω₀), y) := by
      have hf : ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × ((Fin (g + g) → ℝ) × (Fin (g + g) → ℝ)) =>
          (q.1.2, q.2.1 + q.2.2)) ((Ω₀, Ω₀), y) := by fun_prop
      have := (hV (y.1 + y.2)).comp_of_eq hf rfl
      exact this
    exact ⟨(continuous_characteristicNormSqSum.continuousAt.comp hu).mul (continuous_characteristicNormSqSum.continuousAt.comp hw),
      ((continuous_characteristicInnerProduct.continuousAt.comp (hu.prodMk hw)).norm).pow 2⟩
  obtain ⟨c₁, hc₁, ev₁⟩ := uniformity_of_continuousAt_prod (z₀ := ((Ω₀, Ω₀) : Mat ℂ g × Mat ℂ g)) hCc
    (F := fun z x => characteristicNormSqSum (thetaCoordinateVector z.1 x))
    (fun x _ => by
      have hf : ContinuousAt (fun q : (Mat ℂ g × Mat ℂ g) × (Fin (g + g) → ℝ) => (q.1.1, q.2))
          ((Ω₀, Ω₀), x) := by fun_prop
      have := (hV x).comp_of_eq hf rfl
      have h2 := continuous_characteristicNormSqSum.continuousAt.comp this
      exact h2)
    (fun x _ => thetaCoordinateVector_normSq_pos hF h x)
  obtain ⟨c₃, hc₃, ev₃⟩ := uniformity_of_continuousAt_prod (z₀ := ((Ω₀, Ω₀) : Mat ℂ g × Mat ℂ g)) hKc (F := Gf)
    (fun y _ => (hGc y).1) (fun y _ => hG0 y)
  obtain ⟨c₂, hc₂, ev₂⟩ := uniformity_of_continuousAt_prod (z₀ := ((Ω₀, Ω₀) : Mat ℂ g × Mat ℂ g)) hKc
    (F := fun z y => (Gf z y - Ff z y) / Gf z y)
    (fun y _ => ((hGc y).1.sub (hGc y).2).div (hGc y).1 (hG0 y).ne')
    (fun y hy => div_pos (sub_pos.2 (theta_strict_cauchy_schwarz hF h y.1 y.2 hy.2.2)) (hG0 y))
  have evA := ev₁.and (ev₃.and ev₂)
  obtain ⟨ε, hε, hball⟩ := exists_radius_of_eventually_matrix_pair (Ω₀ := Ω₀) (P := fun Ω Ω' =>
    (∀ y ∈ C, c₁ < characteristicNormSqSum (thetaCoordinateVector Ω y)) ∧ (∀ y ∈ C ×ˢ D, c₃ < Gf (Ω, Ω') y) ∧
      ∀ y ∈ C ×ˢ D, c₂ < (Gf (Ω, Ω') y - Ff (Ω, Ω') y) / Gf (Ω, Ω') y) evA
  refine ⟨ε, min c₁ c₂, hε, lt_min hc₁ hc₂, fun Ω Ω' hΩ hΩ' h1 h2 => ?_⟩
  obtain ⟨P1, P3, P2⟩ := hball Ω Ω' h1 h2
  constructor
  · intro x
    obtain ⟨a, ha⟩ := exists_eight_translate_mem_cube x
    obtain ⟨u, hu, hxu⟩ := theta_coordinates_shift_unimodular hF hΩ x a
    rw [theta_normSq_sum_eq_of_unimodular hu hxu]
    exact (min_le_left _ _).trans (P1 _ ha).le
  · rintro x x' ⟨l, hl⟩ hnot
    obtain ⟨a, ha⟩ := exists_eight_translate_mem_cube x
    have h8p : (0 : ℤ) < ((8 * p : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 8 * p)
    let m : Fin (g + g) → ℤ := fun i => - l i
    let s : Fin (g + g) → ℤ := fun i => m i / ((8 * p : ℕ) : ℤ)
    have hb : ∀ i, (m i % ((8 * p : ℕ) : ℤ)).toNat < 8 * p := by
      intro i
      have h0 := Int.emod_nonneg (m i) h8p.ne'
      have h1 := Int.emod_lt_of_pos (m i) h8p
      omega
    let r : Fin (g + g) → Fin (8 * p) := fun i => ⟨(m i % ((8 * p : ℕ) : ℤ)).toNat, hb i⟩
    let e : Fin (g + g) → ℝ := fun i => ((r i : ℕ) : ℝ) / p
    have hcl : x' + zr (8 • (a - s)) = (x + zr (8 • a)) + e := by
      funext i
      have h1 := congrFun hl i
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.sub_apply, zr] at h1
      have h0 := Int.emod_nonneg (m i) h8p.ne'
      have h2 : (((m i % ((8 * p : ℕ) : ℤ)).toNat : ℕ) : ℤ) = m i % ((8 * p : ℕ) : ℤ) :=
        Int.toNat_of_nonneg h0
      have h3 : (((m i % ((8 * p : ℕ) : ℤ)).toNat : ℕ) : ℝ) = ((m i % ((8 * p : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast h2
      have h4 : ((m i : ℤ) : ℝ) = ((m i % ((8 * p : ℕ) : ℤ) : ℤ) : ℝ) + 8 * (p : ℝ) * ((s i : ℤ) : ℝ) := by
        have h5 : ((m i : ℤ) : ℝ) = ((m i % ((8 * p : ℕ) : ℤ) : ℤ) : ℝ) +
            ((((8 * p : ℕ) : ℤ)) : ℝ) * ((m i / ((8 * p : ℕ) : ℤ) : ℤ) : ℝ) := by
          rw [← Int.cast_mul, ← Int.cast_add, Int.emod_add_mul_ediv]
        rw [h5]; simp only [s]; push_cast; ring
      have h6 : ((m i : ℤ) : ℝ) = - (l i : ℝ) := by simp [m]
      have h7 : x' i = x i + ((m i : ℤ) : ℝ) / p := by
        rw [h6, ← h1]; field_simp; ring
      simp only [Pi.add_apply, intCast_eight_smul_apply, Pi.sub_apply, e, r, Fin.val_mk]
      rw [h3, h7, h4]
      push_cast
      field_simp
      ring
    have heD : e ∈ D := by
      refine ⟨⟨r, rfl⟩, ?_⟩
      rintro ⟨l', hl'⟩
      apply hnot
      refine ⟨-(8 • s) - l', ?_⟩
      funext i
      have h10 := congrFun hcl i
      have h9 := congrFun hl' i
      simp only [Pi.add_apply, intCast_eight_smul_apply, Pi.sub_apply] at h10
      simp only [zr] at h9
      have h11 : ((-(8 • s) - l') i : ℤ) = -(8 * s i) - l' i := by
        show -(8 • s i) - l' i = _; rw [nsmul_eq_mul]; push_cast; ring
      show x i - x' i = (((-(8 • s) - l') i : ℤ) : ℝ)
      rw [h11]; push_cast at h10 ⊢
      linarith
    obtain ⟨u, hu, hxu⟩ := theta_coordinates_shift_unimodular hF hΩ x a
    obtain ⟨v, hv, hxv⟩ := theta_coordinates_shift_unimodular hF hΩ' x' (a - s)
    rw [hcl] at hxv
    rw [theta_inner_norm_eq_of_unimodular hu hv hxu hxv, theta_normSq_sum_eq_of_unimodular hu hxu, theta_normSq_sum_eq_of_unimodular hv hxv]
    have hyK : ((x + zr (8 • a)), e) ∈ C ×ˢ D := ⟨ha, heD⟩
    have hG := P3 _ hyK
    have hR := P2 _ hyK
    have hGp : 0 < Gf (Ω, Ω') ((x + zr (8 • a)), e) := hc₃.trans hG
    rw [lt_div_iff₀ hGp] at hR
    have hmin : min c₁ c₂ ≤ c₂ := min_le_right _ _
    have key : Ff (Ω, Ω') ((x + zr (8 • a)), e) ≤ (1 - min c₁ c₂) * Gf (Ω, Ω') ((x + zr (8 • a)), e) := by
      nlinarith
    exact key

end MumfordTateTateForms
