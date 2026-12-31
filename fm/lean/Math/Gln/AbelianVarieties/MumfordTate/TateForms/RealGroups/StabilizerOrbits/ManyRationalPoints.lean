import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.ThickPart
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.Walk
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.Gain
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.VolumeOfClass
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.RationalPointInequality

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem exists_many (hF : Facts g) (hg : 0 < g) {W : Submodule ℚ (Ten ℚ J (g + g))} {T : Type}
    {φ : T → Ten ℚ J (g + g)} (hφ : Submodule.span ℚ (Set.range φ) = W) {k₀ : Mat ℝ (g + g)}
    (hk : IsSymplecticMatrix k₀) (h : ¬ Stable (stabL (bc ℝ W)) k₀) {p : ℕ} (hp : p ≠ 0) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) : ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ m : ℕ, C ≤ m → ∃ (e : ℕ) (B : Finset (Mat ℚ (g + g))),
      e.Coprime p ∧ e ≤ m ^ C ∧ Real.exp (c * m) ≤ B.card ∧
      Set.InjOn (fun β t => ev (φ t) β) (B : Set _) ∧ ∀ β ∈ B, IsSymplecticMatrix β ∧ Den e β ∧
        nm (qr β) ≤ Real.exp (C * m) ∧ ∃ k, Reach (bc ℝ W) r (m + 1) k₀ k ∧
          nm (per (cx (k * qr β)) - I • 1) ≤ ε := by
  classical
  obtain ⟨d, bq, -, hli, hlin, -, -⟩ := exists_rational_basis_stabilizerLie W
  set b : Fin d → Mat ℝ (g + g) := fun i => qr (bq i) with hbdef
  have hsub : SubAlg (lin b) := by
    refine ⟨fun X hX => ?_, fun X hX Y hY => ?_⟩
    · have h1 : X ∈ stabL (bc ℝ W) := by rw [← hlin]; exact hX
      exact h1.1
    · have h1 : X ∈ stabL (bc ℝ W) := by rw [← hlin]; exact hX
      have h2 : Y ∈ stabL (bc ℝ W) := by rw [← hlin]; exact hY
      have h3 := commutator_mem_stabilizerLie h1 h2
      rw [← hlin] at h3; exact h3
  have hn : ¬ ((∀ X ∈ lin b, k₀⁻¹ * (k₀ * X * k₀⁻¹)ᵀ * k₀ ∈ lin b) ∧ Nrm (lin b) (FrameComplexStructure₅ k₀)) := by
    rintro ⟨h1, h2⟩
    apply h
    refine ⟨fun X hX => ?_, fun X hX => ?_⟩
    · rw [← hlin] at hX ⊢; exact h1 X hX
    · rw [← hlin] at hX ⊢; exact h2 X hX
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  obtain ⟨Φ, A, a, hHol, h0, hA, thick⟩ := exists_thick hF hg hk
  obtain ⟨cw, Cw, δ₀, hcw, hδ₀, hwalk⟩ :=
    walk hg hli hlin hk hHol h0 hA (fun r₀ hr₀ => exists_gain hli hsub hk hn hr₀) hr1
  obtain ⟨εv, δv, Cv, hεv, hδv, hCv, hvol⟩ := volume_class hli hlin
  obtain ⟨Cp, hCp⟩ := exists_entryNorm_le_of_period_near g
  obtain ⟨C₁, hC₁⟩ := thick p (min ε (1 / 2)) hp (lt_min hε (by norm_num))
  obtain ⟨δ₁, E₁, hδ₁, hE₁, heb⟩ := exists_chart_mem_stabilizer_near_one hlin hk hr1
  have hK₂ : 0 ≤ nm k₀ * E₁ := mul_nonneg (matrixNorm_nonneg₅ _) hE₁
  set K₂ := nm k₀ * E₁ with hK₂def
  set Cp' := max Cp 1 with hCp'def
  have hCp'1 : 1 ≤ Cp' := le_max_right _ _
  set Ct := max (max 2 Cw) (1 + K₂) with hCtdef
  have hCt2 : 2 ≤ Ct := (le_max_left _ _).trans (le_max_left _ _)
  have hCtw : Cw ≤ Ct := (le_max_right _ _).trans (le_max_left _ _)
  have hCtK : 1 + K₂ ≤ Ct := le_max_right _ _
  set n2 : ℝ := ((g + g : ℕ) : ℝ) with hn2def
  have hn2 : 0 ≤ n2 := by positivity
  set η := εv / (n2 * n2 * Cp' + 1) with hηdef
  have hη : 0 < η := by positivity
  have hηε : n2 * n2 * η * Cp' ≤ εv := by
    have e1 : n2 * n2 * η * Cp' = εv * (n2 * n2 * Cp') / (n2 * n2 * Cp' + 1) := by
      rw [hηdef]; field_simp
    rw [e1, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (mul_nonneg hn2 hn2) (by linarith : (0:ℝ) ≤ Cp')]
  set Kf : ℤ := ⌈Cp' / η⌉ + 1 with hKfdef
  set Fl : Finset (Fin (g + g) → Fin (g + g) → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-Kf) Kf with hFldef
  set δ₂ := min (min δ₀ δv) δ₁ with hδ₂def
  have hδ₂ : 0 < δ₂ := lt_min (lt_min hδ₀ hδv) hδ₁
  obtain ⟨M₀, hM₀⟩ := exists_mul_pow_mul_exp_neg_le_half (16 * (Fl.card : ℝ) * Cv * Real.exp Cw * (2 * (Cv + 1)) ^ d)
    (cw / 2) (by positivity) (2 * C₁ + (4 * C₁ + 1) * d)
  set Cq : ℕ := ⌈1 + K₂ * Cp'⌉₊ with hCqdef
  set C : ℕ := max (max (max M₀ ⌈2 * Ct⌉₊) (⌈1 / δ₂⌉₊ + 1)) (max (max Cq 1) (2 * C₁)) with hCdef
  refine ⟨cw / 2, C, by positivity, fun m hm => ?_⟩
  have hmM₀ : M₀ ≤ m := le_trans (by simp [hCdef]) hm
  have hmCt : ⌈2 * Ct⌉₊ ≤ m := le_trans (by simp [hCdef]) hm
  have hmδ : ⌈1 / δ₂⌉₊ + 1 ≤ m := le_trans (by simp [hCdef]) hm
  have hCq : Cq ≤ C := by simp [hCdef]
  have hC1 : 1 ≤ C := by simp [hCdef]
  have hCC₁ : 2 * C₁ ≤ C := by simp [hCdef]
  have hm1 : 1 ≤ m := by omega
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmCtr : 2 * Ct ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hmCt)
  have hmδr : 1 / δ₂ < m := by
    have h1 : (⌈1 / δ₂⌉₊ : ℝ) < m := by exact_mod_cast (by omega : ⌈1 / δ₂⌉₊ < m)
    exact (Nat.le_ceil _).trans_lt h1
  set δ : ℝ := 1 / (2 * (Cv + 1) * (m : ℝ) ^ (4 * C₁ + 1)) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδm : δ ≤ 1 / m := by
    rw [hδdef]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (m : ℝ) ≤ (m : ℝ) ^ (4 * C₁ + 1) := le_self_pow₀ hm1r (by omega)
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ (4 * C₁ + 1) := by positivity
    nlinarith
  have hδ₂' : δ ≤ δ₂ := by
    refine hδm.trans ?_
    rw [div_lt_iff₀ hδ₂] at hmδr
    rw [div_le_iff₀ (by positivity)]; linarith
  have hδ0 : δ ≤ δ₀ := hδ₂'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδv' : δ ≤ δv := hδ₂'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ δ₁ := hδ₂'.trans (min_le_right _ _)
  obtain ⟨k, hreach, huu, hvolS⟩ := hwalk m δ hδpos hδ0
  have hk' : IsSymplecticMatrix k := hreach.isSymplectic_of_reach hk
  have hnk : nm k ≤ 2 ^ m * nm k₀ := hreach.matrixNorm_le_two_pow_mul_of_reach (min_le_right _ _)
  set S : Set (Fin d → ℝ) := {y | ‖y‖ ≤ δ ∧ Real.exp (-Cw * (m + 1)) ≤ ‖Φ (cx (k * eb b y))‖}
    with hSdef
  set t : ℝ := Ct * (m + 1) with htdef
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hCtm : (m : ℝ) ≤ Ct * m := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ Ct) hm0; linarith
  have ht2 : 2 ≤ t := by rw [htdef]; linarith
  have htm : t ≤ (m : ℝ) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hmCtr hm0
    have h3 : Ct ≤ Ct * m := by
      have := mul_le_mul_of_nonneg_left hm1r (by linarith : (0 : ℝ) ≤ Ct); linarith
    rw [htdef, sq]; linarith
  have hfacts : ∀ y ∈ S, eb b y ∈ stabG (bc ℝ W) ∧ nm (k₀ * eb b y * k₀⁻¹ - 1) ≤ min r 1 ∧
      IsSymplecticMatrix (k * eb b y) ∧ nm (k * eb b y) ≤ 2 ^ m * K₂ := by
    intro y hy
    obtain ⟨hebG, hebn, hebE⟩ := heb y (hy.1.trans hδ1)
    refine ⟨hebG, hebn, hk'.mul (mem_stabilizerGroup_iff.1 hebG).1, ?_⟩
    calc nm (k * eb b y) ≤ nm k * nm (eb b y) := matrixNorm_mul_le₄ _ _
      _ ≤ (2 ^ m * nm k₀) * E₁ := mul_le_mul hnk hebE (matrixNorm_nonneg₅ _) (mul_nonneg (by positivity) (matrixNorm_nonneg₅ _))
      _ = 2 ^ m * K₂ := by rw [hK₂def]; ring
  have hex : ∀ y ∈ S, ∃ (β : Mat ℚ (g + g)) (e : ℕ), IsSymplecticMatrix β ∧ Den e β ∧ e.Coprime p ∧
      (e : ℝ) ≤ t ^ C₁ ∧ nm (per (cx (k * eb b y * qr β)) - I • 1) ≤ min ε (1 / 2) := by
    intro y hy
    obtain ⟨-, -, hky, hnky⟩ := hfacts y hy
    apply hC₁ _ t hky ht2
    · refine hnky.trans ((two_pow_mul_le_exp_add K₂ m).trans (Real.exp_le_exp.2 ?_))
      rw [htdef]; linarith
    · refine le_trans (Real.exp_le_exp.2 ?_) hy.2
      have := mul_le_mul_of_nonneg_right hCtw (by linarith : (0 : ℝ) ≤ m + 1)
      rw [htdef]; linarith
  choose! β e hβ using hex
  have hqrSp : ∀ β' : Mat ℚ (g + g), IsSymplecticMatrix β' → IsSymplecticMatrix (qr β') := fun β' h' => h'.map (Rat.castHom ℝ)
  have hqrmap : ∀ X : Mat ℚ (g + g), qr X = X.map (algebraMap ℚ ℝ) := fun X => by
    ext i j; simp [qr]
  have hM : ∀ y ∈ S, IsSymplecticMatrix (k * eb b y * qr (β y)) ∧ nm (k * eb b y * qr (β y)) ≤ Cp' := by
    intro y hy
    obtain ⟨-, -, hky, -⟩ := hfacts y hy
    have hsp := hky.mul (hqrSp _ (hβ y hy).1)
    exact ⟨hsp, (hCp _ hsp ((hβ y hy).2.2.2.2.trans (min_le_right _ _))).trans (le_max_left _ _)⟩
  have heE : ∀ y ∈ S, e y ≤ m ^ (2 * C₁) := by
    intro y hy
    have h1 : (e y : ℝ) ≤ ((m : ℝ) ^ 2) ^ C₁ :=
      ((hβ y hy).2.2.2.1).trans (pow_le_pow_left₀ (by linarith) htm C₁)
    rw [← pow_mul] at h1
    exact_mod_cast h1
  set val : (Fin d → ℝ) → T → Ten ℚ J (g + g) := fun y s => ev (φ s) (β y) with hvaldef
  set fl : (Fin d → ℝ) → Fin (g + g) → Fin (g + g) → ℤ :=
    fun y i j => ⌊(k * eb b y * qr (β y)) i j / η⌋ with hfldef
  have hflmem : ∀ y ∈ S, fl y ∈ Fl := by
    intro y hy
    simp only [hFldef, Fintype.mem_piFinset]
    intro i j
    apply floor_div_mem_Icc_of_abs_le hη
    have := norm_entry_le_matrixNorm₂ (k * eb b y * qr (β y)) i j
    rw [Real.norm_eq_abs] at this
    exact this.trans (hM y hy).2
  have hQ : ∀ e0 v f, MeasureTheory.volume {y | y ∈ S ∧ e y = e0 ∧ val y = v ∧ fl y = f} ≤
      ENNReal.ofReal (Cv * Real.exp (-uu b k)) := by
    intro e0 v f
    apply hvol k δ _ (fun y => qr (β y)) hk' hδpos hδv'
    · intro y hy; exact ⟨hy.1.1, hqrSp _ (hβ y hy.1).1⟩
    · intro y hy y' hy'
      obtain ⟨hyS, hye, hyv, hyf⟩ := hy
      obtain ⟨hyS', hye', hyv', hyf'⟩ := hy'
      refine ⟨?_, ?_, ?_⟩
      · have hfix := mul_inv_mem_stabG_of_ev_eq hφ (hβ y hyS).1 (hβ y' hyS').1
          (fun s => congrFun (hyv.trans hyv'.symm) s)
        have h1 := (map_mem_stabilizerGroup_baseChange_iff (S := ℝ)).2 hfix
        rw [← hqrmap, qr_mul, qr_inv] at h1
        exact h1
      · have hent : ∀ i j, |(k * eb b y * qr (β y) - k * eb b y' * qr (β y')) i j| ≤ η := by
          intro i j
          rw [Matrix.sub_apply]
          apply abs_sub_le_of_floor_div_eq hη
          exact congrFun (congrFun (hyf.trans hyf'.symm) i) j
        have hsp' := (hM y' hyS').1
        calc nm (k * eb b y * qr (β y) * (k * eb b y' * qr (β y'))⁻¹ - 1)
            ≤ nm (k * eb b y * qr (β y) - k * eb b y' * qr (β y')) *
                nm (k * eb b y' * qr (β y'))⁻¹ := matrixNorm_mul_inv_sub_one_le (symplectic_matrix_mul_inv_cancel hsp')
          _ ≤ (n2 * n2 * η) * Cp' := by
              rw [hsp'.matrixNorm_inv_of_isSymplectic]
              exact mul_le_mul (matrixNorm_le_of_abs_entry_le hent) (hM y' hyS').2 (matrixNorm_nonneg₅ _)
                (by positivity)
          _ ≤ εv := hηε
      · intro hnm
        have hde : Den e0 (β y) := hye ▸ (hβ y hyS).2.1
        have hde' : Den e0 (β y') := hye' ▸ (hβ y' hyS').2.1
        have he0 : (e0 : ℝ) * e0 ≤ (m : ℝ) ^ (4 * C₁) := by
          have : e0 ≤ m ^ (2 * C₁) := hye ▸ heE y hyS
          have h2 : (e0 : ℝ) ≤ (m : ℝ) ^ (2 * C₁) := by exact_mod_cast this
          calc (e0 : ℝ) * e0 ≤ (m : ℝ) ^ (2 * C₁) * (m : ℝ) ^ (2 * C₁) :=
                mul_le_mul h2 h2 (by positivity) (by positivity)
            _ = (m : ℝ) ^ (4 * C₁) := by rw [← pow_add]; ring_nf
        have hlt1 : Cv * δ * ((m : ℝ) ^ (4 * C₁)) < 1 := by
          have h3 : (m : ℝ) ^ (4 * C₁) ≤ (m : ℝ) ^ (4 * C₁ + 1) := pow_le_pow_right₀ hm1r (by omega)
          have h4 : Cv * δ * (m : ℝ) ^ (4 * C₁ + 1) = Cv / (2 * (Cv + 1)) := by
            rw [hδdef]; field_simp
          have h5 : Cv / (2 * (Cv + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          calc Cv * δ * (m : ℝ) ^ (4 * C₁) ≤ Cv * δ * (m : ℝ) ^ (4 * C₁ + 1) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ < 1 := by rw [h4]; exact h5
        have hnm' : nm (qr (β y) * (qr (β y'))⁻¹ - 1) ≤ Cv * δ := hnm
        have hCd : 0 ≤ Cv * δ := by positivity
        have hee : (0 : ℝ) ≤ (e0 : ℝ) * e0 := by positivity
        have hmul : nm (qr (β y) * (qr (β y'))⁻¹ - 1) * ((e0 : ℝ) * e0) ≤
            (Cv * δ) * ((m : ℝ) ^ (4 * C₁)) := mul_le_mul hnm' he0 hee hCd
        have heq := eq_of_den_of_nm_mul_inv_sub_one_lt hde hde' (hβ y' hyS').1 (hmul.trans_lt hlt1)
        simp only [heq]
  set E := Finset.range (m ^ (2 * C₁) + 1) with hEdef
  set N := ⌈Real.exp (cw / 2 * m)⌉₊ with hNdef
  have hreal := rational_point_count_exp_inequality (Nf := (Fl.card : ℝ)) (u := uu b k) (C₁ := C₁) (m := m) d hCv hcw
    (by positivity) hm1r huu (hM₀ m hmM₀)
  have hlt : ((E.card : ENNReal) * N * Fl.card) * ENNReal.ofReal (Cv * Real.exp (-uu b k)) <
      MeasureTheory.volume S := by
    refine lt_of_lt_of_le ?_ hvolS
    rw [hEdef, Finset.card_range]
    have e1 : (((m ^ (2 * C₁) + 1 : ℕ) : ENNReal) * N * Fl.card) *
        ENNReal.ofReal (Cv * Real.exp (-uu b k)) = ENNReal.ofReal (((m ^ (2 * C₁) + 1 : ℕ) : ℝ) *
          (N : ℝ) * (Fl.card : ℝ) * (Cv * Real.exp (-uu b k))) := by
      rw [ENNReal.ofReal_mul (p := ((m ^ (2 * C₁) + 1 : ℕ) : ℝ) * (N : ℝ) * (Fl.card : ℝ))
          (by positivity),
        ENNReal.ofReal_mul (p := ((m ^ (2 * C₁) + 1 : ℕ) : ℝ) * (N : ℝ)) (by positivity),
        ENNReal.ofReal_mul (p := ((m ^ (2 * C₁) + 1 : ℕ) : ℝ)) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [e1, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact hreal
  obtain ⟨e0, he0E, Vs, hVsN, hVs⟩ := exists_many_values_in_fiber_of_lt_measure MeasureTheory.volume S E Fl e val fl
    (fun y hy => Finset.mem_range.2 (Nat.lt_succ_of_le (heE y hy))) hflmem _ hQ N hlt
  choose! yv hyvS hyve hyvv using hVs
  have hNpos : 0 < N := Nat.ceil_pos.2 (Real.exp_pos _)
  obtain ⟨v0, hv0⟩ : Vs.Nonempty := Finset.card_pos.1 (by omega)
  have hinj : Set.InjOn (fun v => β (yv v)) (Vs : Set _) := by
    intro v1 hv1 v2 hv2 h12
    simp only at h12
    calc v1 = val (yv v1) := (hyvv v1 hv1).symm
      _ = val (yv v2) := by
          show (fun s => ev (φ s) (β (yv v1))) = fun s => ev (φ s) (β (yv v2))
          rw [h12]
      _ = v2 := hyvv v2 hv2
  refine ⟨e0, Vs.image (fun v => β (yv v)), ?_, ?_, ?_, ?_, ?_⟩
  · have := (hβ _ (hyvS v0 hv0)).2.2.1; rwa [hyve v0 hv0] at this
  · have h1 : e0 ≤ m ^ (2 * C₁) := Nat.lt_succ_iff.1 (Finset.mem_range.1 he0E)
    exact h1.trans (Nat.pow_le_pow_right hm1 hCC₁)
  · rw [Finset.card_image_of_injOn hinj]
    calc Real.exp (cw / 2 * m) ≤ N := Nat.le_ceil _
      _ ≤ Vs.card := by exact_mod_cast hVsN
  · rintro β1 hβ1 β2 hβ2 h12
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hβ1)
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hβ2)
    have : v1 = v2 := by
      calc v1 = val (yv v1) := (hyvv v1 hv1).symm
        _ = val (yv v2) := h12
        _ = v2 := hyvv v2 hv2
    rw [this]
  · intro β' hβ'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hβ'
    have hy := hyvS v hv
    obtain ⟨hebG, hebn, hky, hnky⟩ := hfacts _ hy
    obtain ⟨hsp, hden, -, -, hper⟩ := hβ _ hy
    refine ⟨hsp, hyve v hv ▸ hden, ?_, k * eb b (yv v),
      reach_mono_radius (hreach.translate hk hebG hebn) (min_le_left _ _),
      hper.trans (min_le_left _ _)⟩
    have hq : qr (β (yv v)) = (k * eb b (yv v))⁻¹ * (k * eb b (yv v) * qr (β (yv v))) := by
      rw [← mul_assoc, symplectic_matrix_inv_mul_cancel hky, one_mul]
    rw [hq]
    have h2 : 0 ≤ K₂ * Cp' := mul_nonneg hK₂ (by linarith)
    calc nm ((k * eb b (yv v))⁻¹ * (k * eb b (yv v) * qr (β (yv v))))
        ≤ nm (k * eb b (yv v))⁻¹ * nm (k * eb b (yv v) * qr (β (yv v))) := matrixNorm_mul_le₄ _ _
      _ ≤ (2 ^ m * K₂) * Cp' := by
          rw [hky.matrixNorm_inv_of_isSymplectic]
          exact mul_le_mul hnky (hM _ hy).2 (matrixNorm_nonneg₅ _) (by positivity)
      _ = 2 ^ m * (K₂ * Cp') := by ring
      _ ≤ Real.exp (m + K₂ * Cp') := two_pow_mul_le_exp_add _ _
      _ ≤ Real.exp (C * m) := by
          apply Real.exp_le_exp.2
          have h1 : 1 + K₂ * Cp' ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hCq)
          have h3 := mul_le_mul_of_nonneg_right h1 hm0
          have h4 := mul_le_mul_of_nonneg_left hm1r h2
          linarith

end MumfordTateTateForms
