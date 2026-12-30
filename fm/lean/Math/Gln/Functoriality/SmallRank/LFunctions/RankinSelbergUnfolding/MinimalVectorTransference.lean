import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eA aT e_norm e_snd)
variable {F : Type} [Field F] [NumberField F] {m : ℕ}
theorem tGc : Continuous (LocalHarmonicAnalysis.FlathNumberField.tG : GL (Fin m) (AdeleRingProduct F) → GA F (Fin m)) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun g => (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g).symm)
theorem aT_val (t : Fin m → ℝ) : (aT t : GL (Fin m) (AdeleRingProduct F)).val = Matrix.diagonal fun i => eA (t i) := rfl
theorem normOneIdele_infinite_norm_lower_bound (F : Type) [Field F] [NumberField F] : ∃ δ > (0 : ℝ), ∀ (M : ℕ), 0 < M → ∀ s ∈ I1 F,
    (M : FiniteAdeles₄ F) * (ideleToAdele s).2 ∈ IntegralFiniteAdeles₃ F → δ ≤ M * ‖(ideleToAdele s).1‖ := by
  refine ⟨mv (1 : GA F (Fin 1)), mv_one, fun M hM s hs h => ?_⟩
  have e : act (rv (1 : Fin 1 → F)) (scA s * 1) = fun _ => ideleToAdele s := by
    rw [mul_one, act_scalarIdele]; funext i; show ideleToAdele s * φK F ((1 : Fin 1 → F) i) = ideleToAdele s; simp
  have := mv_le' hM (g := 1) (ξ := 1) one_ne_zero hs (by rw [e]; exact fun _ => h)
  rwa [e, show ‖inf (fun _ : Fin 1 => ideleToAdele s)‖ = ‖(ideleToAdele s).1‖ from pi_norm_const (ideleToAdele s).1] at this
theorem vecMul_unitriangular_apply_first {P : Matrix (Fin m) (Fin m) (AdeleRingProduct F)} (hP : ∀ i j, j ≤ i → P i j = (1 : Matrix _ _ (AdeleRingProduct F)) i j)
    {v : Fin m → AdeleRingProduct F} {i0 : Fin m} (h : ∀ i < i0, v i = 0) : (v ᵥ* P) i0 = v i0 := by
  rw [vecMul, dotProduct, Finset.sum_eq_single i0 (fun i _ hi => ?_) (by simp), hP _ _ le_rfl, one_apply_eq, mul_one]
  rcases lt_or_gt_of_ne hi with l | l
  · rw [h i l, zero_mul]
  · rw [hP _ _ l.le, one_apply_ne (ne_of_gt l), mul_zero]
theorem lt_coord {P : Matrix (Fin m) (Fin m) (AdeleRingProduct F)} (hP : ∀ i j, i ≤ j → P i j = (1 : Matrix _ _ (AdeleRingProduct F)) i j)
    {v : Fin m → AdeleRingProduct F} {i0 : Fin m} (h : ∀ i > i0, v i = 0) : (v ᵥ* P) i0 = v i0 := by
  rw [vecMul, dotProduct, Finset.sum_eq_single i0 (fun i _ hi => ?_) (by simp), hP _ _ le_rfl, one_apply_eq, mul_one]
  rcases lt_or_gt_of_ne hi with l | l
  · rw [hP _ _ l.le, one_apply_ne (ne_of_lt l), mul_zero]
  · rw [h i l, zero_mul]
theorem core {S : Set (GA F (Fin m))} (hS : IsCompact S) : ∃ δ > (0 : ℝ), ∀ (g : GA F (Fin m)) (P : Matrix (Fin m) (Fin m) (AdeleRingProduct F))
    (t : Fin m → ℝ) (k : GA F (Fin m)), k ∈ S → adelicMatrixHom₂ g = P * (aT t : GL (Fin m) (AdeleRingProduct F)).val * adelicMatrixHom₂ k → ∀ (ξ : Fin m → F) (s : IdeleGroup₃ F), s ∈ I1 F →
    ∀ i0, ξ i0 ≠ 0 → (act (rv ξ) (scA s) ᵥ* P) i0 = act (rv ξ) (scA s) i0 → Lev 1 (act (rv ξ) (scA s * g)) →
    δ * Real.exp (t i0) ≤ ‖inf (act (rv ξ) (scA s * g))‖ := by
  obtain ⟨c, M, c1, M0, hb⟩ := act_bd hS.inv
  obtain ⟨δ, δ0, hδ⟩ := normOneIdele_infinite_norm_lower_bound F
  refine ⟨δ / (M * c), by positivity, fun g P t k hk e ξ s hs i0 h0 hP hl => ?_⟩
  set x := act (rv ξ) (scA s * g)
  set v := act (rv ξ) (scA s)
  obtain ⟨b1, b2⟩ := hb k⁻¹ (inv_mem_inv.2 hk) x
  have ew : act x k⁻¹ = v ᵥ* P ᵥ* (aT t : GL (Fin m) (AdeleRingProduct F)).val := by
    rw [show x = act v g from act_mul _ _ _, ← act_mul, act, map_mul, e, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, Matrix.mul_one, vecMul_vecMul]
  have ei : act x k⁻¹ i0 = v i0 * eA (t i0) := by rw [ew, aT_val, vecMul_diagonal, hP]
  let u : Fˣ := Units.mk0 (ξ i0) h0
  have es : v i0 = ideleToAdele (s * principalIdele₂ F u) := by
    rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; simp [v, act_scalarIdele, rv, u]
  have s1 : s * principalIdele₂ F u ∈ I1 F := by
    show abI (s * principalIdele₂ F u) = 1
    rw [ideleNorm_mul₃, ideleNorm_principal_eq_one, mul_one]; exact hs
  have lv := b2 1 hl i0
  rw [ei, one_mul, es, Prod.snd_mul, show (eA (t i0) : AdeleRingProduct F).2 = 1 from rfl, mul_one] at lv
  have d1 := hδ M M0 _ s1 lv
  have n1 : Real.exp (t i0) * ‖(ideleToAdele (s * principalIdele₂ F u)).1‖ ≤ ‖inf (act x k⁻¹)‖ := by
    rw [← es, mul_comm (Real.exp _), ← Real.norm_of_nonneg (Real.exp_pos (t i0)).le]
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (inf (act x k⁻¹)) i0)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, inf, ei, mul_comm (v i0), e_norm, mul_comm]
  have M1 : (0 : ℝ) < M := by exact_mod_cast M0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc δ * Real.exp (t i0) ≤ M * ‖(ideleToAdele (s * principalIdele₂ F u)).1‖ * Real.exp (t i0) := by gcongr
    _ = M * (Real.exp (t i0) * ‖(ideleToAdele (s * principalIdele₂ F u)).1‖) := by ring
    _ ≤ M * (c * ‖inf x‖) := mul_le_mul_of_nonneg_left (n1.trans b1) M1.le
    _ = _ := by ring
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eA aT e_norm e_snd)
variable {F : Type} [Field F] [NumberField F] {m : ℕ}
theorem v_zero (ξ : Fin m → F) (s : IdeleGroup₃ F) (i) (h : ξ i = 0) : act (rv ξ) (scA s) i = 0 := by
  rw [act_scalarIdele]; show ideleToAdele s * φK F (ξ i) = 0; rw [h, map_zero, mul_zero]
theorem vG_eq_jG_val (g : GA F (Fin m)) : adelicMatrixHom₂ g = (jG g).val := rfl
theorem normalizedMinimalVector_lower_bound_on_siegel (hm : 0 < m) {ω S : Set (GL (Fin m) (AdeleRingProduct F))} (hu : ∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (hS : IsCompact S) :
    ∃ c > (0 : ℝ), ∀ (g : GA F (Fin m)), ∀ u ∈ ω, ∀ (t : Fin m → ℝ), ∀ y ∈ S, ad g = 1 → jG g = u * aT t * y →
      (∀ τ, (∀ i, τ ≤ t i) → c * Real.exp τ ≤ dd g) ∧ (∀ τ, (∀ i, t i ≤ τ) → c * Real.exp (-τ) ≤ dd' g) := by
  have : NeZero m := ⟨hm.ne'⟩
  have S1 := hS.image (tGc (F := F))
  obtain ⟨δ, δ0, hδ⟩ := core S1
  obtain ⟨δ', δ0', hδ'⟩ := core (S1.image continuous_adelicInvTranspose)
  refine ⟨min δ δ', lt_min δ0 δ0', fun g u hu' t y hy h1 e => ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩⟩
  · rw [dd, pj_eq_self_of_ad_eq_one h1]
    refine le_mv fun ξ a s hs hl => ?_
    let T := Finset.univ.filter fun i : Fin m => ξ i ≠ 0
    have hT : T.Nonempty := by obtain ⟨i, hi⟩ := Function.ne_iff.1 a; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := T.min' hT
    have m0 : ξ i0 ≠ 0 := (Finset.mem_filter.1 (T.min'_mem hT)).2
    have mn : ∀ i < i0, ξ i = 0 := fun i l => by_contra fun c =>
      absurd (T.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)) (not_le.2 l)
    have := hδ g u.val t _ ⟨y, hy, rfl⟩ (by rw [vG_eq_jG_val g, e, vG_eq_jG_val, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; rfl) ξ s hs i0 m0
      (vecMul_unitriangular_apply_first (hu u hu') fun i l => v_zero ξ s i (mn i l)) hl
    refine le_trans ?_ this
    exact mul_le_mul (min_le_left _ _) (Real.exp_le_exp.2 (hτ i0)) (Real.exp_pos _).le δ0.le
  · have h2 : ad (iT g) = 1 := by rw [absDet_adelicInvTranspose, h1, inv_one]
    rw [dd', dd, pj_eq_self_of_ad_eq_one h2]
    refine le_mv fun ξ a s hs hl => ?_
    let T := Finset.univ.filter fun i : Fin m => ξ i ≠ 0
    have hT : T.Nonempty := by obtain ⟨i, hi⟩ := Function.ne_iff.1 a; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := T.max' hT
    have m0 : ξ i0 ≠ 0 := (Finset.mem_filter.1 (T.max'_mem hT)).2
    have mn : ∀ i > i0, ξ i = 0 := fun i l => by_contra fun c =>
      absurd (T.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)) (not_le.2 l)
    have ui := SymplecticTransfer.UniT.inv (show SymplecticTransfer.UniT u from hu u hu')
    have eg : adelicMatrixHom₂ (iT g) = ((u⁻¹ : GL (Fin m) (AdeleRingProduct F)).val)ᵀ * (aT (-t) : GL (Fin m) (AdeleRingProduct F)).val *
        adelicMatrixHom₂ (iT (LocalHarmonicAnalysis.FlathNumberField.tG y)) := by
      rw [vG_iT_eq_transpose, vG_iT_eq_transpose, vG_eq_jG_val g⁻¹, map_inv, e, vG_eq_jG_val, map_inv, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, _root_.mul_inv_rev, _root_.mul_inv_rev,
        LocalHarmonicAnalysis.FlathNumberField.aT_inv, Units.val_mul, Units.val_mul, transpose_mul, transpose_mul, aT_val,
        diagonal_transpose]
    have := hδ' (iT g) _ (-t) _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ eg ξ s hs i0 m0
      (lt_coord (fun i j l => by
        rw [transpose_apply, ui j i l, one_apply, one_apply]; simp only [eq_comm]) fun i l => v_zero ξ s i (mn i l)) hl
    refine le_trans ?_ this
    exact mul_le_mul (min_le_right _ _) (Real.exp_le_exp.2 (by simpa using hτ i0)) (Real.exp_pos _).le δ0'.le
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eA aT e_norm e_snd)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem up_dd' {ω S : Set (GL (Fin n) (AdeleRingProduct F))} (hω : IsCompact ω) (hu : ∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (hS : IsCompact S) (c : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : GA F (Fin n)), ∀ u ∈ ω, ∀ (t : Fin n → ℝ), ∀ y ∈ S, (∀ i j, i ≤ j → -c ≤ t i - t j) →
      jG g = u * aT t * y → ∀ i, mv (iT g) ≤ A * Real.exp (-t i) := by
  have ce : ∀ p : Fin n × Fin n, Continuous fun u : GL (Fin n) (AdeleRingProduct F) => (u⁻¹ : GL (Fin n) (AdeleRingProduct F)).val p.1 p.2 :=
    fun p => (Units.continuous_val.comp continuous_inv :
      Continuous fun u : GL (Fin n) (AdeleRingProduct F) => ((u⁻¹ : GL (Fin n) (AdeleRingProduct F)) : Matrix (Fin n) (Fin n) (AdeleRingProduct F))).matrix_elem p.1 p.2
  choose B hB using fun p : Fin n × Fin n => hω.exists_bound_of_continuousOn (f := fun u => ((u⁻¹ : GL _ _).val p.1 p.2).1)
    ((ce p).fst).continuousOn
  obtain ⟨N, N0, hN⟩ := den_cpt (K := F) (isCompact_iUnion fun p : Fin n × Fin n => hω.image (ce p).snd)
  have S1 := (hS.image (tGc (F := F) (m := n))).image continuous_adelicInvTranspose
  obtain ⟨c', M, c1, M0, hb⟩ := act_bd S1
  let B' := ∑ p, |B p|
  have hB' : ∀ u ∈ ω, ∀ i j, ‖((u⁻¹ : GL _ _).val j i).1‖ ≤ B' := fun u hu' i j =>
    ((hB (j, i) u hu').trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun p => |B p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (j, i)))
  refine ⟨N * M * (c' * (B' * Real.exp c)) + 1, by have : 0 ≤ B' := Finset.sum_nonneg fun _ _ => abs_nonneg _; positivity,
    fun g u hu' t y hy ho e i => ?_⟩
  have ui := SymplecticTransfer.UniT.inv (show SymplecticTransfer.UniT u from hu u hu')
  have eg : adelicMatrixHom₂ (iT g) = ((u⁻¹ : GL (Fin n) (AdeleRingProduct F)).val)ᵀ * (aT (-t) : GL (Fin n) (AdeleRingProduct F)).val *
      adelicMatrixHom₂ (iT (LocalHarmonicAnalysis.FlathNumberField.tG y)) := by
    rw [vG_iT_eq_transpose, vG_iT_eq_transpose, vG_eq_jG_val g⁻¹, map_inv, e, vG_eq_jG_val, map_inv, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, _root_.mul_inv_rev, _root_.mul_inv_rev,
      LocalHarmonicAnalysis.FlathNumberField.aT_inv, Units.val_mul, Units.val_mul, transpose_mul, transpose_mul, aT_val, diagonal_transpose]
  let w : AdelicRowVector F (Fin n) := fun j => (u⁻¹ : GL _ _).val j i * eA (-t j)
  have r1 : rv (Pi.single i (1 : F)) = (Pi.single i 1 : AdelicRowVector F (Fin n)) := funext fun j => by
    by_cases h : j = i
    · subst h; simp [rv]
    · simp [rv, h]
  have ew : act (rv (Pi.single i 1)) (scA 1 * iT g) = act w (iT (LocalHarmonicAnalysis.FlathNumberField.tG y)) := by
    rw [adelicScalar_one, one_mul, act, eg, r1, ← vecMul_vecMul, ← vecMul_vecMul, single_one_vecMul]
    congr 1; funext j
    rw [aT_val, vecMul_diagonal]; rfl
  obtain ⟨b1, b2⟩ := hb _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ w
  have e2 : ∀ j, (w j).2 = ((u⁻¹ : GL (Fin n) (AdeleRingProduct F)).val j i).2 := fun j => mul_one _
  have lw : Lev N w := fun j => by
    rw [e2 j]
    exact hN _ (mem_iUnion.2 ⟨(j, i), u, hu', rfl⟩)
  have nw : ‖inf w‖ ≤ B' * Real.exp c * Real.exp (-t i) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    show ‖((u⁻¹ : GL _ _).val j i * eA (-t j)).1‖ ≤ _
    rw [mul_comm, e_norm]
    by_cases l : j ≤ i
    · rw [mul_comm, mul_assoc, ← Real.exp_add]
      exact mul_le_mul (hB' u hu' i j) (Real.exp_le_exp.2 (by linarith [ho j i l])) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hB' u hu' i j))
    · rw [ui j i (le_of_lt (not_le.1 l)), one_apply_ne (ne_of_gt (not_le.1 l))]
      simp only [Prod.fst_zero, norm_zero, mul_zero]; positivity
  have := mv_le' (Nat.mul_pos N0 M0) (g := iT g) (ξ := Pi.single i 1) (by simp) (one_mem _) (by rw [ew]; exact b2 N lw)
  rw [ew] at this
  refine this.trans ?_
  push_cast
  have B0 : 0 ≤ B' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc _ ≤ (N : ℝ) * M * (c' * (B' * Real.exp c * Real.exp (-t i))) := by gcongr; exact b1.trans (by gcongr)
    _ ≤ (N * M * (c' * (B' * Real.exp c)) + 1) * Real.exp (-t i) := by nlinarith [Real.exp_pos (-t i)]
theorem trans (hn : 0 < n) : ∃ C > (0 : ℝ), ∀ h : GA F (Fin n), dd' h ^ (n - 1) ≤ C * dd h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := F) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  have hS : IsCompact (LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F (Fin n) : Set _)) := (h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
  obtain ⟨δ, δ0, hδ⟩ := normalizedMinimalVector_lower_bound_on_siegel hn h3 hS
  obtain ⟨A, A0, hA⟩ := up_dd' h1 h3 hS c
  refine ⟨A ^ (n - 1) * Real.exp r / δ, by positivity, fun h => ?_⟩
  set g := (pj h).1
  have g1 : ad g = 1 := absDet_normOneProjection h
  have ld : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, show abI (adelicDet g) = 1 from g1, Real.log_one]
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ho, hr, e⟩ := h4 _ ld
  have e' : jG (rationalToAdelicGL₄ F _ γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by
    rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← e]; rfl
  have y1 : LocalHarmonicAnalysis.Red.dU d * k ∈ LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F (Fin n) : Set _) := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have ad1 : ad (rationalToAdelicGL₄ F _ γ * g) = 1 := by rw [ad_mul, ad_rat, one_mul, g1]
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ t ⟨0, Finset.mem_univ _⟩
  have lo := (hδ _ u hu t _ y1 ad1 e').1 (t j0) fun i => hj0 i (Finset.mem_univ _)
  rw [dd, pj_eq_self_of_ad_eq_one ad1, mv_rat] at lo
  have up : ∀ i, mv (iT g) ≤ A * Real.exp (-t i) := fun i => by
    have := hA _ u hu t _ y1 ho e' i
    rwa [adelicInvTranspose_mul, iT_ratG, mv_rat] at this
  have dd1 : dd h = mv g := rfl
  have dd2 : dd' h = mv (iT g) := by rw [dd', dd, pj_iT_fst]
  rw [dd1, dd2]
  have s : ∑ i ∈ Finset.univ.erase j0, t i ≥ -r - t j0 := by
    have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ j0)
    linarith [(abs_le.1 hr).1]
  have card : (Finset.univ.erase j0).card = n - 1 := by simp
  calc mv (iT g) ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j0, mv (iT g) := by rw [Finset.prod_const, card]
    _ ≤ ∏ i ∈ Finset.univ.erase j0, (A * Real.exp (-t i)) :=
        Finset.prod_le_prod₀ (fun _ _ => mv_nonneg _) fun i _ => up i
    _ = A ^ (n - 1) * Real.exp (-∑ i ∈ Finset.univ.erase j0, t i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card, ← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ A ^ (n - 1) * Real.exp (r + t j0) := by gcongr; linarith
    _ = A ^ (n - 1) * Real.exp r / δ * (δ * Real.exp (t j0)) := by rw [Real.exp_add]; field_simp
    _ ≤ _ := by gcongr
end RankinSelbergTheory.C2
end
end
