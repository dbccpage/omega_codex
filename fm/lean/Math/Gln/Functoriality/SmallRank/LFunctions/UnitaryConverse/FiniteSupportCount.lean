import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
theorem tCount : TCount := fun n d => by
  refine ⟨3 * d * Fintype.card (Σ k : Fin (2 * n + 1), {i : Fin (2 * n + 1) // k.1 ≤ i.1} → Fin (2 * n + 1)) + 3,
    by positivity, fun K _ _ _ hd Rp hR => ?_⟩
  subst hd
  refine (tNorth K _).comp_injective (i := fun γ : Rp => pv γ.1) fun γ γ' h => Subtype.ext ?_
  exact (hR γ'.1).unique ⟨γ.2, _, Star.unitriangular_mul_inv_of_minors_eq h, by group⟩ ⟨γ'.2, 1, fun i j _ => rfl, by simp⟩
namespace Star
theorem num {n d m : ℕ} {b1 C1 ς A κ c P H h br τ q G N T e : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b1) (hC : 0 ≤ C1)
    (hς : C1 + n * b1 ≤ ς) (hA : 0 ≤ A) (hκ : 2 * n * ς + C1 * n + A ≤ κ)
    (he : e = n * (1 + n / 2) + 2 * n ^ 2 * b1 + n * C1) (c1 : 1 ≤ c) (P0 : 0 < P) (H0 : 0 < H) (h0 : 0 < h)
    (b0 : 0 < br) (T0 : 0 < T) (τ1 : 1 ≤ τ) (q1 : 1 ≤ q) (G1 : 1 ≤ G) (N1 : 1 ≤ N) (h1 : 1 ≤ q ^ n * P)
    (h2 : q ≤ c * N ^ d) (h3 : H ≤ c * P * τ ^ 2) (h4 : h ≤ c * (q ^ n * P) * τ * G ^ m) (h5 : br ≤ c * τ)
    (h6 : T ≤ (q ^ n * (q ^ n * P)) ^ n) :
    τ ^ (-κ) * (P ^ (-(ς + 1 + n / 2)) * T ^ b1) ≤ c ^ (e + (ς - (C1 + n * b1)) + C1 + A) *
      (H ^ (-(ς - (C1 + n * b1))) * (N * G) ^ (d * e + m * C1) * h ^ (-C1) * br ^ (-A)) := by
  have c0 : 0 < c := by linarith
  have τ0 : 0 < τ := by linarith
  have q0 : 0 < q := by linarith
  have G0 : 0 < G := by linarith
  have N0 : 0 < N := by linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 : 0 ≤ e := by rw [he]; positivity
  have l1 := Real.log_nonneg h1
  have l2 := Real.log_le_log q0 h2
  have l3 := Real.log_le_log H0 h3
  have l4 := Real.log_le_log h0 h4
  have l5 := Real.log_le_log b0 h5
  have l6 := Real.log_le_log T0 h6
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at l1 l2 l3 l4 l5 l6
  simp (disch := positivity) only [Real.rpow_def_of_pos, ← Real.exp_add, Real.exp_le_exp, Real.log_mul]
  have ς0 : 0 ≤ ς := le_trans (by positivity) hς
  have k : 0 ≤ κ - 2 * (ς - (C1 + n * b1)) - C1 - A := by
    nlinarith [mul_le_mul_of_nonneg_left n1 ς0, mul_le_mul_of_nonneg_left n1 hC, mul_nonneg (zero_le_one.trans n1) hb]
  have a1 := mul_nonneg (show 0 ≤ 1 + (n : ℝ) / 2 by positivity) l1
  have a2 := mul_le_mul_of_nonneg_left l2 e0
  have a3 := mul_le_mul_of_nonneg_left l3 (sub_nonneg.2 hς)
  have a4 := mul_le_mul_of_nonneg_left l4 hC
  have a5 := mul_le_mul_of_nonneg_left l5 hA
  have a6 := mul_le_mul_of_nonneg_left l6 hb
  have a7 := mul_nonneg k (Real.log_nonneg τ1)
  have a8 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) e0) (Real.log_nonneg G1)
  have a9 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hC) (Real.log_nonneg N1)
  have a10 : e * Real.log q = (n * (1 + n / 2) + 2 * n ^ 2 * b1 + n * C1) * Real.log q := by rw [he]
  linarith
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} (𝒢 : SemilocalUnitaryGroup S n)
theorem M1 {R : Type} [NormedField R] {m : ℕ} (a : Matrix (Fin m) (Fin m) R) {h : Matrix (Fin m) (Fin m) R} {B : ℝ}
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hh : ∀ i j, ‖h i j‖ ≤ B) (k : ℕ) : rh (a * h) k ≤ (m : ℝ) ^ m * rh a k * B ^ m := by
  have := minorSup_nonneg a k
  refine (minorSup_mul_le a (by linarith) hh k).trans ?_
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  gcongr <;> omega
theorem one_le_prod {ι : Type} {s : Finset ι} {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => h _
theorem height_bound_on_finset (C CS : ℝ) : ∃ c, 1 ≤ c ∧ ∀ (γ : RationalUnitaryGroup K n) g, 𝒢.IsBoundedAtPlaces CS g →
    (∀ v ∈ S, ∀ k, n ≤ k → rh (𝒢.mS (𝒢.ρ γ * g) v) k ≤ C) →
    hf ∅ (pv γ) ≤ c * hf S (pv γ) ∧ ∏ v ∈ S, rh (𝒢.mS (𝒢.ρ γ * g) v) (n + 1) ≤ c := by
  set B : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1) * max 1 C * max 1 CS ^ (2 * n + 1) with hB
  have m1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1) := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have B2 : max 1 C ≤ B := (le_mul_of_one_le_left (by positivity) m1).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_max_left _ _)))
  have B1 : 1 ≤ B := (le_max_left _ _).trans B2
  refine ⟨B ^ S.card, one_le_pow₀ B1, fun γ g hg h => ⟨?_, ?_⟩⟩
  · have f : Function.HasFiniteMulSupport fun v : Pl K => max 1 ‖fun i => toV v (pv γ i)‖ := by
      refine ((hf_fin ∅ (pv γ)).image Subtype.val).subset fun v hv => ⟨⟨v, by simp⟩, hv, rfl⟩
    rw [hf, fp_empty fun v => max 1 ‖fun i => toV v (pv γ i)‖, fp_split S f, ← Finset.prod_const]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v hv => max_le B1
      ((pi_norm_le_iff_of_nonneg (by linarith)).2 (norm_pv_le_of_minorSup_le (toV v) γ fun k hk => ?_)))
      (zero_le_one.trans (tDen K S _ _).1)
    have e : (mq γ).map (toV v) = 𝒢.mS (𝒢.ρ γ * g) v * 𝒢.mS g⁻¹ v := by
      rw [← 𝒢.finiteComponent_mul, mul_inv_cancel_right, 𝒢.mS_rho_eq_mv γ hv, mv]
    rw [e]
    refine (M1 _ (by omega) (le_max_left 1 CS) (fun i j => le_max_of_le_right (hg v hv i j).2) k).trans ?_
    rw [hB]; gcongr; exact le_max_of_le_right (h v hv k hk)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => minorSup_nonneg _ _) fun v hv =>
      (le_max_of_le_right (h v hv _ (by omega))).trans B2
theorem height_bound_infinite_places (hn : 1 ≤ n) : ∃ c, 1 ≤ c ∧ ∀ (γ : RationalUnitaryGroup K n) g,
    max 1 (nA (pv γ)) ≤ c * (∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w)) * 𝒢.nG g ^ (2 * n + 1) ∧
    ∏ w, rh (𝒢.mC (𝒢.ρ γ * g) w) (n + 1) ^ 2 ≤ (∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w)) ^ 2 ∧
    𝒢.br (𝒢.ρ γ * g) ≤ c * ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w) := by
  obtain ⟨C, hC⟩ := 𝒢.mid
  have m1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1) := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have a1 := one_le_mul_of_one_le_of_one_le m1 (le_max_left 1 C)
  have a2 : (1 : ℝ) ≤ ∏ w : AutomorphicRepresentationsGL.CP K, 2 := one_le_prod fun _ => one_le_two
  refine ⟨((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1) * max 1 C * ∏ w : AutomorphicRepresentationsGL.CP K, 2, one_le_mul_of_one_le_of_one_le a1 a2,
    fun γ g => ?_⟩
  have t1 := fun w => one_le_tau (𝒢.complexComponent_det_ne_zero (𝒢.ρ γ * g) w)
  have T1 : 1 ≤ ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w) := one_le_prod t1
  have G1 := 𝒢.one_le_groupNorm g
  refine ⟨?_, ?_, ?_⟩
  · have b1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) T1) (one_le_pow₀ G1 (n := 2 * n + 1))
    refine max_le b1 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun p => norm_le_of_complex_components_le (by linarith) fun w =>
      norm_pv_le_of_minorSup_le ((eC w).comp (φK K)) γ (fun k hk => ?_) p)
    have e : (mq γ).map ((eC w).comp (φK K)) = 𝒢.mC (𝒢.ρ γ * g) w * 𝒢.mC g⁻¹ w := by
      rw [← 𝒢.complexComponent_mul, mul_inv_cancel_right, 𝒢.complexComponent_rational γ]
    rw [e]
    refine (M1 _ (by omega) G1 (fun i j => (𝒢.norm_complexComponent_le_groupNorm g w i j).2) k).trans ?_
    have tw : tau n (𝒢.mC (𝒢.ρ γ * g) w) ≤ ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w) := by
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w})
        (fun w _ => zero_le_one.trans (t1 w)) fun w _ _ => t1 w
    have : rh (𝒢.mC (𝒢.ρ γ * g) w) k ≤ max 1 C * ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w) := by
      rcases hk.eq_or_lt with rfl | hk
      · exact (hC _ w).trans (mul_le_mul (le_max_right _ _) ((minorSup_le_tau (𝒢.complexComponent_det_ne_zero _ w) (by omega)).trans tw)
          (minorSup_nonneg _ _) (by positivity))
      · exact ((minorSup_le_tau (𝒢.complexComponent_det_ne_zero _ w) hk).trans tw).trans (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left this (by linarith)).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) a2) (by linarith)
  · rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w _ =>
      pow_le_pow_left₀ (minorSup_nonneg _ _) (minorSup_le_tau (𝒢.complexComponent_det_ne_zero _ w) (by omega)) 2
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine le_trans (Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => one_add_minorNorm_div_le_two_mul_tau (𝒢.complexComponent_det_ne_zero _ w) hn)
      (le_mul_of_one_le_left (Finset.prod_nonneg fun w _ => by linarith [t1 w]) a1)
    exact add_nonneg zero_le_one (div_nonneg (minorSup_nonneg _ _) (minorSup_nonneg _ _))
theorem br_group_pos (g : 𝒢.G) : 0 < 𝒢.br g := Finset.prod_pos fun w _ =>
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (minorSup_nonneg _ _) (minorSup_nonneg _ _))
end Star
theorem one_le_ht {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ} (γ : RationalUnitaryGroup K n) : 1 ≤ ht γ :=
  one_le_mul_of_one_le_of_one_le (tDen K ∅ _ _).1 (le_max_left _ _)
open Star in
theorem tStar : PointwiseSeriesTermBound := fun n d b1 C1 hn hb hC => by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = n * (1 + n / 2) + 2 * n ^ 2 * b1 + n * C1 := ⟨_, rfl⟩
  refine ⟨C1 + n * b1, d * e + (2 * n + 1 : ℕ) * C1, by positivity, by rw [he]; positivity,
    fun ς hς A hA κ hκ K _ _ _ S 𝒢 hd χ w lev sg Kx hw hK CS => ?_⟩
  obtain ⟨Cw, hCw⟩ := hw.inf
  obtain ⟨Cf, hCf⟩ := hw.fin
  obtain ⟨Cv, Ck, fC, hC1, hKx⟩ := hK.bd
  obtain ⟨c1, c11, hc1⟩ := height_bound_on_finset 𝒢 Cf CS
  obtain ⟨c2, c21, hc2⟩ := height_bound_infinite_places 𝒢 hn
  have c31 : 1 ≤ ∏ᶠ v, Cv v := one_le_fp hC1
  set c3 := ∏ᶠ v, Cv v with hc3
  have c12 := one_le_mul_of_one_le_of_one_le c11 c21
  have cc := one_le_mul_of_one_le_of_one_le c12 c31
  refine ⟨|Cw| * |Ck| * (c1 * c2 * c3) ^ (e + (ς - (C1 + n * b1)) + C1 + A), fun N hl hN γ g u hu hg => ?_⟩
  have H0 := 𝒢.Hg_pos γ g
  have G1 := 𝒢.one_le_groupNorm g
  have h1 := one_le_ht γ
  have b0 := br_group_pos 𝒢 (𝒢.ρ γ * g)
  have P0 : 0 < FiniteMinorNormProduct S γ := finitePlaceProduct_pos γ
  by_cases h0 : w (𝒢.ρ γ * g) * Kx N γ u = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨hw0, hK0⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨hloc, hbd⟩ := hKx N hl hN γ u hu hK0
  obtain ⟨q, q1, q2, q3, q4⟩ := height_bound_outside γ hN fC hC1 fun v => (hloc v).2
  obtain ⟨s1, s2⟩ := hc1 γ g hg fun v hv k hk => (hCf _ hw0 v hv k hk).2
  obtain ⟨i1, i2, i3⟩ := hc2 γ g
  have T1 : 1 ≤ ∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ) := one_le_fp fun v => one_le_tau (mv_det v.1 γ)
  have τ1 : 1 ≤ ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w) := one_le_prod fun w => one_le_tau (𝒢.complexComponent_det_ne_zero _ w)
  have hW := hCw (𝒢.ρ γ * g)
  set T := ∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ)
  set τ := ∏ w, tau n (𝒢.mC (𝒢.ρ γ * g) w)
  have x1 : 1 ≤ q ^ n * FiniteMinorNormProduct S γ := (tDen K S _ _).1.trans q3
  have d1 : c1 ≤ c1 * c2 * c3 := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) (by nlinarith)
  have d2 : c2 ≤ c1 * c2 * c3 := by nlinarith
  have d3 : c3 ≤ c1 * c2 * c3 := le_mul_of_one_le_left (by linarith) c12
  have d4 : c1 * c2 ≤ c1 * c2 * c3 := le_mul_of_one_le_right (by linarith) c31
  have key := num (d := d) (m := 2 * n + 1) (N := N) hn hb hC hς hA hκ he cc P0 H0 (one_pos.trans_le h1) b0
    (one_pos.trans_le T1) τ1 q1 G1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN) x1
    (q2.trans (by rw [hd]; gcongr))
    (by rw [SemilocalUnitaryGroup.CellHeight, mul_comm _ (FiniteMinorNormProduct S γ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (s2.trans d1) P0.le) i2
          (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity))
    ((mul_le_mul (s1.trans (mul_le_mul_of_nonneg_left q3 (by linarith))) i1 (by positivity) (by positivity)).trans (by
      calc _ = c1 * c2 * (q ^ n * FiniteMinorNormProduct S γ) * τ * 𝒢.nG g ^ (2 * n + 1) := by ring
        _ ≤ _ := by gcongr))
    (i3.trans (by gcongr)) q4
  rw [norm_mul]
  calc _ ≤ (|Cw| * τ ^ (-κ)) * (|Ck| * u ^ (sg * ς) * FiniteMinorNormProduct S γ ^ (-(ς + 1 + n / 2)) * T ^ b1) :=
        mul_le_mul (hW.trans (by gcongr; exact le_abs_self _)) (hbd.trans (by gcongr; exact le_abs_self _))
          (norm_nonneg _) (by positivity)
    _ = |Cw| * |Ck| * u ^ (sg * ς) * (τ ^ (-κ) * (FiniteMinorNormProduct S γ ^ (-(ς + 1 + n / 2)) * T ^ b1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq (by ring)
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG OddUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH)

section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {n : ℕ}
def rI {A ι κ : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    GL ι A ≃* GL κ A := Units.mapEquiv (Matrix.reindexAlgEquiv A A e).toMulEquiv
def rG : GG n A →* GL (Fin (2 * n + 1)) A := (rI (ixE n)).toMonoidHom.comp (Subgroup.subtype _)
theorem reindexGL_val₆ (g : GG n A) : (rG g).val = (mat g).submatrix (ixE n).symm (ixE n).symm := rfl
theorem reindexGL_val_apply (g : GG n A) (a b) : (rG g).val a b = mat g ((ixE n).symm a) ((ixE n).symm b) := rfl
@[simp] theorem reindexGL_val_index (g : GG n A) (a b) : (rG g).val (ixE n a) (ixE n b) = mat g a b := by
  rw [reindexGL_val_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem reindexGL_injective₂ : Function.Injective (rG : GG n A → _) := (rI (ixE n)).injective.comp Subtype.val_injective
theorem continuous_reindexGL₈ [TopologicalSpace A] : Continuous (rG : GG n A → _) := Units.continuous_iff.2
  ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _,
   (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_submatrix (ixE n).symm (ixE n).symm⟩
theorem rG_mapG_eq_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) :
    rG (oddUnitaryMap f hf g) = GeneralLinearGroup.map f (rG g) := rfl
theorem rG_mapG_val_eq_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) :
    (rG (oddUnitaryMap f hf g)).val = (rG g).val.map f := rfl
@[simp] theorem ixE_inl_inl_val (i : Fin n) : (ixE n (.inl (.inl i))).1 = i := rfl
@[simp] theorem index_inl_inr_val (i : Fin n) : (ixE n (.inl (.inr i))).1 = 2 * n - i := rfl
@[simp] theorem index_inr_val (u : Unit) : (ixE n (.inr u)).1 = n := rfl
theorem index_inl_inl_eq_lo (i : Fin n) : ixE n (.inl (.inl i)) = lo n i := rfl
theorem index_inr_eq_mid (u : Unit) : ixE n (.inr u) = mid n := rfl
theorem index_inl_inr_rev_eq_hi (i : Fin n) : ixE n (.inl (.inr i.rev)) = hi n i := Fin.ext (by
  have := i.2; simp [hi]; omega)
theorem borelWeight_eq_sub_index (a : OddUnitaryIndex n) : UnitaryLift.wG (SymplecticTransfer.wtB n) a = (n : ℤ) - (ixE n a).1 := by
  rcases a with (i | i) | i
  · rfl
  · have := i.2
    show (i : ℤ) - n = n - ((2 * n - i : ℕ) : ℤ); omega
  · simp [UnitaryLift.wG]
theorem mem_NG_iff_unitriangular_reindex {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ SymplecticTransfer.UniT (rG g) := by
  rw [OddUnitaryBorelRadical, UnitaryLift.unitaryUnipotentRadical, Subgroup.mem_subgroupOf, SymplecticTransfer.mem_unipotentRadicalGL]
  simp only [SymplecticTransfer.Rad, SymplecticTransfer.UniT, (ixE n).surjective.forall, reindexGL_val_index, borelWeight_eq_sub_index, one_apply, EmbeddingLike.apply_eq_iff_eq, Fin.le_def]
  exact forall₂_congr fun a b => imp_congr (by omega) Iff.rfl
theorem superdiagSum_eq_sum_lo (g : GG n A) : UnitaryLift.whittakerArgument g = ∑ i : Fin n, (rG g).val (lo n i) ⟨i + 1, by omega⟩ := by
  rw [UnitaryLift.whittakerArgument, SymplecticTransfer.supA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, SymplecticTransfer.eA]
  by_cases h : (i : ℕ) + 1 = n
  · rw [if_pos h, one_mul, Finset.sum_eq_zero fun j _ => if_neg (by omega), zero_add, ← reindexGL_val_index]
    exact congrArg _ (Fin.ext h.symm)
  · rw [if_neg h, zero_mul, add_zero, Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm))
      (by simp), if_pos rfl]
    exact (reindexGL_val_index g (.inl (.inl i)) (.inl (.inl ⟨i + 1, by omega⟩))).symm
theorem SG_submatrix_ixE_eq_JA : (OddFormMatrix n A).submatrix (ixE n).symm (ixE n).symm = AntidiagonalMatrix₃ A _ := by
  ext a b
  obtain ⟨a, rfl⟩ := (ixE n).surjective a
  obtain ⟨b, rfl⟩ := (ixE n).surjective b
  simp only [submatrix_apply, Equiv.symm_apply_apply, AntidiagonalMatrix₃, of_apply, Fin.ext_iff, Fin.val_rev]
  rcases a with (i | i) | i <;> rcases b with (j | j) | j <;> simp [OddFormMatrix, EvenFormMatrix, one_apply, Fin.ext_iff] <;> grind
theorem mem_G_iff (g : GL (OddUnitaryIndex n) A) : g ∈ UnitaryLift.UG (OddFormMatrix n A) ↔ rI (ixE n) g ∈ UnitaryLift.UG (AntidiagonalMatrix₃ A (2 * n + 1)) := by
  show _ = _ ↔ g.val.submatrix (ixE n).symm (ixE n).symm * _ * (g.val.submatrix (ixE n).symm (ixE n).symm)ᴴ = _
  rw [← SG_submatrix_ixE_eq_JA, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  exact (reindex (ixE n) (ixE n)).injective.eq_iff.symm
theorem rG_mul_JA_mul_conjTranspose (g : GG n A) : (rG g).val * AntidiagonalMatrix₃ A _ * (rG g).valᴴ = AntidiagonalMatrix₃ A _ := (mem_G_iff g.1).1 g.2
def ofJ (g : GL (Fin (2 * n + 1)) A) (h : g.val * AntidiagonalMatrix₃ A _ * g.valᴴ = AntidiagonalMatrix₃ A _) : GG n A :=
  ⟨(rI (ixE n)).symm g, (mem_G_iff _).2 (by rw [MulEquiv.apply_symm_apply]; exact h)⟩
@[simp] theorem rG_ofJ_eq (g : GL (Fin (2 * n + 1)) A) (h) : rG (ofJ g h) = g := (rI (ixE n)).apply_symm_apply g
theorem mat_unitary_iff_reindexGL_unitary {k : GG n A} : mat k * (mat k)ᴴ = 1 ↔ (rG k).val * (rG k).valᴴ = 1 := by
  rw [reindexGL_val₆, conjTranspose_submatrix, submatrix_mul_equiv, ← submatrix_one_equiv (ixE n).symm]
  exact (reindex (ixE n) (ixE n)).injective.eq_iff.symm
theorem mat_leviElement (a : GL (Fin n) A) : mat (mG a) = fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 := rfl
theorem mat_middleUnitaryElement (ε : unitary A) : mat (anisotropicDiagonalElement ε : GG n A) = fromBlocks 1 0 0 (diagonal fun _ => ε.1) := rfl
theorem middleUnitaryElement_one : (anisotropicDiagonalElement 1 : GG n A) = 1 := Subtype.ext (Units.ext (by
  show mat _ = 1
  rw [mat_middleUnitaryElement]; simp))
def dT (t : Fin n → Aˣ) (e : A) (a : Fin (2 * n + 1)) : A :=
  Sum.elim (Sum.elim (fun i => (t i).val) fun i => star ((t i)⁻¹).val) (fun _ => e) ((ixE n).symm a)
theorem dT_ixE_inl_inl (t : Fin n → Aˣ) (e : A) (i) : dT t e (ixE n (.inl (.inl i))) = t i := by simp [dT]
theorem dT_ixE_inl_inr (t : Fin n → Aˣ) (e : A) (i) : dT t e (ixE n (.inl (.inr i))) = star ((t i)⁻¹).val := by simp [dT]
theorem dT_ixE_inr (t : Fin n → Aˣ) (e : A) (u) : dT t e (ixE n (.inr u)) = e := by simp [dT]
theorem rG_mG_mul_zG_eq_diagonal (t : Fin n → Aˣ) (ε : unitary A) : (rG (mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε)).val = diagonal (dT t ε.1) := by
  have : mat (mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε) =
      diagonal (Sum.elim (Sum.elim (fun i => (t i).val) fun i => star ((t i)⁻¹).val) fun _ => ε.1) := by
    show mat _ * mat _ = _
    rw [mat_leviElement, mat_middleUnitaryElement, ← fromBlocks_diagonal, ← fromBlocks_diagonal, fromBlocks_multiply]
    simp [SymplecticTransfer.dg, diagonal_conjTranspose, Pi.star_def]
  rw [reindexGL_val₆, this, submatrix_diagonal_equiv]; rfl
theorem rG_mG_eq_diagonal (t : Fin n → Aˣ) : (rG (mG (SymplecticTransfer.dg t))).val = diagonal (dT t 1) := by
  have := rG_mG_mul_zG_eq_diagonal t 1
  rwa [middleUnitaryElement_one, mul_one] at this
end gen
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG OddUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH)

section field
variable {R : Type} [NormedField R] {m n : ℕ}
theorem rowHeight_one (k : ℕ) : rh (1 : Matrix (Fin m) (Fin m) R) k = 1 := by
  refine le_antisymm (minorNorm_le zero_le_one fun s => ?_) ?_
  · by_cases h : ∃ σ : Equiv.Perm {i : Fin m // k ≤ i.1}, ∀ j, (σ j).1 = s j
    · obtain ⟨σ, h⟩ := h
      have : (CellEstimates.rowsFrom (1 : Matrix (Fin m) (Fin m) R) k).submatrix id s = submatrix 1 id σ := by
        ext i j; simp [CellEstimates.rowsFrom, one_apply, ← h, Subtype.ext_iff]
      rw [lowerRowsMinor, this, det_permute', det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    · rw [lowerRowsMinor, det_apply, Finset.sum_eq_zero fun σ _ => ?_]
      · simp
      · obtain ⟨j, hj⟩ := not_forall.1 (not_exists.1 h σ)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [CellEstimates.rowsFrom, one_apply, hj]), smul_zero]
  · refine le_trans (le_of_eq ?_) (norm_minor_le_minorSup _ k Subtype.val)
    have : (CellEstimates.rowsFrom (1 : Matrix (Fin m) (Fin m) R) k).submatrix id (Subtype.val : {i : Fin m // k ≤ i.1} → _) = 1 := by
      ext i j; simp [CellEstimates.rowsFrom, one_apply, Subtype.ext_iff]
    rw [lowerRowsMinor, this, det_one, norm_one]
theorem minorSup_eq_one_of_integral_unit [IsUltrametricDist R] {h h' : Matrix (Fin m) (Fin m) R}
    (e : h * h' = 1) (hh : ∀ i j, ‖h i j‖ ≤ 1) (hh' : ∀ i j, ‖h' i j‖ ≤ 1) (k : ℕ) : rh h k = 1 := by
  simpa [rowHeight_one] using minorSup_mul_integral_unit 1 e hh hh' k
theorem minorSup_bounds_of_entries_le (hm : 1 ≤ m) {h h' : Matrix (Fin m) (Fin m) R} {B : ℝ} (hB : 1 ≤ B)
    (e : h * h' = 1) (hh : ∀ i j, ‖h i j‖ ≤ B) (hh' : ∀ i j, ‖h' i j‖ ≤ B) (k : ℕ) :
    rh h k ≤ (m * B) ^ m ∧ 1 ≤ (m * B) ^ m * rh h k := by
  have h1 : (1 : ℝ) ≤ m * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hB
  have h2 : ((m : ℝ) * B) ^ (m - k) ≤ (m * B) ^ m := pow_le_pow_right₀ h1 (Nat.sub_le _ _)
  have a := minorSup_mul_le 1 (zero_le_one.trans hB) hh k
  have b := minorSup_mul_le h (zero_le_one.trans hB) hh' k
  rw [Matrix.one_mul, rowHeight_one, mul_one, ← mul_pow] at a
  rw [e, rowHeight_one, mul_right_comm, ← mul_pow] at b
  exact ⟨a.trans h2, b.trans (mul_le_mul_of_nonneg_right h2 (minorSup_nonneg _ _))⟩
theorem minorSup_unipotent_mul_diagonal_mul {ν : GL (Fin m) R} (hν : SymplecticTransfer.UniT ν) (d : Fin m → R) (k : Matrix (Fin m) (Fin m) R) (j : ℕ) :
    rh (ν.val * diagonal d * k) j = (∏ i : {i : Fin m // j ≤ i.1}, ‖d i.1‖) * rh k j := by
  rw [Matrix.mul_assoc, minorSup_unipotent_mul hν, minorSup_triangular_mul _ _ _ fun i l _ h => diagonal_apply_ne _ h.ne']
  simp
theorem prod_step (f : Fin m → ℝ) (j : Fin m) :
    ∏ i : {i : Fin m // j.1 ≤ i.1}, f i.1 = f j * ∏ i : {i : Fin m // j.1 + 1 ≤ i.1}, f i.1 := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun i : Fin m => j.1 ≤ i.1) (by simp),
    ← Finset.prod_subtype (Finset.univ.filter fun i : Fin m => j.1 + 1 ≤ i.1) (by simp),
    ← Finset.prod_insert (by simp)]
  congr 1; ext i; simp [Fin.ext_iff]; omega
theorem prod_hi (f : Fin (2 * n + 1) → ℝ) :
    ∏ i : {i : Fin (2 * n + 1) // n + 1 ≤ i.1}, f i.1 = ∏ i : Fin n, f (ixE n (.inl (.inr i))) := by
  refine (Fintype.prod_bijective (fun i : Fin n => (⟨ixE n (.inl (.inr i)), by have := i.2; simp; omega⟩ :
    {i : Fin (2 * n + 1) // n + 1 ≤ i.1})) ⟨?_, ?_⟩ _ _
    fun _ => rfl).symm
  · intro a b h
    simpa using h
  · rintro ⟨⟨a, h⟩, h'⟩
    exact ⟨⟨2 * n - a, by simp at h'; omega⟩, Subtype.ext (Fin.ext (by simp; omega))⟩
theorem tau_eq {R : Type} [NormedCommRing R] (a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) : tau n a =
    ∏ i : Fin n, max (rh a (2 * n - i) / rh a (2 * n - i + 1)) (rh a (2 * n - i + 1) / rh a (2 * n - i)) := by
  refine (Finset.prod_bij (fun (i : Fin n) _ => 2 * n - i.1) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro i _; have := i.2; simp; omega
  · intro i _ j _ h; have := i.2; have := j.2; exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_Ioo] at hb
    exact ⟨⟨2 * n - b, by omega⟩, Finset.mem_univ _, by simp; omega⟩
theorem minorSup_div_succ_eq {ν : GL (Fin m) R} (hν : SymplecticTransfer.UniT ν) {d : Fin m → R} (hd : ∀ i, d i ≠ 0)
    (k : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    rh (ν.val * diagonal d * k) j / rh (ν.val * diagonal d * k) (j + 1) = ‖d j‖ * (rh k j / rh k (j + 1)) := by
  have : ∏ i : {i : Fin m // j.1 + 1 ≤ i.1}, ‖d i.1‖ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.2 (hd _)
  rw [minorSup_unipotent_mul_diagonal_mul hν, minorSup_unipotent_mul_diagonal_mul hν, prod_step (fun i => ‖d i‖), mul_assoc, mul_div_assoc, mul_div_mul_left _ _ this]
theorem max_cmp {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ M * y) (h2 : y ≤ M * x) :
    max x x⁻¹ ≤ M * max y y⁻¹ := by
  have hM : 0 < M := (mul_pos_iff_of_pos_right hy).1 (hx.trans_le h1)
  refine max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le))
    (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hM.le))
  rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_le_iff₀ hx, mul_comm]; exact h2
theorem ratio_bd {x y M : ℝ} (hx : x ≤ M ∧ 1 ≤ M * x) (hy : y ≤ M ∧ 1 ≤ M * y) (x0 : 0 < x) (y0 : 0 < y) :
    x / y ≤ M ^ 2 ∧ 1 ≤ M ^ 2 * (x / y) := by
  have hM : 0 < M := x0.trans_le hx.1
  constructor
  · rw [div_le_iff₀ y0]; nlinarith [mul_le_mul_of_nonneg_left hy.2 hM.le]
  · rw [← mul_div_assoc, one_le_div y0]; nlinarith [mul_le_mul_of_nonneg_left hx.2 hM.le]
theorem minorSup_bounded_on_unipotent_mul_compact (hm : 1 ≤ m) {Ω : Set (GL (Fin m) R)} (hΩ : IsCompact Ω) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ ν, SymplecticTransfer.UniT ν → ∀ ω ∈ Ω, ∀ k, C⁻¹ ≤ rh (ν * ω).val k ∧ rh (ν * ω).val k ≤ C := by
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn
    (f := fun g : GL (Fin m) R => ((fun a b => g.val a b, fun a b => (g⁻¹).val a b) : (Fin m → Fin m → R) × (Fin m → Fin m → R)))
    (Units.continuous_val.prodMk Units.continuous_coe_inv).continuousOn
  have h1 : (1 : ℝ) ≤ (m * max 1 B) ^ m :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (le_max_left _ _))
  refine ⟨_, h1, fun ν hν ω hω k => ?_⟩
  have en : ∀ (X : Fin m → Fin m → R) a b, ‖X a b‖ ≤ ‖X‖ := fun X a b =>
    (norm_le_pi_norm _ b).trans (norm_le_pi_norm X a)
  have := minorSup_bounds_of_entries_le hm (le_max_left 1 B) ω.mul_inv
    (fun a b => (en _ a b).trans (((norm_fst_le _).trans (hB ω hω)).trans (le_max_right _ _)))
    (fun a b => (en _ a b).trans (((norm_snd_le _).trans (hB ω hω)).trans (le_max_right _ _))) k
  rw [Units.val_mul, minorSup_unipotent_mul hν]
  exact ⟨by rw [inv_le_iff_one_le_mul₀' (one_pos.trans_le h1)]; exact this.2, this.1⟩
end field
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG OddUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH)

open UnitaryLift (V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ prA)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem qv_conjPlace₂ (w : Pl E) : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv
  congr 1
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm).toEquiv
theorem norm_cL {w u : Pl E} (h : cP w = u) (x : Fv E w) : ‖cL h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)).symm
    rw [SymplecticTransfer.norm_of_val w e, SymplecticTransfer.norm_of_val u (x := cL h x) ((DefiniteUnitaryGroup.valuation_localConj _ h x).trans e), ← h, qv_conjPlace₂]
theorem localConj_toV {w u : Pl E} (h : cP w = u) (x : E) : cL h (toV w x) = toV u (cj E x) := DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h x
theorem norm_toV_conjPlace_conj (w : Pl E) (x : E) : ‖toV (cP w) (cj E x)‖ = ‖toV w x‖ := by rw [← localConj_toV rfl, norm_cL]
theorem norm_toV_conj (w : Pl E) (x : E) : ‖toV w (cj E x)‖ = ‖toV (cP w) x‖ := by
  rw [← localConj_toV (AutomorphyLiftingStatement.cPl_cPl w), norm_cL]
variable {v : V E}
theorem norm_evO_star (w : Ov v) (x : SemilocalCompletion v) : ‖evO w (star x)‖ = ‖evO (cO w) x‖ := norm_cL (AutomorphyLiftingStatement.cPl_cPl w.1) _
theorem cO_involutive_apply (w : Ov v) : cO (cO w) = w := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl w.1)
theorem prod_comp_conjPlaceOver (f : Ov v → ℝ) : ∏ w, f (cO w) = ∏ w, f w := Equiv.prod_comp (Function.Involutive.toPerm _ cO_involutive_apply) f
theorem norm_evO_le₂ (w : Ov v) (x : SemilocalCompletion v) : ‖evO w x‖ ≤ ‖x‖ := norm_le_pi_norm (x : (w : Ov v) → Fv E w.1) w
theorem evO_prA (w : Ov v) (x : AdeleRingProduct E) : evO w (prA v x) = eV w.1 x := rfl
def IsIntegralWithInverse (k : GG n (SemilocalCompletion v)) : Prop := ∀ a b, ‖mat k a b‖ ≤ 1 ∧ ‖mat k⁻¹ a b‖ ≤ 1
theorem unitriangular_map {A B : Type} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B) {ν : GL (Fin m) A} (h : SymplecticTransfer.UniT ν) :
    SymplecticTransfer.UniT (GeneralLinearGroup.map f ν) := fun i j hij => by
  show f (ν.val i j) = _
  rw [h i j hij, one_apply, one_apply, apply_ite f, map_one, map_zero]
theorem IsIntegralWithInverse.rh {k : GG n (SemilocalCompletion v)} (hk : IsIntegralWithInverse k) (w : Ov v) (j : ℕ) : rh ((rG k).val.map (evO w)) j = 1 :=
  minorSup_eq_one_of_integral_unit (h := (rG k).val.map (evO w)) (h' := (rG k⁻¹).val.map (evO w)) (by rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul]; simp)
    (fun _ _ => (norm_evO_le₂ w _).trans (hk _ _).1) (fun _ _ => (norm_evO_le₂ w _).trans (hk _ _).2) j
theorem norm_torusEntry_hi (w : Ov v) (t : Fin n → (SemilocalCompletion v)ˣ) (e) (i) :
    ‖evO w (dT t e (ixE n (.inl (.inr i))))‖ = ‖evO (cO w) (t i).val‖⁻¹ := by
  rw [dT_ixE_inl_inr, norm_evO_star, map_units_inv, norm_inv]
theorem evO_unit_ne_zero (w : Ov v) (x : (SemilocalCompletion v)ˣ) : evO w x.val ≠ 0 := (x.isUnit.map (evO w)).ne_zero
variable {ν k : GG n (SemilocalCompletion v)} (hν : ν ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hk : IsIntegralWithInverse k) (t : Fin n → (SemilocalCompletion v)ˣ) (w : Ov v)
include hν hk
theorem minorSup_iwasawa_eq_prod_norm (j : ℕ) : rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) j =
    ∏ i : {i : Fin (2 * n + 1) // j ≤ i.1}, ‖evO w (dT t 1 i.1)‖ := by
  have := minorSup_unipotent_mul_diagonal_mul (unitriangular_map (evO w) (mem_NG_iff_unitriangular_reindex.1 hν)) (fun i => evO w (dT t 1 i)) ((rG k).val.map (evO w)) j
  rw [hk.rh, mul_one] at this
  rw [← this, map_mul, map_mul, Units.val_mul, Units.val_mul, rG_mG_eq_diagonal, Matrix.map_mul, Matrix.map_mul,
    diagonal_map (map_zero _)]; rfl
theorem minorSup_iwasawa_mid_eq_succ : rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) n =
    rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (n + 1) := by
  have := prod_step (fun i => ‖evO w (dT t 1 i)‖) (ixE n (.inr ()))
  rw [dT_ixE_inr, map_one, norm_one, one_mul] at this
  rw [minorSup_iwasawa_eq_prod_norm hν hk, minorSup_iwasawa_eq_prod_norm hν hk]; exact this
theorem minorSup_iwasawa_step (i : Fin n) : rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (2 * n - i) =
    rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (2 * n - i + 1) * ‖evO (cO w) (t i).val‖⁻¹ := by
  have := prod_step (fun i => ‖evO w (dT t 1 i)‖) (ixE n (.inl (.inr i)))
  rw [norm_torusEntry_hi] at this
  rw [minorSup_iwasawa_eq_prod_norm hν hk, minorSup_iwasawa_eq_prod_norm hν hk]; exact this.trans (mul_comm _ _)
theorem minorSup_iwasawa_eq_inv_norm_det : rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (n + 1) = ‖evO (cO w) (SymplecticTransfer.dg t).val.det‖⁻¹ := by
  rw [minorSup_iwasawa_eq_prod_norm hν hk, prod_hi (fun i => ‖evO w (dT t 1 i)‖)]
  simp only [norm_torusEntry_hi, SymplecticTransfer.dg, det_diagonal, map_prod, norm_prod, Finset.prod_inv_distrib]
theorem tau_fin : tau n ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) =
    ∏ i, max ‖evO (cO w) (t i).val‖ ‖evO (cO w) (t i).val‖⁻¹ := by
  rw [tau_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  have p := (minorSup_pos_of_det_ne_zero (det_map_ne (rG (ν * mG (SymplecticTransfer.dg t) * k)) (evO w)) (2 * n - i + 1)).ne'
  rw [minorSup_iwasawa_step hν hk, mul_div_cancel_left₀ _ p, div_mul_cancel_left₀ p, inv_inv, max_comm]
omit w in
theorem prod_rowHeight_iwasawa_finite : ∏ w : Ov v, rh ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) (n + 1) =
    (∏ w : Ov v, ‖evO w (SymplecticTransfer.dg t).val.det‖)⁻¹ := by
  simp only [minorSup_iwasawa_eq_inv_norm_det hν hk, Finset.prod_inv_distrib]
  rw [prod_comp_conjPlaceOver fun w => ‖evO w (SymplecticTransfer.dg t).val.det‖]
omit w in
theorem prod_tau_fin : ∏ w : Ov v, tau n ((rG (ν * mG (SymplecticTransfer.dg t) * k)).val.map (evO w)) =
    ∏ w : Ov v, ∏ i, max ‖evO w (t i).val‖ ‖evO w (t i).val‖⁻¹ := by
  simp only [tau_fin hν hk]
  exact prod_comp_conjPlaceOver fun w => ∏ i, max ‖evO w (t i).val‖ ‖evO w (t i).val‖⁻¹
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG OddUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH)

section tri
variable {A : Type} [CommRing A] {m : ℕ}
theorem tri_diag {a b : Matrix (Fin m) (Fin m) A} (ha : a.IsUpperTriangular) (hb : b.IsUpperTriangular) (i) :
    (a * b) i i = a i i * b i i := by
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  rcases lt_or_gt_of_ne hj with h | h
  · rw [ha h, zero_mul]
  · rw [hb h, mul_zero]
theorem tri_inv {a a' : Matrix (Fin m) (Fin m) A} (e : a * a' = 1) (h : a.IsUpperTriangular) : a'.IsUpperTriangular := by
  let := invertibleOfRightInverse a a' e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular h
theorem J_conj (M : Matrix (Fin m) (Fin m) A) : AntidiagonalMatrix₃ A m * M * AntidiagonalMatrix₃ A m = M.submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [AntidiagonalMatrix₃, mul_apply, of_apply, submatrix_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.mem_univ, if_true, ← Fin.rev_eq_iff, Finset.sum_ite_eq]
  simp [Fin.rev_eq_iff]
theorem J_sq : AntidiagonalMatrix₃ A m * AntidiagonalMatrix₃ A m = 1 := by
  have := J_conj (1 : Matrix (Fin m) (Fin m) A)
  rwa [Matrix.mul_one, show (Fin.rev : Fin m → _) = Fin.revPerm from rfl, submatrix_one_equiv] at this
theorem J_star [StarRing A] : (AntidiagonalMatrix₃ A m)ᴴ = AntidiagonalMatrix₃ A m := by
  ext i j; simp [AntidiagonalMatrix₃, ← Fin.rev_eq_iff (i := j), eq_comm, apply_ite star]
end tri
variable {m n : ℕ}
theorem exists_iwasawa_pos_diagonal (g : GL (Fin m) ℂ) : ∃ k : GL (Fin m) ℂ, k.val * k.valᴴ = 1 ∧ (g * k).val.IsUpperTriangular ∧
    ∀ i, ∃ r : ℝ, 0 < r ∧ (g * k).val i i = r := by
  obtain ⟨k, hk, hb⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_unitary_mul_upperTriangular g
  have h0 : ∀ i, (g * k).val i i ≠ 0 := fun i => by
    have := det_map_ne (g * k) (RingHom.id ℂ)
    rw [show (g * k).val.map (RingHom.id ℂ) = (g * k).val from rfl, det_of_isUpperTriangular hb] at this
    exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
  have h1 : ∀ i, ((‖(g * k).val i i‖ : ℝ) : ℂ) ≠ 0 := fun i => by simpa only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero] using h0 i
  let s : Fin m → ℂˣ := fun i => Units.mk0 (‖(g * k).val i i‖ / (g * k).val i i) (div_ne_zero (h1 i) (h0 i))
  have e : ∀ i j, (g * (k * SymplecticTransfer.dg s)).val i j = (g * k).val i j * (s j).val := fun i j => by
    rw [← mul_assoc, Units.val_mul]; exact mul_diagonal _ _ _ _
  refine ⟨k * SymplecticTransfer.dg s, (LocalHarmonicAnalysis.FlathNumberField.UG ℂ _).mul_mem hk ?_, fun i j h => by rw [e, hb h, zero_mul],
    fun i => ⟨_, norm_pos_iff.2 (h0 i), by rw [e]; exact mul_div_cancel₀ _ (h0 i)⟩⟩
  show diagonal _ * (diagonal _)ᴴ = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [s, Units.val_mk0, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 i))]
  simp
theorem iwasawa_decomposition_unitary_JA (g : GL (Fin m) ℂ) (hg : g.val * AntidiagonalMatrix₃ ℂ m * g.valᴴ = AntidiagonalMatrix₃ ℂ m) : ∃ b k : GL (Fin m) ℂ, g = b * k ∧
    k.val * k.valᴴ = 1 ∧ k.val * AntidiagonalMatrix₃ ℂ m * k.valᴴ = AntidiagonalMatrix₃ ℂ m ∧ b.val.IsUpperTriangular ∧
    ∃ r : Fin m → ℝ, ∀ i, 0 < r i ∧ b.val i i = r i ∧ r i * r i.rev = 1 := by
  obtain ⟨k, hk, hb, hr⟩ := exists_iwasawa_pos_diagonal g
  choose r r0 hr using hr
  have hk' : (k⁻¹).val * (k⁻¹).valᴴ = 1 := (LocalHarmonicAnalysis.FlathNumberField.UG ℂ _).inv_mem hk
  set c := ((g * k)⁻¹).val with hc
  have ct : c.IsUpperTriangular := tri_inv (g * k).mul_inv hb
  have cd : ∀ i, c i i = ((r i)⁻¹ : ℝ) := fun i => by
    have := tri_diag hb ct i
    rw [hc, Units.mul_inv, one_apply_eq, hr] at this
    rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_right this.symm
  have e1 : (k⁻¹).val = c * g.val := by rw [hc, ← Units.val_mul]; congr 1; group
  have e2 : (k⁻¹).val * AntidiagonalMatrix₃ ℂ m * (k⁻¹).valᴴ = c * AntidiagonalMatrix₃ ℂ m * cᴴ := by
    rw [e1, conjTranspose_mul]
    conv_rhs => rw [← hg]
    simp only [Matrix.mul_assoc]
  set u := (k⁻¹).val * AntidiagonalMatrix₃ ℂ m * (k⁻¹).valᴴ * AntidiagonalMatrix₃ ℂ m with hu
  have e3 : u = c * cᴴ.submatrix Fin.rev Fin.rev := by rw [hu, e2, ← J_conj]; simp only [Matrix.mul_assoc]
  have ct' : (cᴴ.submatrix Fin.rev Fin.rev).IsUpperTriangular := fun i j h => by
    rw [submatrix_apply, conjTranspose_apply, ct (i := j.rev) (j := i.rev) (Fin.rev_lt_rev.2 h), star_zero]
  have ut : u.IsUpperTriangular := e3 ▸ ct.mul ct'
  have uu : u * uᴴ = 1 := by
    simp only [hu, conjTranspose_mul, conjTranspose_conjTranspose, J_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (AntidiagonalMatrix₃ ℂ m) (AntidiagonalMatrix₃ ℂ m), J_sq, Matrix.one_mul, ← Matrix.mul_assoc _ᴴ, mul_eq_one_comm.1 hk',
      Matrix.one_mul, ← Matrix.mul_assoc (AntidiagonalMatrix₃ ℂ m), J_sq, Matrix.one_mul, hk']
  have ut' := tri_inv uu ut
  have ud : ∀ i, u i i = ((r i * r i.rev)⁻¹ : ℝ) := fun i => by
    rw [e3, tri_diag ct ct', submatrix_apply, conjTranspose_apply, cd, cd, RCLike.star_def, Complex.conj_ofReal,
      mul_inv, Complex.ofReal_mul]
  have rr : ∀ i, r i * r i.rev = 1 := fun i => by
    have := tri_diag ut ut' i
    rw [uu, one_apply_eq, conjTranspose_apply, ud, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      eq_comm, Complex.ofReal_eq_one, mul_self_eq_one_iff] at this
    have h := inv_pos.2 (mul_pos (r0 i) (r0 i.rev))
    exact inv_eq_one.1 (this.resolve_right fun e => by linarith)
  have u1 : u = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [one_apply_ne h.ne, ← star_eq_zero]; exact ut' h
    · rw [ud, rr, one_apply_eq]; simp
    · rw [one_apply_ne h.ne', ut h]
  refine ⟨g * k, k⁻¹, by group, hk', ?_, hb, r, fun i => ⟨r0 i, hr i, rr i⟩⟩
  have := congrArg (· * AntidiagonalMatrix₃ ℂ m) u1
  simpa only [hu, Matrix.mul_assoc _ (AntidiagonalMatrix₃ ℂ m) (AntidiagonalMatrix₃ ℂ m), J_sq, Matrix.mul_one, Matrix.one_mul] using this
theorem iwasawa_positive_diagonal (g : GG n ℂ) : ∃ ν ∈ OddUnitaryBorelRadical n ℂ, ∃ (t : Fin n → ℂˣ) (k : GG n ℂ), mat k * (mat k)ᴴ = 1 ∧
    (∀ i, ∃ r : ℝ, 0 < r ∧ (t i).val = r) ∧ g = ν * mG (SymplecticTransfer.dg t) * k := by
  obtain ⟨b, k, e, hk, hJ, hb, r, hr⟩ := iwasawa_decomposition_unitary_JA _ (rG_mul_JA_mul_conjTranspose g)
  let t : Fin n → ℂˣ := fun i => Units.mk0 (r (lo n i)) (Complex.ofReal_ne_zero.2 (hr _).1.ne')
  have hd : ∀ a, dT t 1 a = r a := fun a => by
    obtain ⟨(i | i) | i, rfl⟩ := (ixE n).surjective a
    · exact dT_ixE_inl_inl _ _ _
    · have h := (hr (lo n i)).2.2
      rw [show (lo n i).rev = ixE n (.inl (.inr i)) from Fin.ext (by simp [lo])] at h
      rw [dT_ixE_inl_inr, eq_inv_of_mul_eq_one_right h]; simp [t]
    · have h := hr (ixE n (.inr i))
      rw [show (ixE n (.inr i)).rev = ixE n (.inr i) from Fin.ext (by simp; omega), mul_self_eq_one_iff] at h
      rw [dT_ixE_inr, h.2.2.resolve_right fun e => by linarith [h.1]]; simp
  refine ⟨g * (ofJ k hJ)⁻¹ * (mG (SymplecticTransfer.dg t))⁻¹, mem_NG_iff_unitriangular_reindex.2 fun i j h => ?_, t, ofJ k hJ, mat_unitary_iff_reindexGL_unitary.2 (by rwa [rG_ofJ_eq]),
    fun i => ⟨_, (hr _).1, rfl⟩, by group⟩
  have e1 : (rG (g * (ofJ k hJ)⁻¹ * (mG (SymplecticTransfer.dg t))⁻¹)).val * diagonal (dT t 1) = b.val := by
    rw [← rG_mG_eq_diagonal, ← Units.val_mul, ← map_mul, inv_mul_cancel_right, map_mul, map_inv, rG_ofJ_eq, e, mul_inv_cancel_right]
  have e2 := congrFun (congrFun e1 i) j
  rw [mul_diagonal, hd] at e2
  refine mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (hr j).1.ne') (e2.trans ?_)
  rcases h.eq_or_lt with rfl | h
  · rw [one_apply_eq, one_mul, (hr _).2.1]
  · rw [hb h, one_apply_ne h.ne', zero_mul]
theorem exists_iwasawa_complex_unitary (g : GG n ℂ) : ∃ ν ∈ OddUnitaryBorelRadical n ℂ, ∃ (t : Fin n → ℂˣ) (ε : unitary ℂ) (k : GG n ℂ), mat k * (mat k)ᴴ = 1 ∧
    g = ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k := by
  obtain ⟨ν, hν, t, k, hk, -, e⟩ := iwasawa_positive_diagonal g
  exact ⟨ν, hν, t, 1, k, hk, by rw [middleUnitaryElement_one, mul_one]; exact e⟩
theorem unit_bd {k : GG n ℂ} (hk : mat k * (mat k)ᴴ = 1) (i j : ℕ) :
    rh (rG k).val i / rh (rG k).val j ≤ (((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1)) ^ 2 ∧
    1 ≤ (((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1)) ^ 2 * (rh (rG k).val i / rh (rG k).val j) := by
  have h : rG k ∈ LocalHarmonicAnalysis.FlathNumberField.UG ℂ _ := mat_unitary_iff_reindexGL_unitary.1 hk
  have := minorSup_bounds_of_entries_le (by omega) le_rfl (rG k).mul_inv (LocalHarmonicAnalysis.FlathNumberField.norm_entry_le_one_of_mem_UG h) (LocalHarmonicAnalysis.FlathNumberField.norm_entry_le_one_of_mem_UG (inv_mem h))
  have p := minorSup_pos_of_det_ne_zero (det_map_ne (rG k) (RingHom.id ℂ))
  simp only [mul_one] at this
  exact ratio_bd (this i) (this j) (p i) (p j)
theorem ratioC {ν k : GG n ℂ} (hν : ν ∈ OddUnitaryBorelRadical n ℂ) (t : Fin n → ℂˣ) (ε : unitary ℂ) (j : Fin (2 * n + 1)) :
    rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val j / rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val (j + 1) =
      ‖dT t ε.1 j‖ * (rh (rG k).val j / rh (rG k).val (j + 1)) := by
  rw [mul_assoc ν, map_mul, map_mul, Units.val_mul, Units.val_mul, rG_mG_mul_zG_eq_diagonal]
  refine minorSup_div_succ_eq (mem_NG_iff_unitriangular_reindex.1 hν) (fun a => ?_) _ j
  obtain ⟨(i | i) | i, rfl⟩ := (ixE n).surjective a
  · simp [dT_ixE_inl_inl]
  · simp [dT_ixE_inl_inr]
  · rw [dT_ixE_inr]; exact fun h => by simpa [h] using ε.2.1
theorem exists_rowHeight_le_mul_succ (n : ℕ) : ∃ C : ℝ, ∀ g : GG n ℂ, rh (rG g).val n ≤ C * rh (rG g).val (n + 1) := by
  refine ⟨(((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1)) ^ 2, fun g => ?_⟩
  obtain ⟨ν, hν, t, k, hk, -, e⟩ := iwasawa_positive_diagonal g
  have := ratioC (k := k) hν t 1 (ixE n (.inr ()))
  rw [middleUnitaryElement_one, mul_one, ← e, dT_ixE_inr, index_inr_val, OneMemClass.coe_one, norm_one, one_mul] at this
  exact (div_le_iff₀ (minorSup_pos_of_det_ne_zero (det_map_ne (rG g) (RingHom.id ℂ)) _)).1 (this.trans_le (unit_bd hk _ _).1)
theorem tau_comparable_prod_max_norm (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ν ∈ OddUnitaryBorelRadical n ℂ, ∀ (t : Fin n → ℂˣ) (ε : unitary ℂ) (k : GG n ℂ),
    mat k * (mat k)ᴴ = 1 →
    ∏ i, max ‖(t i).val‖ ‖(t i).val‖⁻¹ ≤ C * tau n (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val ∧
    tau n (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val ≤ C * ∏ i, max ‖(t i).val‖ ‖(t i).val‖⁻¹ := by
  set M := (((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1)) ^ 2
  have M1 : 1 ≤ M := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast Nat.succ_pos _))
  refine ⟨M ^ n, one_le_pow₀ M1, fun ν hν t ε k hk => ?_⟩
  have hM : M ^ n = ∏ i : Fin n, M := by simp
  have key : ∀ i : Fin n, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≤ M * y ∧ y ≤ M * x ∧ max ‖(t i).val‖ ‖(t i).val‖⁻¹ = max x x⁻¹ ∧
      max (rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val (2 * n - i) / rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val (2 * n - i + 1))
      (rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val (2 * n - i + 1) / rh (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)).val (2 * n - i)) =
      max y y⁻¹ := fun i => by
    have h := ratioC (k := k) hν t ε (ixE n (.inl (.inr i)))
    rw [dT_ixE_inl_inr, index_inl_inr_val, norm_star, Units.val_inv_eq_inv_val, norm_inv] at h
    have p := minorSup_pos_of_det_ne_zero (det_map_ne (rG (ν * mG (SymplecticTransfer.dg t) * anisotropicDiagonalElement ε * k)) (RingHom.id ℂ))
    have x0 := inv_pos.2 (norm_pos_iff.2 (t i).ne_zero)
    obtain ⟨a, b⟩ := unit_bd hk (2 * n - i) (2 * n - i + 1)
    refine ⟨_, _, x0, div_pos (p _) (p _), ?_, ?_, by rw [inv_inv, max_comm], by rw [inv_div]; rfl⟩
    · refine le_trans ?_ (congrArg (M * ·) h).ge
      simpa only [mul_one, mul_left_comm M] using mul_le_mul_of_nonneg_left b x0.le
    · refine h.le.trans ?_
      simpa only [mul_comm M] using mul_le_mul_of_nonneg_left a x0.le
  choose x y x0 y0 h1 h2 e1 e2 using key
  simp only [tau_eq, hM, ← Finset.prod_mul_distrib, e1, e2]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => le_max_of_le_left (x0 i).le) fun i _ => max_cmp (x0 i) (y0 i) (h1 i) (h2 i),
    Finset.prod_le_prod₀ (fun i _ => le_max_of_le_left (y0 i).le) fun i _ => max_cmp (y0 i) (x0 i) (h2 i) (h1 i)⟩
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG OddUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH)

open UnitaryLift (cP φK_star eC_map_star prA adeleProjection_star evO V Ov)
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Finset (Pl E)} {n : ℕ}
theorem cj_eq_star (x : E) : cj E x = star x := rfl
def eQ : RationalUnitaryGroup E n ≃* GG n E where
  toFun γ := ofJ γ.1 γ.2
  invFun g := ⟨rG g, rG_mul_JA_mul_conjTranspose g⟩
  left_inv γ := Subtype.ext (rG_ofJ_eq _ _)
  right_inv g := reindexGL_injective₂ (rG_ofJ_eq _ _)
  map_mul' a b := reindexGL_injective₂ ((rG_ofJ_eq _ (a * b).2).trans
    ((congrArg₂ (· * ·) (rG_ofJ_eq _ a.2) (rG_ofJ_eq _ b.2)).symm.trans (map_mul rG _ _).symm))
@[simp] theorem rG_eQ_eq (γ : RationalUnitaryGroup E n) : rG (eQ γ) = γ.1 := rG_ofJ_eq _ γ.2
@[simp] theorem eQ_symm_val (g : GG n E) : (eQ.symm g : RationalUnitaryGroup E n).1 = rG g := rfl
theorem mq_eQ_symm_eq (g : GG n E) : mq (eQ.symm g : RationalUnitaryGroup E n) = (rG g).val := rfl
theorem eQ_mem_NG_iff_unitriangular {γ : RationalUnitaryGroup E n} : eQ γ ∈ OddUnitaryBorelRadical n E ↔ SymplecticTransfer.UniT γ.1 := by rw [mem_NG_iff_unitriangular_reindex, rG_eQ_eq]
theorem superdiagSum_eQ (γ : RationalUnitaryGroup E n) : UnitaryLift.whittakerArgument (eQ γ) = rationalSuperdiagSum γ := by rw [superdiagSum_eq_sum_lo, rG_eQ_eq]; rfl
theorem isLeviEmbedding_leviElement (a : GL (Fin n) E) : IsLeviEmbedding a (eQ.symm (mG a)) := by
  refine ⟨fun i j => reindexGL_val_index (mG a) (.inl (.inl i)) (.inl (.inl j)), fun i j h h' => ?_⟩
  obtain ⟨i, rfl⟩ := (ixE n).surjective i
  obtain ⟨j, rfl⟩ := (ixE n).surjective j
  rw [mq_eQ_symm_eq, reindexGL_val_index, mat_leviElement]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp at h h' ⊢ <;> omega
theorem conjStable_of_conjPlace_mem (hS : ∀ w ∈ S, cP w ∈ S) : CjS S := fun x _ => by
  let c : SymplecticTransfer.Pf E S → SymplecticTransfer.Pf E S := fun v => ⟨cP v.1, fun h => v.2 (AutomorphyLiftingStatement.cPl_cPl v.1 ▸ hS _ h)⟩
  have hc : Function.Involutive c := fun v => Subtype.ext (AutomorphyLiftingStatement.cPl_cPl v.1)
  exact finprod_eq_of_bijective c hc.bijective fun v => norm_toV_conj v.1 x
def grU (S : Finset (Pl E)) (hS : ∀ w ∈ S, cP w ∈ S) (n : ℕ) : SemilocalUnitaryGroup S n where
  G := GG n (AdeleRingProduct E)
  ρ := (oddUnitaryMap (φK E) φK_star).comp eQ.toMonoidHom
  j := rG
  j_cont := continuous_reindexGL₈
  j_ρ γ a b := by
    have : (rG (oddUnitaryMap (φK E) φK_star (eQ γ))).val a b = φK E (mq γ a b) := by rw [rG_mapG_val_eq_map, rG_eQ_eq]; rfl
    exact ⟨congrArg Prod.fst this, fun v _ => congrArg (eV v) this⟩
  mid := let ⟨C, h⟩ := exists_rowHeight_le_mul_succ n; ⟨C, fun g w => h (oddUnitaryMap (eC w) (eC_map_star w) g)⟩
  mm := eQ.symm.toMonoidHom.comp (UnitaryLift.emb.comp UnitaryLift.mH)
  isM := isLeviEmbedding_leviElement
  cjS v hv := ⟨cP v, hS v hv, fun x => (norm_toV_conjPlace_conj v x).symm⟩
variable (hS : ∀ w ∈ S, cP w ∈ S)
theorem adelicDatum_group : (grU S hS n).G = GG n (AdeleRingProduct E) := rfl
@[simp] theorem adelicDatum_rho (γ : RationalUnitaryGroup E n) : (grU S hS n).ρ γ = oddUnitaryMap (φK E) φK_star (eQ γ) := rfl
@[simp] theorem adelicDatum_j (g : GG n (AdeleRingProduct E)) : (grU S hS n).j g = rG g := rfl
@[simp] theorem adelicDatum_levi (a : GL (Fin n) E) : (grU S hS n).mm a = eQ.symm (mG a) := rfl
theorem mapG_leviElement {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] (f : A →+* B)
    (hf : ∀ x, f (star x) = star (f x)) (a : GL (Fin n) A) : oddUnitaryMap f hf (mG a) = mG (GeneralLinearGroup.map f a) :=
  Subtype.ext (Units.ext (by
    show (mat (mG a)).map f = mat (mG _)
    rw [mat_leviElement, mat_leviElement, fromBlocks_map, fromBlocks_map, conjTranspose_map f hf]
    simp only [Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f)]; rfl))
theorem adelicDatum_rho_levi (a : GL (Fin n) E) :
    (grU S hS n).ρ ((grU S hS n).mm a) = mG (GeneralLinearGroup.map (φK E) a) := by
  rw [adelicDatum_rho, adelicDatum_levi, MulEquiv.apply_symm_apply, mapG_leviElement]
theorem adelicDatum_complexMatrix (g : GG n (AdeleRingProduct E)) (w) : (grU S hS n).mC g w = (rG (oddUnitaryMap (eC w) (eC_map_star w) g)).val := rfl
theorem adelicDatum_localMatrix (g : GG n (AdeleRingProduct E)) (v) : (grU S hS n).mS g v = (rG g).val.map (eV v) := rfl
theorem adelicDatum_localMatrix_placeOver (g : GG n (AdeleRingProduct E)) {v : V E} (w : Ov v) :
    (grU S hS n).mS g w.1 = (rG (oddUnitaryMap (prA v) (adeleProjection_star v) g)).val.map (evO w) := rfl
theorem rationalLocalMatrix_placeOver (γ : RationalUnitaryGroup E n) {v : V E} (w : Ov v) :
    mv w.1 γ = (rG (oddUnitaryMap (prA v) (adeleProjection_star v) (oddUnitaryMap (φK E) φK_star (eQ γ)))).val.map (evO w) := by
  rw [rG_mapG_val_eq_map, rG_mapG_val_eq_map, rG_eQ_eq]; rfl
theorem fin_of_cpt {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} (𝒢 : SemilocalUnitaryGroup S n) (w : 𝒢.G → ℂ)
    (h : ∀ v ∈ S, ∃ Ω : Set (GL (Fin (2 * n + 1)) (Fv K v)), IsCompact Ω ∧ ∀ g, w g ≠ 0 →
      ∃ ν, SymplecticTransfer.UniT ν ∧ ∃ ω ∈ Ω, GeneralLinearGroup.map (eV v) (𝒢.j g) = ν * ω) :
    ∃ C, ∀ g, w g ≠ 0 → ∀ v ∈ S, ∀ k, n ≤ k → C⁻¹ ≤ rh (𝒢.mS g v) k ∧ rh (𝒢.mS g v) k ≤ C := by
  have : ∀ v : S, ∃ C : ℝ, 1 ≤ C ∧ ∀ g, w g ≠ 0 → ∀ k, C⁻¹ ≤ rh (𝒢.mS g v) k ∧ rh (𝒢.mS g v) k ≤ C := fun v => by
    obtain ⟨Ω, hΩ, h⟩ := h v.1 v.2
    obtain ⟨C, h1, hC⟩ := minorSup_bounded_on_unipotent_mul_compact (by omega) hΩ
    refine ⟨C, h1, fun g hg k => ?_⟩
    obtain ⟨ν, hν, ω, hω, e⟩ := h g hg
    have := hC ν hν ω hω k
    rwa [← e] at this
  choose C h1 hC using this
  refine ⟨∑ v, C v, fun g hg v hv k _ => ?_⟩
  have l : C ⟨v, hv⟩ ≤ ∑ v, C v := Finset.single_le_sum (fun v _ => zero_le_one.trans (h1 v)) (Finset.mem_univ _)
  exact ⟨(inv_anti₀ (one_pos.trans_le (h1 _)) l).trans (hC ⟨v, hv⟩ g hg k).1, (hC ⟨v, hv⟩ g hg k).2.trans l⟩
theorem fin_of_supp (w : GG n (AdeleRingProduct E) → ℂ) {Ω : Set (GG n (AdeleRingProduct E))} (hΩ : IsCompact Ω)
    (h : ∀ g, w g ≠ 0 → ∃ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∃ ω ∈ Ω, ∃ x : GG n (AdeleRingProduct E),
      (∀ v ∈ S, GeneralLinearGroup.map (eV v) (rG x) = 1) ∧ g = ν * ω * x) :
    ∃ C, ∀ g, w g ≠ 0 → ∀ v ∈ S, ∀ k, n ≤ k →
      C⁻¹ ≤ rh ((grU S hS n).mS g v) k ∧ rh ((grU S hS n).mS g v) k ≤ C := by
  refine fin_of_cpt (grU S hS n) w fun v hv => ⟨(fun g => GeneralLinearGroup.map (eV v) (rG g)) '' Ω,
    hΩ.image (Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_reindexGL₈).matrix_map (LocalHarmonicAnalysis.FlathNumberField.eV_cont v),
      (Units.continuous_coe_inv.comp continuous_reindexGL₈).matrix_map (LocalHarmonicAnalysis.FlathNumberField.eV_cont v)⟩), fun g hg => ?_⟩
  obtain ⟨ν, hν, ω, hω, x, hx, rfl⟩ := h g hg
  refine ⟨_, unitriangular_map (eV v) (mem_NG_iff_unitriangular_reindex.1 hν), _, ⟨ω, hω, rfl⟩, ?_⟩
  show GeneralLinearGroup.map (eV v) (rG (ν * ω * x)) = _
  rw [map_mul, map_mul, map_mul, map_mul, hx v hv, mul_one]
end UnitaryConverseTheorem
end
end
