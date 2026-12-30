import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.FinitelyGenerated
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {p : Adj 2} {f g : G ℝ 2 → ℂ} {e : Fin 2 → ℕ} {u : Fin 2 → ℂ}
def cf (p : Adj 2) (f : G ℝ 2 → ℂ) (m : ℤ) : ℂ := Fc p m f 1
def CorootMatrix (p : Adj 2) : MM 2 := single p.a p.a 1 - single p.b p.b 1
theorem ip (V : MM 2) : IsAdjacentParabolicShape p V := fun i j h c => by
  have := p.h
  exact absurd (by constructor <;> (apply Fin.ext; omega)) c
theorem ab (p : Adj 2) : p.a = 0 ∧ p.b = 1 := by
  have := p.h
  constructor <;> (apply Fin.ext; simp; have := p.a.2; have := p.b.2; omega)
theorem cf_lD_JJ (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (m : ℤ) : cf p (lD (RotationGenerator₂ p) f) m = (Lam p u (RotationGenerator₂ p) + m * I) * cf p f m := by
  have := Fc_three_term_formula (p := p) h (ip (RotationGenerator₂ p)) 1 m
  have ne := p.ne
  simp [zp, RotationGenerator₂, single_apply, ne, ne.symm] at this
  simp only [cf, RotationGenerator₂]
  rw [this]; ring
theorem fourierCoeff_lieDeriv_coroot (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (m : ℤ) : cf p (lD (CorootMatrix p) f) m = Lam p u (CorootMatrix p) * cf p f m +
    (u p.a - u p.b - 1 + m) / 2 * cf p f (m - 2) + (u p.a - u p.b - 1 - m) / 2 * cf p f (m + 2) := by
  have := Fc_three_term_formula (p := p) h (ip (CorootMatrix p)) 1 m
  have ne := p.ne
  simp [zp, CorootMatrix, single_apply, ne, ne.symm] at this
  simp only [cf, CorootMatrix]
  rw [this]; ring
theorem fourierCoeff_sub (h : SmoothG f) (h' : SmoothG g) (m) : cf p (f - g) m = cf p f m - cf p g m := Fc_sub_of_smooth h h' m 1
theorem fourierCoeff_smul₂ (c : ℂ) (m) : cf p (c • f) m = c * cf p f m := Fc_const_smul c m 1
theorem fourierComponent_apply_diagonal (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {t : G ℝ 2} (ht : t ∈ MaximalCompactGL ℝ 2) (b : t.val.BlockTriangular id)
    (s : t.val p.a p.a * t.val p.b p.b = 1) (m) : Fc p m f t = (∏ c, (t.val c c : ℂ) ^ e c) * cf p f m := by
  rw [cf, Fc, Fc, ← FI_const_mul]; congr 1; funext θ
  rw [rr_mul_of_mem_KK ht b, s, one_mul, PR_apply_mul_of_mem_KK h ht b, mul_one]
theorem Fc_eq_prod_mul_cf_neg (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {t : G ℝ 2} (ht : t ∈ MaximalCompactGL ℝ 2) (b : t.val.BlockTriangular id)
    (s : t.val p.a p.a * t.val p.b p.b = -1) (m) : Fc p m f t = (∏ c, (t.val c c : ℂ) ^ e c) * cf p f (-m) := by
  rw [cf, Fc, Fc, ← FI_comp_neg (sl_per p f 1), ← FI_const_mul]; congr 1; funext θ
  rw [rr_mul_of_mem_KK ht b, s, PR_apply_mul_of_mem_KK h ht b, mul_one]; simp
theorem K_dec (p : Adj 2) {k : G ℝ 2} (hk : k ∈ MaximalCompactGL ℝ 2) : ∃ α : ℝ, ∃ t ∈ MaximalCompactGL ℝ 2, t.val.BlockTriangular id ∧ k = rr p α * t := by
  obtain ⟨a0, b1⟩ := ab p
  have kk := mem_unitaryMaximalCompact.1 hk
  have i : k.valᴴ * k.val = 1 := kk
  have n1 : (k.val 0 0) ^ 2 + (k.val 1 0) ^ 2 = 1 := by
    have := congrFun₂ i 0 0
    simpa [mul_apply, Fin.sum_univ_two, sq] using this
  let z : ℂ := ⟨k.val 0 0, -k.val 1 0⟩
  have nz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z]; nlinarith
  have c : Real.cos (arg z) = k.val 0 0 := by
    rw [Complex.cos_arg (by intro e; simp [e] at nz), nz]; simp [z]
  have s : Real.sin (arg z) = -k.val 1 0 := by
    rw [Complex.sin_arg, nz]; simp [z]
  refine ⟨arg z, rr p (-arg z) * k, mul_mem (planeRotation_mem_maximalCompactGL p _) hk, fun x y l => ?_, ?_⟩
  · have l' : y < x := l
    have x1 : x = 1 := by omega
    have y0 : y = 0 := by omega
    subst x1 y0
    rw [Units.val_mul, rr_val_eq_rot, rot_l p]
    simp [a0, b1, Real.cos_neg, Real.sin_neg, c, s]
    ring
  · rw [← mul_assoc, ← planeRotation_add]; simp [planeRotation_zero]
theorem vanishes_of_fourierCoeff_eq_zero (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {m : ℤ} (a : cf p f m = 0) (b : cf p f (-m) = 0) : Van p m f := fun k hk => by
  obtain ⟨α, t, ht, tb, rfl⟩ := K_dec p hk
  rw [Fc_rr_mul]
  rcases (diagonal_sign_of_maximalCompact_triangular ht tb).2 p.a with x | x <;> rcases (diagonal_sign_of_maximalCompact_triangular ht tb).2 p.b with y | y
  · rw [fourierComponent_apply_diagonal h ht tb (by simp [x, y]), a]; simp
  · rw [Fc_eq_prod_mul_cf_neg h ht tb (by simp [x, y]), b]; simp
  · rw [Fc_eq_prod_mul_cf_neg h ht tb (by simp [x, y]), b]; simp
  · rw [fourierComponent_apply_diagonal h ht tb (by simp [x, y]), a]; simp
theorem eq_zero_of_forall_fourierCoeff_eq_zero (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (a : ∀ m, cf p f m = 0) : f = 0 := van_zero (p := p) h fun m => vanishes_of_fourierCoeff_eq_zero h (a _) (a _)
end InducedModule.DiscreteSeriesFourierCoeff
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {p : Adj 2} {f g : G ℝ 2 → ℂ} {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {N : Submodule ℂ (G ℝ 2 → ℂ)}
def Has (p : Adj 2) (N : Submodule ℂ (G ℝ 2 → ℂ)) (m : ℤ) : Prop := ∃ f ∈ N, cf p f m ≠ 0
theorem kill (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) (S : Finset ℤ) {f} (hf : f ∈ N) :
    ∃ f' ∈ N, ∀ m, cf p f' m = (∏ t ∈ S, ((m : ℂ) - t)) * cf p f m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp⟩
  | insert t S ht ih =>
    obtain ⟨f', h, c⟩ := ih
    have l := (gk f' h).2.2.2 (RotationGenerator₂ p)
    refine ⟨(-I) • (lD (RotationGenerator₂ p) f' - (Lam p u (RotationGenerator₂ p) + t * I) • f'),
      N.smul_mem _ (N.sub_mem l (N.smul_mem _ h)), fun m => ?_⟩
    rw [fourierCoeff_smul₂, fourierCoeff_sub (gk _ l).1 (smoothG_smul _ (gk _ h).1), fourierCoeff_smul₂, cf_lD_JJ (le h), Finset.prod_insert ht, c]
    have := I_sq
    linear_combination (-(((m : ℂ) - t) * (∏ t ∈ S, ((m : ℂ) - t)) * cf p f m)) * this
theorem pure (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) {m : ℤ} (h : Has p N m) :
    ∃ f ∈ N, cf p f m ≠ 0 ∧ ∀ m', m' ≠ m → cf p f m' = 0 := by
  classical
  obtain ⟨f, hf, c⟩ := h
  obtain ⟨B, hB⟩ := van_big (p := p) (le hf).1 (le hf).2.1
  obtain ⟨f', h', k⟩ := kill (p := p) le gk ((Finset.Icc (-|B|) |B|).erase m) hf
  refine ⟨f', h', ?_, fun m' x => ?_⟩
  · rw [k]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t ht => ?_) c
    rw [sub_ne_zero]
    exact fun y => (Finset.mem_erase.1 ht).1 (Int.cast_injective y).symm
  · rw [k]
    by_cases l : B < |m'|
    · have : cf p f m' = 0 := hB m' l 1 (one_mem _)
      rw [this, mul_zero]
    · have q : m' ∈ (Finset.Icc (-|B|) |B|).erase m := Finset.mem_erase.2 ⟨x, Finset.mem_Icc.2 (by
        have := abs_le.1 (not_lt.1 l)
        have := le_abs_self B
        omega)⟩
      have z : ∏ t ∈ (Finset.Icc (-|B|) |B|).erase m, ((m' : ℂ) - t) = 0 := Finset.prod_eq_zero q (sub_self _)
      rw [z, zero_mul]
theorem up (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) {m : ℤ} (h : Has p N m) (c : u p.a - u p.b + 1 + m ≠ 0) : Has p N (m + 2) := by
  obtain ⟨f, hf, a, b⟩ := pure le gk h
  refine ⟨_, (gk f hf).2.2.2 (CorootMatrix p), ?_⟩
  rw [fourierCoeff_lieDeriv_coroot (le hf), b (m + 2) (by omega), b (m + 2 + 2) (by omega), add_sub_cancel_right]
  simp only [mul_zero, zero_add, add_zero]
  refine mul_ne_zero (div_ne_zero ?_ two_ne_zero) a
  push_cast
  intro z; exact c (by linear_combination z)
theorem down (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) {m : ℤ} (h : Has p N m) (c : u p.a - u p.b + 1 - m ≠ 0) : Has p N (m - 2) := by
  obtain ⟨f, hf, a, b⟩ := pure le gk h
  refine ⟨_, (gk f hf).2.2.2 (CorootMatrix p), ?_⟩
  rw [fourierCoeff_lieDeriv_coroot (le hf), b (m - 2) (by omega), b (m - 2 - 2) (by omega), sub_add_cancel]
  simp only [mul_zero, zero_add, add_zero]
  refine mul_ne_zero (div_ne_zero ?_ two_ne_zero) a
  push_cast
  intro z; exact c (by linear_combination z)
def dd : G ℝ 2 := GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, -1]) (by simp [det_diagonal, Fin.prod_univ_two])
theorem reflection_val_eq_diagonal : dd.val = diagonal ![1, -1] := rfl
theorem dd_mem_KK : dd ∈ MaximalCompactGL ℝ 2 := mem_unitaryMaximalCompact.2 (by
  rw [reflection_val_eq_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; fin_cases i <;> simp)
theorem dd_blockTriangular : dd.val.BlockTriangular id := fun i j (l : j < i) => by
  rw [reflection_val_eq_diagonal, diagonal_apply_ne _ l.ne']
theorem refl (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) {m : ℤ} (h : Has p N m) : Has p N (-m) := by
  obtain ⟨f, hf, c⟩ := h
  obtain ⟨a0, b1⟩ := ab p
  refine ⟨_, (gk f hf).2.2.1 dd dd_mem_KK, ?_⟩
  have : cf p (rt dd f) (-m) = Fc p (-m) f dd := by simp [cf, Fc, rt]
  rw [this, Fc_eq_prod_mul_cf_neg (le hf) dd_mem_KK dd_blockTriangular (by simp [reflection_val_eq_diagonal, a0, b1]), neg_neg]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ ?_) c
  fin_cases t <;> simp [reflection_val_eq_diagonal]
theorem ne_has (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) {f} (hf : f ∈ N) (z : f ≠ 0) : ∃ m, Has p N m := by
  by_contra! H
  exact z (eq_zero_of_forall_fourierCoeff_eq_zero (p := p) (le hf) fun m => by
    by_contra c; exact H m ⟨f, hf, c⟩)
end InducedModule.DiscreteSeriesFourierCoeff
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {p : Adj 2} {f g : G ℝ 2 → ℂ} {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {N : Submodule ℂ (G ℝ 2 → ℂ)}
  {D : Set (Adj 2)} {κ : Adj 2 → ℕ} {k : ℕ}
theorem adj_eq (q p : Adj 2) : q = p := by
  cases q with | mk a b h =>
  cases p with | mk a' b' h' =>
  have := ab ⟨a, b, h⟩
  have := ab ⟨a', b', h'⟩
  simp_all
theorem cs (hs : u p.a - u p.b = k) (m : ℤ) : u p.a - u p.b + 1 + m = ((k + 1 + m : ℤ) : ℂ) := by
  rw [hs]; push_cast; ring
theorem cd (hs : u p.a - u p.b = k) (m : ℤ) : u p.a - u p.b + 1 - m = ((k + 1 - m : ℤ) : ℂ) := by
  rw [hs]; push_cast; ring
theorem to_low (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) (hs : u p.a - u p.b = k) :
    ∀ j : ℕ, Has p N (k + 1 + 2 * j) → Has p N (k + 1)
  | 0, h => by simpa using h
  | j + 1, h => to_low le gk hs j (by
    have := down le gk h (by rw [cd hs]; exact Int.cast_ne_zero.2 (by push_cast; omega))
    convert this using 1; push_cast; ring)
theorem to_up (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) (hs : u p.a - u p.b = k) {m : ℤ} (m0 : 0 ≤ m) (h : Has p N m) :
    ∀ j : ℕ, Has p N (m + 2 * j)
  | 0 => by simpa using h
  | j + 1 => by
    have := up le gk (to_up le gk hs m0 h j) (by rw [cs hs]; exact Int.cast_ne_zero.2 (by omega))
    convert this using 1; push_cast; ring
theorem lt_abs_and_even_of_fourierCoeff_ne_zero (hg : Good e u D κ) (hp : p ∈ D) (hk : κ p = k) (h : f ∈ PD e u D κ) {m : ℤ} (c : cf p f m ≠ 0) :
    (k : ℤ) < |m| ∧ Even (m + (k + 1)) := by
  obtain ⟨hs, o⟩ := hg p hp
  rw [hk] at o
  constructor
  · by_contra l
    exact c (h.2 p hp m (by rw [hk]; omega) 1 (one_mem _))
  · by_contra l
    refine c (par_van (p := p) h.1 ?_ 1 (one_mem _))
    obtain ⟨t, ht⟩ := o
    rw [Int.even_iff] at l
    rw [Int.odd_iff]
    omega
theorem has_all (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gk : IsGK N) (hs : u p.a - u p.b = k) {m₀ m : ℤ} (h : Has p N m₀) (l₀ : (k : ℤ) < |m₀|)
    (e₀ : Even (m₀ + (k + 1))) (l : (k : ℤ) < |m|) (e₁ : Even (m + (k + 1))) : Has p N m := by
  have pos : ∃ t : ℤ, (k : ℤ) < t ∧ Even (t + (k + 1)) ∧ Has p N t := by
    rcases le_total 0 m₀ with a | a
    · exact ⟨m₀, by rwa [abs_of_nonneg a] at l₀, e₀, h⟩
    · refine ⟨-m₀, by rwa [abs_of_nonpos a] at l₀, ?_, refl le gk h⟩
      rw [Int.even_iff] at e₀ ⊢; omega
  obtain ⟨t, lt, et, ht⟩ := pos
  rw [Int.even_iff] at et
  have low : Has p N (k + 1) := to_low le gk hs ((t - k - 1) / 2).toNat (by
    convert ht using 1
    omega)
  have key : ∀ t : ℤ, (k : ℤ) < t → (t + (k + 1)) % 2 = 0 → Has p N t := fun t a b => by
    have := to_up le gk hs (m := k + 1) (by omega) low ((t - k - 1) / 2).toNat
    convert this using 1
    omega
  rw [Int.even_iff] at e₁
  rcases le_total 0 m with a | a
  · exact key m (by rwa [abs_of_nonneg a] at l) e₁
  · have := refl le gk (key (-m) (by rwa [abs_of_nonpos a] at l) (by omega))
    simpa using this
theorem span_N (le : N ≤ PD e u D κ) (h : ∀ t, (∃ g ∈ PD e u D κ, cf p g t ≠ 0) → Has p N t) (gk : IsGK N) (T : Finset ℤ) :
    ∀ g ∈ PD e u D κ, (∀ m, m ∉ T → cf p g m = 0) → g ∈ N := by
  classical
  have le' : N ≤ PrincipalSeriesSubmodule₂ (ch e u) := fun _ x => (le x).1
  induction T using Finset.induction_on with
  | empty =>
    intro g hg z
    rw [eq_zero_of_forall_fourierCoeff_eq_zero (p := p) hg.1 fun m => z m (by simp)]
    exact zero_mem _
  | insert t T ht ih =>
    intro g hg z
    by_cases c : cf p g t = 0
    · exact ih g hg fun m a => by
        by_cases x : m = t
        · rw [x, c]
        · exact z m (by simp [x, a])
    · obtain ⟨f, hf, a, b⟩ := pure le' gk (h t ⟨g, hg, c⟩)
      have s : SmoothG g := hg.1.1
      have sf := (gk f hf).1
      have := ih (g - (cf p g t / cf p f t) • f) (sub_mem hg ((PD e u D κ).smul_mem _ (le hf))) fun m x => by
        rw [fourierCoeff_sub s (smoothG_smul _ sf), fourierCoeff_smul₂]
        by_cases y : m = t
        · rw [y]; field_simp; ring
        · rw [b m y, z m (by simp [y, x])]; simp
      simpa using add_mem this (N.smul_mem (cf p g t / cf p f t) hf)
theorem eq_discreteSubmodule_of_isGK_of_ne_zero (hg : Good e u D κ) (hp : p ∈ D) (le : N ≤ PD e u D κ) (gk : IsGK N) {f} (hf : f ∈ N) (z : f ≠ 0) :
    N = PD e u D κ := by
  have le' : N ≤ PrincipalSeriesSubmodule₂ (ch e u) := fun _ x => (le x).1
  have hs := (hg p hp).1
  obtain ⟨m₀, h₀⟩ := ne_has (p := p) le' hf z
  obtain ⟨f₀, a, b⟩ := id h₀
  obtain ⟨l₀, e₀⟩ := lt_abs_and_even_of_fourierCoeff_ne_zero (k := κ p) hg hp rfl (le a) b
  refine _root_.le_antisymm le fun g hg' => ?_
  obtain ⟨B, hB⟩ := van_big (p := p) hg'.1.1 hg'.1.2.1
  refine span_N (p := p) le (fun t ⟨g, x, y⟩ => ?_) gk (Finset.Icc (-|B|) |B|) g hg' fun m x => ?_
  · obtain ⟨l, e₁⟩ := lt_abs_and_even_of_fourierCoeff_ne_zero (k := κ p) hg hp rfl x y
    exact has_all le' gk hs h₀ l₀ e₀ l e₁
  · refine hB m ?_ 1 (one_mem _)
    by_contra c
    have := abs_le.1 (not_lt.1 c)
    have := le_abs_self B
    exact x (Finset.mem_Icc.2 (by omega))
theorem discreteSubmodule_ne_bot (hg : Good e u D κ) (hp : p ∈ D) (ne : PrincipalSeriesSubmodule₂ (ch e u) ≠ ⊥) : PD e u D κ ≠ ⊥ := by
  have hs := (hg p hp).1
  obtain ⟨f, hf, z⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨m, hm⟩ := ne_has (p := p) le_rfl hf z
  have gk : IsGK (PrincipalSeriesSubmodule₂ (ch e u)) := isGK_PR
  have pos : ∃ t : ℤ, 0 ≤ t ∧ Has p (PrincipalSeriesSubmodule₂ (ch e u)) t := by
    rcases le_total 0 m with a | a
    · exact ⟨m, a, hm⟩
    · exact ⟨-m, by omega, refl le_rfl gk hm⟩
  obtain ⟨t, t0, ht⟩ := pos
  obtain ⟨g, hg', a, b⟩ := pure le_rfl gk (to_up le_rfl gk hs t0 ht (κ p + 1))
  have : g ∈ PD e u D κ := ⟨hg', fun q hq m x => by
    rw [adj_eq q p] at x ⊢
    have y := abs_le.1 x
    exact vanishes_of_fourierCoeff_eq_zero hg' (b _ (by push_cast; omega)) (b _ (by push_cast; omega))⟩
  intro e0
  rw [e0, Submodule.mem_bot] at this
  exact a (by rw [this]; simp [cf, Fc, CircleFourierIntegral])
end InducedModule.DiscreteSeriesFourierCoeff
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
def Nice (φ : G ℝ n → ℂ) : Prop := SmoothG φ ∧ IsRightTranslationFinite (MaximalCompactGL ℝ n) φ
def co (a b : Fin n) (g : G ℝ n) : ℂ := ((g.val a b : ℝ) : ℂ)
theorem nice_one : Nice (1 : G ℝ n → ℂ) := ⟨smoothG_const 1, finiteUnder_of_rightTranslate_mem (ℂ ∙ (1 : G ℝ n → ℂ)) fun k _ => Submodule.mem_span_singleton.2
  ⟨1, funext fun x => by simp [rt]⟩⟩
theorem nice_mul {φ ψ : G ℝ n → ℂ} (a : Nice φ) (b : Nice ψ) : Nice (φ * ψ) := ⟨smoothG_mul a.1 b.1, LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder a.2 b.2⟩
theorem nice_pow {φ : G ℝ n → ℂ} (a : Nice φ) : ∀ j : ℕ, Nice (φ ^ j)
  | 0 => by simpa using nice_one
  | j + 1 => by rw [pow_succ]; exact nice_mul (nice_pow a j) a
theorem nice_prod {ι : Type} (s : Finset ι) {φ : ι → G ℝ n → ℂ} (a : ∀ i, Nice (φ i)) : Nice (∏ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nice_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact nice_mul (a i) ih
theorem nice_co (a b : Fin n) : Nice (co a b) := by
  refine ⟨⟨fun x => ((x a b : ℝ) : ℂ), ?_, fun _ => rfl⟩, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_apply_apply ℝ ℝ a b))).contDiffOn
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun c : Fin n => co a c)) := .span_of_finite ℂ (Set.finite_range _)
    refine finiteUnder_of_rightTranslate_mem (Submodule.span ℂ (Set.range fun c : Fin n => co a c)) fun k _ => ?_
    have : rt k (co a b) = ∑ c, ((k.val c b : ℝ) : ℂ) • co a c := by
      funext g
      simp [rt, co, Matrix.mul_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
def DiagonalMonomial (e : Fin n → ℕ) : G ℝ n → ℂ := ∏ a, co a a ^ e a
theorem diagonalMonomial_apply (e : Fin n → ℕ) (g) : DiagonalMonomial e g = ∏ a, ((g.val a a : ℝ) : ℂ) ^ e a := by
  simp [DiagonalMonomial, Finset.prod_apply, co]
theorem nice_FF (e : Fin n → ℕ) : Nice (DiagonalMonomial e) := nice_prod _ fun a => nice_pow (nice_co a a) _
theorem principalSeries_ne_bot (e : Fin n → ℕ) (u : Fin n → ℂ) : PrincipalSeriesSubmodule₂ (ch e u) ≠ ⊥ := by
  obtain ⟨f, -, k, -, h⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := ℝ) n).2.2 (ch e u) (DiagonalMonomial e) (fun a => qc _ _) fun t ht tb k hk => by
    obtain ⟨d, s⟩ := diagonal_sign_of_maximalCompact_triangular ht tb
    simp only [diagonalMonomial_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have : (t * k).val a a = t.val a a * k.val a a := by
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a (fun y _ x => by simp [d a y x.symm]) (by simp)]
    rw [this, ch, realCharacter_of_eq_one_or_neg_one _ _ (s a)]
    push_cast; rw [mul_pow]
  have hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u) := h (nice_FF e).1 (by
    have fd := (nice_FF e).2
    unfold IsRightTranslationFinite at fd
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k (DiagonalMonomial e)) '' (MaximalCompactGL ℝ n : Set (G ℝ n)))).map
      (LinearMap.funLeft ℂ ℂ (Subtype.val : MaximalCompactGL ℝ n → G ℝ n))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨rt k.1 (DiagonalMonomial e), Submodule.subset_span ⟨k.1, k.2, rfl⟩, rfl⟩)
  intro e0
  rw [e0, Submodule.mem_bot] at hf
  have := k 1 (one_mem _)
  rw [hf, diagonalMonomial_apply] at this
  simp at this
end InducedModule.DiscreteSeriesFourierCoeff
end
end
