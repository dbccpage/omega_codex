import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.GrowthLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolynomialBoundProducts
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem base (h2 : St_r2) (χ : ℕ → ℝˣ → ℂ) (c : ℕ) (hc : ∀ i t, ‖χ i t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ c)
    (f : GL (Fin n) ℝ → ℂ) (hI : Ind χ f) (B : ℝ) (hB : ∀ x, transposeInverse₃ x = x → ‖f x‖ ≤ B) (g : GL (Fin n) ℝ) (C : ℝ)
    (hg : HasEntriesBoundedBy C g) (x : GL (Fin n) ℝ) (hx : transposeInverse₃ x = x) : ‖f (x * g)‖ ≤ ((n * (n * C)) ^ (c + n)) ^ n * B := by
  obtain ⟨y, t, x', hy, hx', e, ht⟩ := (h2 n).2.2 (x * g) _ (entryBound_mul₄ x g C ((h2 n).2.1 x hx) hg)
  rw [e, hI y t x' hy, norm_mul, norm_prod]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x' hx')
  refine mul_le_mul ?_ (hB x' hx') (norm_nonneg _) ?_
  · refine (Finset.prod_le_prod₀ (g := fun _ => ((n : ℝ) * (n * C)) ^ (c + n)) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans (by simp)
    have hp : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
    have h0 : 0 ≤ max ‖(t i).val‖ ‖(t i).val‖⁻¹ := hp.le.trans (le_max_left _ _)
    rw [norm_mul, pow_add, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    refine mul_le_mul ((hc _ _).trans (pow_le_pow_left₀ h0 (ht i) c)) ?_ (Real.rpow_nonneg hp.le _) (pow_nonneg (h0.trans (ht i)) _)
    refine rpow_bd _ _ _ n hp ?_ (ht i)
    have hi : ((i.val : ℝ)) + 1 ≤ n := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hp : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
      exact pow_nonneg (pow_nonneg ((hp.le.trans (le_max_left _ _)).trans (ht i)) _) _

theorem derivBound_mono {N M : ℕ} (h : N ≤ M) {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (hp : HasOrthogonalDerivativeBound M f B) : HasOrthogonalDerivativeBound N f B :=
  fun w hw => hp w (hw.trans h)

theorem invTranspose_one_real : transposeInverse₃ (1 : GL (Fin n) ℝ) = 1 := by
  apply Units.ext; simp [transposeInverse₃]

theorem derivBound_nonneg {N : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (hp : HasOrthogonalDerivativeBound N f B) : 0 ≤ B :=
  (norm_nonneg _).trans (hp [] (Nat.zero_le _) 1 invTranspose_one_real)

theorem step (h1 : St_r1) (h2 : St_r2) (χ : ℕ → ℝˣ → ℂ) (hχ : Mod χ) (N : ℕ) : ∃ (A : ℝ) (r : ℕ), 0 ≤ A ∧
    ∀ f : GL (Fin n) ℝ → ℂ, Ind χ f → IsSmoothOnRealGroup f → ∀ (B : ℝ) (g : GL (Fin n) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasOrthogonalDerivativeBound N f B →
      HasOrthogonalDerivativeBound N (fun x : GL (Fin n) ℝ => f (x * g)) (A * C ^ r * B) := by
  induction N with
  | zero =>
    obtain ⟨c, hc⟩ := hχ
    refine ⟨((n : ℝ) * n) ^ ((c + n) * n), (c + n) * n, by positivity, fun f hI _ B g C _ hg hp w hw x hx => ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    have := base h2 χ c hc f hI B (fun x hx => hp [] le_rfl x hx) g C hg x hx
    rw [← pow_mul, ← mul_assoc, mul_pow] at this
    exact this
  | succ N ih =>
    obtain ⟨A, r, hA, ih⟩ := ih
    refine ⟨((n : ℝ) * n + 1) * A, r + 2, by positivity, fun f hI hf B g C hC hg hp w hw x hx => ?_⟩
    have hB0 := derivBound_nonneg hp
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hT : 0 ≤ A * C ^ r * B := by positivity
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    rcases List.eq_nil_or_concat w with rfl | ⟨w', q, rfl⟩
    · refine (ih f hI hf B g C hC hg (derivBound_mono (Nat.le_succ N) hp) [] (Nat.zero_le _) x hx).trans ?_
      have : ((n : ℝ) * n + 1) * A * C ^ (r + 2) * B = ((n : ℝ) * n + 1) * C ^ 2 * (A * C ^ r * B) := by ring
      rw [this]
      refine le_mul_of_one_le_left hT ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
      nlinarith
    · have hw' : w'.length ≤ N := by simpa using hw
      have E : wd [q] (fun x : GL (Fin n) ℝ => f (x * g)) =
          ∑ p : Fin n × Fin n, ((g.inv p.1 q.1 * g.val q.2 p.2 : ℝ) : ℂ) • (fun x : GL (Fin n) ℝ => wd [p] f (x * g)) := by
        funext z
        rw [((h1 n f hf).2.2.2.1 q).2.2 g z, Finset.sum_apply, Fintype.sum_prod_type]
        rfl
      have S : ∀ p : Fin n × Fin n, IsSmoothOnRealGroup (fun x : GL (Fin n) ℝ => wd [p] f (x * g)) := fun p =>
        (h1 n _ ((h1 n f hf).2.2.2.1 p).1).2.1 g
      rw [List.concat_eq_append, wd_concat, E, (wd_sum h1 _ _ _ S).2 w', Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => C ^ 2 * (A * C ^ r * B)) fun p _ => ?_).trans ?_
      · rw [Pi.smul_apply, norm_smul, Complex.norm_real, norm_mul, pow_two]
        refine mul_le_mul (mul_le_mul (hg _ _).2 (hg _ _).1 (norm_nonneg _) hC0) ?_ (norm_nonneg _) (by positivity)
        refine ih (wd [p] f) (((h1 n f hf).2.2.2.1 p).2.1 χ hI) ((h1 n f hf).2.2.2.1 p).1 B g C hC hg ?_ w' hw' x hx
        intro u hu z hz
        rw [← wd_concat]
        exact hp _ (by simpa using hu) z hz
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        have : ((n : ℝ) * n + 1) * A * C ^ (r + 2) * B = (n : ℝ) * n * (C ^ 2 * (A * C ^ r * B)) + C ^ 2 * (A * C ^ r * B) := by ring
        rw [this]
        have : 0 ≤ C ^ 2 * (A * C ^ r * B) := by positivity
        linarith

theorem main : St_r1 → St_r2 → InducedDerivativeBounds := by
  intro h1 h2 n χ N hχ
  obtain ⟨A, r, _, h⟩ := step (n := n) h1 h2 χ hχ N
  exact ⟨A, r, fun f hI hf => ⟨exB h1 h2 N f hf, fun B g C hC hg hp => h f hI hf B g C hC hg hp⟩⟩

end GeneralLinearForms.Proofs₂.PolynomialBoundProducts
