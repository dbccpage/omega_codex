import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {ι : Type*} [Fintype ι]

def IsPositive (M : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x

def gaussian (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := Real.exp (-(Real.pi * x ⬝ᵥ M *ᵥ x))

theorem gaussian_pos (M : Matrix ι ι ℝ) (x : ι → ℝ) : 0 < gaussian M x := Real.exp_pos _

@[simp] theorem abs_gaussian (M : Matrix ι ι ℝ) (x : ι → ℝ) : |gaussian M x| = gaussian M x :=
  Real.abs_exp _

@[simp] theorem gaussian_zero (M : Matrix ι ι ℝ) : gaussian M 0 = 1 := by simp [gaussian]

@[simp] theorem gaussian_neg (M : Matrix ι ι ℝ) (x : ι → ℝ) : gaussian M (-x) = gaussian M x := by
  simp [gaussian, mulVec_neg]

variable {M : Matrix ι ι ℝ}

theorem isPositive_of_posDef (h : M.PosDef) : IsPositive M := fun _ hx => h.dotProduct_mulVec_pos hx

theorem IsPositive.eventually_le (h : IsPositive M) :
    ∃ c > 0, ∀ᶠ M' in 𝓝 M, ∀ x, c * x ⬝ᵥ x ≤ x ⬝ᵥ M' *ᵥ x := by
  have : ∀ᶠ q : ℝ × Matrix ι ι ℝ in 𝓝 (0, M), ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1,
      q.1 * x ⬝ᵥ x < x ⬝ᵥ q.2 *ᵥ x :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun x hx =>
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using h x (by rintro rfl; simp at hx))
  obtain ⟨c, hc, H⟩ := this.curry_nhds.exists_gt
  refine ⟨c, hc, H.mono fun M' H x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := (H (‖x‖⁻¹ • x) (by simp [norm_smul, hx])).le
  simpa [mulVec_smul, mul_left_comm c, hx] using this

theorem summable_exp_neg_dotProduct {c : ℝ} (hc : 0 < c) :
    Summable fun m : ι → ℤ => Real.exp (-(c * (Int.cast ∘ m) ⬝ᵥ (Int.cast ∘ m))) := by
  classical
  have h₀ : Summable fun k : ℕ => Real.exp (-c * (k * k)) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc) fun k => by exact_mod_cast Nat.le_mul_self k
  have h₁ : Summable fun k : ℤ => Real.exp (-c * (k * k)) :=
    .of_nat_of_neg (by simpa using h₀) (by simpa using h₀)
  simp only [← neg_mul]
  simp only [dotProduct, Finset.mul_sum, Real.exp_sum, Function.comp]
  refine summable_of_sum_le (c := ∏ _ : ι, ∑' k : ℤ, Real.exp (-c * (k * k)))
    (fun m => by dsimp; positivity) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hm)
    fun _ _ _ => by positivity).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ (k : ℤ) => Real.exp (-c * (k * k))]
  gcongr
  exact h₁.sum_le_tsum _ fun _ _ => by positivity

theorem IsPositive.exists_majorant (h : IsPositive M) (a : ι → ℝ) :
    ∃ u : (ι → ℤ) → ℝ, Summable u ∧
      ∀ᶠ q in 𝓝 (M, a), ∀ m, gaussian q.1 (Int.cast ∘ m + q.2) ≤ u m := by
  obtain ⟨c, hc, H⟩ := h.eventually_le
  have ha : ∀ᶠ b in 𝓝 a, b ⬝ᵥ b < a ⬝ᵥ a + 1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
  refine ⟨_, (summable_exp_neg_dotProduct (c := Real.pi * c / 2) (by positivity)).mul_left
    (Real.exp (Real.pi * c * (a ⬝ᵥ a + 1))), (H.prod_nhds ha).mono fun ⟨M', b⟩ ⟨h₁, h₂⟩ m => ?_⟩
  generalize (Int.cast ∘ m : ι → ℝ) = x
  have h₃ : x ⬝ᵥ x ≤ 2 * ((x + b) ⬝ᵥ (x + b) + b ⬝ᵥ b) := by
    simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum, Pi.add_apply]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + 2 * b i)]
  rw [gaussian, ← Real.exp_add, Real.exp_le_exp]
  linear_combination Real.pi * h₁ (x + b) + Real.pi * c * h₂.le + Real.pi * c / 2 * h₃

theorem IsPositive.summable (h : IsPositive M) (a : ι → ℝ) :
    Summable fun m : ι → ℤ => gaussian M (Int.cast ∘ m + a) :=
  let ⟨_, hu, H⟩ := h.exists_majorant a
  hu.of_nonneg_of_le (fun _ => (gaussian_pos _ _).le) H.self_of_nhds

theorem summable_of_posDef (h : M.PosDef) : Summable fun m : ι → ℤ => gaussian M (Int.cast ∘ m) := by
  simpa using (isPositive_of_posDef h).summable 0

theorem continuousAt_tsum_of_gaussian {X : Type*} [TopologicalSpace X] {f : (ι → ℤ) → X → ℂ}
    {M : X → Matrix ι ι ℝ} {a : X → ι → ℝ} {x : X} (h : IsPositive (M x)) (hM : Continuous M)
    (ha : Continuous a) (hf : ∀ m, Continuous (f m))
    (hle : ∀ m x, ‖f m x‖ = gaussian (M x) (Int.cast ∘ m + a x)) :
    ContinuousAt (fun x => ∑' m, f m x) x :=
  let ⟨_, hu, H⟩ := h.exists_majorant (a x)
  tendsto_tsum_of_dominated_convergence hu (fun m => (hf m).tendsto x)
    ((((hM.prodMk ha).tendsto x).eventually H).mono fun y hy m => (hle m y).trans_le (hy m))

theorem quadratic_eq (τ : Matrix ι ι ℂ) (x : ι → ℝ) :
    (fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (x i : ℂ)) =
      (x ⬝ᵥ τ.map Complex.re *ᵥ x : ℝ) + (x ⬝ᵥ τ.map Complex.im *ᵥ x : ℝ) * Complex.I := by
  apply Complex.ext <;> simp [dotProduct, mulVec]

theorem e_quadratic (τ : Matrix ι ι ℂ) (x : ι → ℝ) :
    e ((fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (x i : ℂ)) / 2) =
      gaussian (τ.map Complex.im) x * e (x ⬝ᵥ τ.map Complex.re *ᵥ x / 2 : ℝ) := by
  rw [quadratic_eq, e, e, gaussian, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (Real.pi * (x ⬝ᵥ τ.map Complex.im *ᵥ x : ℝ) : ℂ) * Complex.I_sq

theorem norm_e_ofReal (t : ℝ) : ‖e t‖ = 1 := by simp [norm_e]

theorem norm_gaussian_mul_e (M : Matrix ι ι ℝ) (x : ι → ℝ) (t : ℝ) :
    ‖gaussian M x * e t‖ = gaussian M x := by simp [norm_e]

theorem norm_e_quadratic (τ : Matrix ι ι ℂ) (x : ι → ℝ) :
    ‖e ((fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (x i : ℂ)) / 2)‖ = gaussian (τ.map Complex.im) x := by
  rw [e_quadratic, norm_gaussian_mul_e]

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
