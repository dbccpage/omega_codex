import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.GradedModules

noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Finset Function Filter Real
variable {σ ι ν ν' : Type} [DecidableEq ι] (b : σ → ι) {a g g' : ι → ℚ} {f u : MvPolynomial σ ℂ} {α : σ →₀ ℕ}

abbrev wt (s : σ) : ι → ℚ := Pi.single (b s) 1

abbrev part (g : ι → ℚ) : Module.End ℂ (MvPolynomial σ ℂ) := weightedHomogeneousComponent (wt b) g

variable {b}

theorem part_of (h : f.IsWeightedHomogeneous (wt b) a) [Decidable (g = a)] : part b g f = if g = a then f else 0 := by
  split_ifs with e; exacts [e ▸ h.weightedHomogeneousComponent_same, h.weightedHomogeneousComponent_ne g e]

theorem part_mul (h : u.IsWeightedHomogeneous (wt b) a) (g f) : part b g (u * f) = u * part b (g - a) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add _ _ p q => simp [mul_add, p, q]
  | monomial α c => have k := isWeightedHomogeneous_monomial (wt b) α c rfl; simp [part_of k, part_of (h.mul k), sub_eq_iff_eq_add']

theorem sum_part (f : MvPolynomial σ ℂ) : ∀ᶠ s in atTop, ∑ g ∈ s, part b g f = f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add _ _ p q => exact (p.and q).mono (by simp +contextual [sum_add_distrib])
  | monomial α c => exact (eventually_finset_mem_atTop (α.weight (wt b))).mono fun s m => by simp [part_of (isWeightedHomogeneous_monomial (wt b) α c rfl), m]

theorem eval_part_eq_zero {z : σ → ℂ} (h : ∀ t : ι → ℂ, (∀ i, t i ≠ 0) → eval (t ∘ b * z) f = 0) (g) : eval z (part b g f) = 0 := by
  classical
  let ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval fun s => X (b s) * C (z s)
  have val t f : eval t (ψ f) = eval (t ∘ b * z) f := by induction f using MvPolynomial.induction_on <;> simp_all [ψ]
  have zero : ψ f = 0 := funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl) fun t m => by simpa [val] using h t (m · trivial)
  suffices ∀ f, ψ (part b g f) = part id g (ψ f) by simpa [this, zero] using (val 1 (part b g f)).symm
  intro f
  induction f using MvPolynomial.induction_on' with
  | add _ _ p q => simp [p, q]
  | monomial α c =>
    have : (ψ (monomial α c)).IsWeightedHomogeneous (wt id) (α.weight (wt b)) := by
      rw [aeval_monomial]
      exact .C_mul (.prod _ _ _ fun s _ => by dsimp only; rw [mul_comm]; exact ((isWeightedHomogeneous_X ℂ (wt id) (b s)).C_mul _).pow _) c
    simp [part_of this, part_of (isWeightedHomogeneous_monomial (wt b) α c rfl), apply_ite ψ]

theorem total_le_of_coeff (β : σ →₀ ℕ) (h : ∀ α ∈ f.support, f.coeff α = u.coeff (β + α)) : total 1 f ≤ total 1 u := by
  classical
  simp only [total_apply zero_le_one, one_pow]
  exact sum_le_sum_of_injOn _ (add_right_injective β).injOn (image_subset_iff.2 fun α m => by simpa [← h α m] using m) (fun α m => by rw [h α m]) (by simp)

theorem total_part_le : total 1 (part b g f) ≤ total 1 f := by classical exact total_le_of_coeff 0 (by simp +contextual [coeff_weightedHomogeneousComponent])

variable (b) in
def piece (e : ν → ι → ℚ) (g : ι → ℚ) : Module.End ℂ (ν → MvPolynomial σ ℂ) := .pi fun k => part b (g - e k) ∘ₗ .proj k

variable {e : ν → ι → ℚ} {e' : ν' → ι → ℚ} {x y : ν → MvPolynomial σ ℂ}

theorem piece_apply (k) : piece b e g x k = part b (g - e k) (x k) := rfl

theorem piece_piece [Decidable (g' = g)] : piece b e g' (piece b e g x) = if g' = g then piece b e g x else 0 := by
  classical exact funext fun k => by simp [piece_apply, part_of (weightedHomogeneousComponent_isWeightedHomogeneous ..), ite_apply]

theorem piece_smul (h : u.IsWeightedHomogeneous (wt b) a) : piece b e g (u • x) = u • piece b e (g - a) x :=
  funext fun k => by simp [piece_apply, part_mul h, sub_right_comm]

theorem piece_smul' (h : piece b e a x = x) : piece b e g (f • x) = part b (g - a) f • x := funext fun k => by
  rw [← h]; simp [piece_apply, mul_comm _ (part b (a - e k) _), part_mul (weightedHomogeneousComponent_isWeightedHomogeneous ..)]

theorem degree_eq [Fintype ι] (h : piece b e g x = x) {k} (m : α ∈ (x k).support) : (α.degree : ℚ) = ∑ i, g i - ∑ i, e k i := by
  rw [← h, mem_support_iff] at m
  have := congr(∑ i, $(weightedHomogeneousComponent_isWeightedHomogeneous _ _ m) i)
  simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, sum_comm (s := univ), Pi.single_apply] using this

variable [Fintype ν] [Fintype ν']

def size (r : ℝ) : Seminorm ℂ (ν → MvPolynomial σ ℂ) := ∑ k, (total r).comp ((LinearMap.proj (R := MvPolynomial σ ℂ) k).restrictScalars ℂ)

theorem size_apply (r) : size r x = ∑ k, total r (x k) := seminorm_sum_apply ..

theorem size_piece_le : size 1 (piece b e g x) ≤ size 1 x := by simpa only [size_apply] using! sum_le_sum fun _ _ => total_part_le

variable (b e) in
theorem sum_piece (x) : ∃ s : Finset _, ∑ g ∈ s, piece b e g x = x := by
  classical
  refine (eventually_all.2 fun k => (tendsto_finset_image_atTop_atTop (i := (· + e k)) (j := (· - e k)) (by simp [LeftInverse])).eventually
    (sum_part (b := b) (x k))).exists.imp fun s h => funext fun k => ?_
  simpa [sum_image sub_left_injective.injOn, piece_apply] using h k

variable (b e) in
def IsGraded (M : Submodule (MvPolynomial σ ℂ) (ν → MvPolynomial σ ℂ)) : Prop := ∀ g, ∀ x ∈ M, piece b e g x ∈ M

theorem IsGraded.span {M} (h : IsGraded b e M) : Submodule.span _ {x ∈ M | ∃ g, piece b e g x = x} = M := by
  classical
  exact le_antisymm (Submodule.span_le.2 fun _ => And.left) fun x m => (sum_piece b e x).elim fun s k =>
    k ▸ sum_mem fun g _ => Submodule.subset_span ⟨h g x m, g, by simp [piece_piece]⟩

theorem IsGraded.cover [Finite σ] {M} (h : IsGraded b e M) : ∃ (ν' : Type) (_ : Fintype ν') (e' : ν' → ι → ℚ) (Φ : _ →ₗ[MvPolynomial σ ℂ] _),
    (∀ g x, Φ (piece b e' g x) = piece b e g (Φ x)) ∧ Φ.range = M := by
  obtain ⟨s, l, k⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (h.span.symm ▸ IsNoetherian.noetherian M)
  choose e' he using fun x : s => (l x.2).2
  exact ⟨s, inferInstance, e', Fintype.linearCombination _ Subtype.val, by simp [Fintype.linearCombination_apply, piece_smul' (he _), piece_apply],
    by simpa using k.symm.trans h.span⟩

theorem isGraded_ker {Φ : _ →ₗ[MvPolynomial σ ℂ] _} (h : ∀ g x, Φ (piece b e' g x) = piece b e g (Φ x)) : IsGraded b e' Φ.ker := by
  simp +contextual [IsGraded, h]

theorem dilate_monomial (q : ℂ) (α : σ →₀ ℕ) (c) : dilate q (monomial α c) = q ^ α.degree • monomial α c :=
  MvPolynomial.funext fun z => by simp [bind₁_monomial, eval_monomial, Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_apply, mul_left_comm]

theorem dilate_eq {q μ : ℂ} (h : ∀ α ∈ f.support, q ^ α.degree = μ) : dilate q f = μ • f := by
  rw [f.as_sum, map_sum, smul_sum]; exact sum_congr rfl fun α m => by rw [dilate_monomial, h α m]

theorem dilate_homogeneous {k} (h : f.IsHomogeneous k) (q : ℂ) : dilate q f = q ^ k • f := dilate_eq fun _ m => by rw [h.degree_eq_sum_deg_support m]; rfl

variable [Fintype ι]

theorem IsGraded.grading {M} (h : IsGraded b e M) : Nonempty (Grading σ (_ ⧸ M)) := by
  classical
  let θ : Module.End ℂ (ν → MvPolynomial σ ℂ) := .pi fun k => (2 : ℂ) ^ ((∑ i, e k i : ℚ) : ℂ) • (dilate 2).toLinearMap ∘ₗ .proj k
  have hθ x k : θ x k = (2 : ℂ) ^ ((∑ i, e k i : ℚ) : ℂ) • dilate 2 (x k) := rfl
  have eig {g x} (h : piece b e g x = x) : θ x = (2 : ℂ) ^ ((∑ i, g i : ℚ) : ℂ) • x := funext fun k => by
    rw [hθ, dilate_eq (μ := 2 ^ ((∑ i, g i - ∑ i, e k i : ℚ) : ℂ)) fun α m => by rw [← degree_eq h m]; simp, smul_smul, ← Complex.cpow_add _ _ two_ne_zero]; simp
  let G : Grading σ _ := ⟨2, one_lt_two, θ, fun h m => funext fun k => by simp [-aeval_eq_bind₁, hθ, dilate_homogeneous h, smul_smul, mul_comm], top_unique fun x _ =>
    (sum_piece b e x).elim fun s k => k ▸ sum_mem fun g _ => Submodule.subset_span ⟨_, by simp, eig (g := g) (by simp [piece_piece])⟩⟩
  exact ⟨G.quot M (by rw [← h.span]; exact G.mem_span fun _ ⟨_, _, h⟩ => ⟨_, eig h⟩)⟩

theorem exists_lift {d} {b : Fin d → ι} {Φ : _ →ₗ[MvPolynomial (Fin d) ℂ] _} (h : ∀ g x, Φ (piece b e' g x) = piece b e g (Φ x)) {ε} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g, ∑ i, g i ≤ (n : ℚ) → ∀ y ∈ Φ.range, piece b e g y = y →
      ∃ x, piece b e' g x = x ∧ Φ x = y ∧ (y = 0 → x = 0) ∧ size 1 x ≤ exp (ε * n) * size 1 y := by
  classical
  have l := one_lt_exp_iff.2 (half_pos p)
  obtain ⟨u, hu, near⟩ := exists_quotient Φ.ker (p := size 1) one_pos fun i => .sum (fun _ => (total_bd zero_le_one i).comp _) _
  obtain ⟨q, hq, le⟩ := strict (isGraded_ker h).grading.some (i := Φ.ker.liftQ Φ le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)) one_pos l hu
  obtain ⟨c, hc⟩ := (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (-∑ i, e k i)).exists
  obtain ⟨K, hK⟩ := Finite.exists_le fun k => q (Pi.single k 1)
  filter_upwards [eventually_le_exp (exp (ε / 2) ^ c * K + 1) 0 (half_pos p)] with n big g deg y ⟨z, hz⟩ hom
  by_cases y0 : y = 0
  · exact ⟨0, by simp [y0]⟩
  have pos : 0 < size 1 y := by
    obtain ⟨k, n⟩ := ne_iff.1 y0
    grw [size_apply, ← single_le_sum (by simp) (mem_univ k), total_apply zero_le_one]
    exact sum_pos (by simp) (support_nonempty.2 n)
  obtain ⟨x, m, lt⟩ := near z (exp (ε / 2 * n) * size 1 y) (by positivity)
  refine ⟨piece b e' g x, by simp [piece_piece], by rw [h, LinearMap.sub_mem_ker_iff.1 m, hz, hom], (absurd · y0), ?_⟩
  have : q y ≤ exp (ε / 2) ^ (n + c) * size 1 y * K := by
    nth_rw 1 [pi_eq_sum_univ' y]
    grw [map_sum_le, size_apply, mul_sum, sum_mul]
    exact sum_le_sum fun k _ => by
      grw [← hK k, bd_total (exp_nonneg _) hq _ _, total_le_pow l.le (n := n + c) fun α m => by qify; linarith [degree_eq hom m, hc k]]
  have k : u (Φ.ker.mkQ z) ≤ q y := hz ▸ le _
  grw [size_piece_le, lt, k, this, show exp (ε * n) = exp (ε / 2 * n) * exp (ε / 2) ^ n by rw [← exp_nat_mul, ← exp_add]; ring_nf]
  nth_grw 2 [← big]
  rw [exp_mul, rpow_natCast]; exact le_of_eq (by ring)

end Arakelov.Analysis
