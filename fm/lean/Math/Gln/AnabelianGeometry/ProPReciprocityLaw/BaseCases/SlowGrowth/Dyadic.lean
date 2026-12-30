import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Theta
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}

variable (ι) in
def NormLE (M : ℝ) (x : ℂ) : Prop := ‖ι x‖ ≤ M

namespace NormLE
variable {M : ℝ} {x x' : ℂ}

theorem nonneg (h : NormLE ι M x) : 0 ≤ M := (norm_nonneg _).trans h

theorem of_eq (h : NormLE ι M x) (e : x = x') : NormLE ι M x' := e ▸ h

theorem add (h : NormLE ι M x) (h' : NormLE ι M x') : NormLE ι M (x + x') := by
  rw [NormLE, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

theorem sub (h : NormLE ι M x) (h' : NormLE ι M x') : NormLE ι M (x - x') :=
  (h.add (x' := -x') (by simpa [NormLE] using h')).of_eq (sub_eq_add_neg _ _).symm

theorem mul (h : NormLE ι 1 x) (h' : NormLE ι M x') : NormLE ι M (x * x') := by
  rw [NormLE, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h'

theorem pow (h : NormLE ι 1 x) (k : ℕ) : NormLE ι 1 (x ^ k) := by
  simpa [NormLE] using pow_le_one₀ (norm_nonneg _) h

theorem natCast (k : ℕ) : NormLE ι 1 k := by
  simpa [NormLE] using IsUltrametricDist.norm_natCast_le_one ℂ_[p] k

theorem div (h : NormLE ι M x) (h' : ‖ι x'‖ = 1) : NormLE ι M (x / x') := by
  simpa [NormLE, h'] using h

theorem of_mul (h : ‖ι x‖ = 1) (h' : NormLE ι M (x * x')) : NormLE ι M x' := by
  simpa [NormLE, h] using h'

theorem sum {J : Type} [Fintype J] {f : J → ℂ} (hM : 0 ≤ M) (h : ∀ j, NormLE ι M (f j)) :
    NormLE ι M (∑ j, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) (by simpa [NormLE]) fun j _ => h j

theorem combination {J : Type} [Fintype J] {c f : J → ℂ} (hc : ∀ j, ‖ι (c j)‖ ≤ 1)
    (h : ∀ j, NormLE ι 1 (f j)) : NormLE ι 1 (∑ j, c j * f j) :=
  sum zero_le_one fun j => mul (hc j) (h j)

end NormLE

def IsDyadic (t : Fin (g + g) → ℂ) : Prop := ∃ (j : ℕ) (m : Fin (g + g) → ℤ), t = rq (2 ^ j) m

theorem isDyadic_rationalVector (j : ℕ) (m : Fin (g + g) → ℤ) : IsDyadic (rq (4 * 2 ^ j) m) :=
  ⟨2 + j, m, by rw [pow_add]; rfl⟩

theorem norm_psi_eq (t u) : ‖fun i => ι (Φ.Ψ i t y u)‖ =
    ‖ι (factor Φ y t u)‖ * thetaNorm Φ ι y (Φ.P y *ᵥ t + u) := by
  simp only [psi_apply, map_mul, thetaNorm, ← norm_smul]
  rfl

theorem psi_period (G : IsGoodFibre Φ ι r y Z) (i m) : Φ.Ψ i (zc (4 • m)) y = Φ.θ i y := by
  rw [psi_eq_heisenberg, heisenberg_period (coordinate_mem_theta G i)]

theorem differentiable_psi (G : IsGoodFibre Φ ι r y Z) (i t) : Differentiable ℂ (Φ.Ψ i t y) :=
  psi_eq_heisenberg i t ▸ differentiable_heisenberg (coordinate_mem_theta G i).1 t

theorem heisenberg_form (j t) :
    heisenberg Φ y 1 t (form Φ r y j) = fun u => ∑ i, (r j i : ℂ) * Φ.Ψ i t y u := by
  ext u
  simp only [heisenberg_apply, pow_one, form, psi_apply, Finset.mul_sum, mul_left_comm]

namespace IsDyadic
variable {t : Fin (g + g) → ℂ}

theorem neg (h : IsDyadic t) : IsDyadic (-t) := by
  obtain ⟨j, m, rfl⟩ := h
  exact ⟨j, -m, by ext; simp [rq, neg_div]⟩

@[elab_as_elim]
theorem induction {motive : (Fin (g + g) → ℂ) → Prop} (h : IsDyadic t)
    (period : ∀ m, motive (zc (4 • m))) (half : ∀ t, IsDyadic t → motive (t + t) → motive t) :
    motive t := by
  obtain ⟨j, m, rfl⟩ := h
  have key (j : ℕ) : motive (rq (2 ^ j) (4 • m)) := by
    induction j with
    | zero => convert period m; ext; simp [rq, zc]
    | succ j ih => exact half _ ⟨_, _, rfl⟩ (by convert ih using 1; ext; simp [rq]; ring)
  convert key (j + 2) using 1
  ext
  simp [rq]
  ring

theorem norm_psi (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) :
    ∀ u, ‖fun i => ι (Φ.Ψ i t y u)‖ = thetaNorm Φ ι y u := by
  refine h.induction (fun m u => by simp only [psi_period G]; rfl) fun t _ ih u => ?_
  refine (pow_left_inj₀ (norm_nonneg _) (thetaNorm_pos G u).le four_ne_zero).1 ?_
  rw [← thetaNorm_double G, ← ih, norm_psi_eq, norm_psi_eq, factor_double, mulVec_add,
    add_add_add_comm, thetaNorm_double G, map_pow, norm_pow, mul_pow]

theorem psi_le (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) (i) : NormLE ι 1 (Φ.Ψ i t y 0) :=
  (norm_le_pi_norm (fun i => ι (Φ.Ψ i t y 0)) i).trans_eq ((h.norm_psi G 0).trans (thetaNorm_zero G))

theorem wronskian_le (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) (k i j) :
    NormLE ι 1 (pd k (Φ.Ψ i t y) 0 * Φ.Ψ j t y 0 - Φ.Ψ i t y 0 * pd k (Φ.Ψ j t y) 0) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨c, hc⟩ := LevelRing.Q.exists_wronskian_eq_sum_mul hΦ k i j
  rw [hc y G.integral.mem]
  exact .combination (fun s => G.norm_le_one (c s).2) fun s => (h.psi_le G _).mul (h.psi_le G _)

theorem normLE_partialDeriv_psi (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) (k) :
    ∀ i, NormLE ι 1 (pd k (Φ.Ψ i t y) 0) := by
  refine h.induction (fun m i => ?_) fun t h ih i => ?_
  · have h : IsDyadic (zc (4 • m)) := ⟨0, 4 • m, by ext; simp [rq, zc]⟩
    refine (NormLE.combination (fun j => G.norm_const_le_one (r none j))
      (h.wronskian_le G k i)).of_eq ?_
    simp only [psi_period G, mul_sub, mul_left_comm (r none _ : ℂ), Finset.sum_sub_distrib,
      ← Finset.mul_sum, G.parameters.value y G.integral.mem, G.parameters.deriv y G.integral.mem]
    simp
  obtain ⟨j, hj⟩ : ∃ j, ‖ι (Φ.Ψ j t y 0)‖ = 1 := by
    by_contra! hne
    exact ((pi_norm_lt_iff one_pos).2 fun j => lt_of_le_of_ne (h.psi_le G j) (hne j)).ne
      ((h.norm_psi G 0).trans (thetaNorm_zero G))
  suffices H : NormLE ι 1 (pd k (Φ.Ψ j t y) 0) from
    .of_mul hj (((h.wronskian_le G k i j).add ((h.psi_le G i).mul H)).of_eq (by ring))
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨c, hc⟩ := hΦ.null j
  have E : (fun u => Φ.Ψ j t y u ^ 4) = fun u => ∑ s, (c s).1 y * Φ.Ψ s (t + t) y (u + u) := by
    ext u
    simp only [psi_apply, mul_pow, hc y G.integral.mem, factor_double, mulVec_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [add_add_add_comm, mul_left_comm]
  have D := congrArg (fun f => fderiv ℂ f 0 (Pi.single k 1)) E
  beta_reduce at D
  rw [fderiv_double (s := fun u => ∑ s, (c s).1 y * Φ.Ψ s (t + t) y u)
      (.fun_sum fun s _ => (differentiable_psi G s _).const_mul _),
    fderiv_combination (differentiable_psi G · _), add_zero,
    ((differentiable_psi G j t 0).hasFDerivAt.pow 4).fderiv] at D
  refine .of_mul (x := 2 * Φ.Ψ j t y 0 ^ 3) (by simp [hj, norm_two G])
    ((NormLE.combination (fun s => G.norm_le_one (c s).2) ih).of_eq ?_)
  simp at D
  simp only [pd]
  linear_combination (-1 / 2) * D

theorem form_le (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) (j) :
    NormLE ι 1 (heisenberg Φ y 1 t (form Φ r y j) 0) := by
  rw [heisenberg_form]
  exact .combination (fun _ => G.norm_const_le_one _) (h.psi_le G)

theorem normLE_partialDeriv_heisenberg_form (h : IsDyadic t) (G : IsGoodFibre Φ ι r y Z) (j k) :
    NormLE ι 1 (pd k (heisenberg Φ y 1 t (form Φ r y j)) 0) := by
  rw [heisenberg_form, pd, fderiv_combination (differentiable_psi G · _)]
  exact .combination (fun _ => G.norm_const_le_one _) (h.normLE_partialDeriv_psi G k)

end IsDyadic

variable (p) in
theorem dyadicPoints : DyadicPoints p := fun _ _ _ _ _ _ _ _ G j m =>
  ⟨IsDyadic.norm_psi ⟨j, m, rfl⟩ G, fun i k => IsDyadic.normLE_partialDeriv_psi ⟨j, m, rfl⟩ G k i⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
