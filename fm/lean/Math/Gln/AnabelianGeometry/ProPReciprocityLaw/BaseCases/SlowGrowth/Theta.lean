import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.RingsAndSystems
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.MeromorphicSums

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix MumfordTateTateForms MumfordTateTateForms.LG Comparison

variable {K₀ : IntermediateField ℚ ℂ} {n g p d e : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}
  {s s' : (Fin g → ℂ) → ℂ}

theorem differentiable_fderiv (hs : Differentiable ℂ s) (a : Fin g → ℂ) :
    Differentiable ℂ fun u => fderiv ℂ s u a := fun u =>
  (AH.analyticOnNhd_of_differentiableAt_isOpen isOpen_univ (fun z _ => hs z) u trivial).fderiv.differentiableAt.clm_apply
    (differentiableAt_const a)

variable (Φ y) in
def factor (t : Fin (g + g) → ℂ) (u : Fin g → ℂ) : ℂ :=
  Complex.exp (-((Φ.η y *ᵥ t) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ t + u)))

theorem factor_ne_zero (t u) : factor Φ y t u ≠ 0 := Complex.exp_ne_zero _

theorem factor_double (t u) : factor Φ y (t + t) (u + u) = factor Φ y t u ^ 4 := by
  simp only [factor, ← Complex.exp_nat_mul, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

theorem heisenberg_apply (t u) :
    heisenberg Φ y d t s u = factor Φ y t u ^ d * s (Φ.P y *ᵥ t + u) := rfl

theorem psi_apply (i t u) : Φ.Ψ i t y u = factor Φ y t u * Φ.θ i y (Φ.P y *ᵥ t + u) := rfl

theorem psi_eq_heisenberg (i t) : Φ.Ψ i t y = heisenberg Φ y 1 t (Φ.θ i y) := by
  ext u
  rw [psi_apply, heisenberg_apply, pow_one]

theorem differentiable_heisenberg (hs : Differentiable ℂ s) (t) :
    Differentiable ℂ (heisenberg Φ y d t s) := by
  unfold heisenberg dotProduct
  fun_prop

theorem fderiv_heisenberg (hs : Differentiable ℂ s) (t u a) :
    fderiv ℂ (heisenberg Φ y d t s) u a = factor Φ y t u ^ d *
      (fderiv ℂ s (Φ.P y *ᵥ t + u) a - d * ((Φ.η y *ᵥ t) ⬝ᵥ a) * s (Φ.P y *ᵥ t + u)) := by
  have h := (((hasDerivAt_id' (0 : ℂ)).mul_const (-(d * ((Φ.η y *ᵥ t) ⬝ᵥ a)))).cexp.const_mul
    (factor Φ y t u ^ d)).fun_mul ((hs (Φ.P y *ᵥ t + u)).hasFDerivAt.hasLineDerivAt a)
  refine (HasDerivAt.unique ((differentiable_heisenberg hs t u).hasFDerivAt.hasLineDerivAt a)
    (h.congr_of_eventuallyEq (.of_forall fun x => ?_))).trans (by simp; ring)
  simp only [heisenberg, factor, ← Complex.exp_nat_mul, ← Complex.exp_add, add_assoc, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  congr 2
  ring

theorem mem_theta_iff : s ∈ LevelRing.Th Φ y d ↔
    Differentiable ℂ s ∧ ∀ m u, factor Φ y (zc (4 • m)) u ^ d * s (Φ.P y *ᵥ zc (4 • m) + u) = s u := by
  refine and_congr_right fun _ => forall₂_congr fun m u => ?_
  have : zc (2 • m) = (1 / 2 : ℂ) • zc (4 • m) := by ext; simp [zc]; ring
  rw [factor, Complex.exp_neg, inv_pow, inv_mul_eq_iff_eq_mul₀ (by simp), Complex.exp_nat_mul, this,
    mulVec_smul, add_comm u, add_comm u]

theorem theta_period (hs : s ∈ LevelRing.Th Φ y d) (m u) :
    factor Φ y (zc (4 • m)) u ^ d * s (Φ.P y *ᵥ zc (4 • m) + u) = s u := (mem_theta_iff.1 hs).2 m u

theorem heisenberg_period (hs : s ∈ LevelRing.Th Φ y d) (m) : heisenberg Φ y d (zc (4 • m)) s = s :=
  funext (theta_period hs m)

theorem fderiv_period (hs : s ∈ LevelRing.Th Φ y d) (m u a) : fderiv ℂ s u a =
    factor Φ y (zc (4 • m)) u ^ d * (fderiv ℂ s (Φ.P y *ᵥ zc (4 • m) + u) a -
      d * ((Φ.η y *ᵥ zc (4 • m)) ⬝ᵥ a) * s (Φ.P y *ᵥ zc (4 • m) + u)) := by
  rw [← fderiv_heisenberg hs.1, heisenberg_period hs]

theorem const_mem_theta (c : ℂ) : (fun _ => c) ∈ LevelRing.Th Φ y 0 := by simp [mem_theta_iff]

theorem mul_mem_theta (hs : s ∈ LevelRing.Th Φ y d) (hs' : s' ∈ LevelRing.Th Φ y e) :
    (fun u => s u * s' u) ∈ LevelRing.Th Φ y (d + e) :=
  mem_theta_iff.2 ⟨hs.1.mul hs'.1, fun m u => by
    rw [← theta_period hs m u, ← theta_period hs' m u]; ring⟩

theorem const_mul_mem_theta (c : ℂ) (hs : s ∈ LevelRing.Th Φ y d) : (fun u => c * s u) ∈ LevelRing.Th Φ y d := by
  simpa using mul_mem_theta (const_mem_theta c) hs

theorem pow_mem_theta (hs : s ∈ LevelRing.Th Φ y 1) (d : ℕ) : (fun u => s u ^ d) ∈ LevelRing.Th Φ y d :=
  mem_theta_iff.2 ⟨hs.1.pow d, fun m u => by rw [← theta_period hs m u]; ring⟩

theorem add_mem_theta (hs : s ∈ LevelRing.Th Φ y d) (hs' : s' ∈ LevelRing.Th Φ y d) :
    (fun u => s u + s' u) ∈ LevelRing.Th Φ y d :=
  mem_theta_iff.2 ⟨hs.1.add hs'.1, fun m u => by rw [mul_add, theta_period hs, theta_period hs']⟩

theorem sub_mem_theta (hs : s ∈ LevelRing.Th Φ y d) (hs' : s' ∈ LevelRing.Th Φ y d) :
    (fun u => s u - s' u) ∈ LevelRing.Th Φ y d :=
  mem_theta_iff.2 ⟨hs.1.sub hs'.1, fun m u => by rw [mul_sub, theta_period hs, theta_period hs']⟩

theorem double_mem_theta (hs : s ∈ LevelRing.Th Φ y d) : (fun u => s (u + u)) ∈ LevelRing.Th Φ y (4 * d) := by
  refine mem_theta_iff.2 ⟨hs.1.comp (by fun_prop), fun m u => ?_⟩
  have : zc (4 • (m + m)) = zc (4 • m) + zc (4 • m) := by ext; simp [zc, mul_add]
  rw [← theta_period hs (m + m) (u + u), this, factor_double, pow_mul, mulVec_add, add_add_add_comm]

theorem fderiv_double (hs : Differentiable ℂ s) (u a) :
    fderiv ℂ (fun u => s (u + u)) u a = 2 * fderiv ℂ s (u + u) a := by
  have h : HasFDerivAt (fun u => s (u + u)) _ u := (hs (u + u)).hasFDerivAt.comp u
    (f := fun u => u + u) ((hasFDerivAt_id u).add (hasFDerivAt_id u))
  simp [h.fderiv, two_mul]

theorem wronskian_mem_theta (hs : s ∈ LevelRing.Th Φ y d) (hs' : s' ∈ LevelRing.Th Φ y e) (a) :
    (fun u => e * fderiv ℂ s u a * s' u - d * s u * fderiv ℂ s' u a) ∈ LevelRing.Th Φ y (d + e) := by
  refine mem_theta_iff.2 ⟨(((differentiable_fderiv hs.1 a).const_mul _).mul hs'.1).sub
    ((hs.1.const_mul _).mul (differentiable_fderiv hs'.1 a)), fun m u => ?_⟩
  rw [← theta_period hs m u, ← theta_period hs' m u, fderiv_period hs m u, fderiv_period hs' m u]
  ring

theorem coordinate_mem_theta (G : IsGoodFibre Φ ι r y Z) (i) : Φ.θ i y ∈ LevelRing.Th Φ y 1 := by
  obtain ⟨l, hl, h⟩ := G.fam
  have := Fact.mk hl
  exact (PeriodBoundSiegelFamilies.heat _ _ _ Φ Z 0 l G.std h).1 y G.integral.mem i

theorem form_mem_theta (G : IsGoodFibre Φ ι r y Z) (j) : form Φ r y j ∈ LevelRing.Th Φ y 1 := by
  refine mem_theta_iff.2 ⟨.fun_sum fun i _ => (coordinate_mem_theta G i).1.const_mul _, fun m u => ?_⟩
  simp only [form, Finset.mul_sum, mul_left_comm (_ ^ 1), theta_period (coordinate_mem_theta G _)]

theorem fderiv_combination {J : Type} [Fintype J] {f : J → (Fin g → ℂ) → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) (c : J → ℂ) (u a) :
    fderiv ℂ (fun u => ∑ j, c j * f j u) u a = ∑ j, c j * fderiv ℂ (f j) u a := by
  simp [(HasFDerivAt.fun_sum fun j _ => (hf j u).hasFDerivAt.const_mul (c j)).fderiv]

theorem fderiv_eq_sum (u a) : fderiv ℂ s u a = ∑ k, a k * pd k s u := by
  conv_lhs => rw [pi_eq_sum_univ' a]
  simp [pd]

theorem fderiv_form_zero (G : IsGoodFibre Φ ι r y Z) (j a) :
    fderiv ℂ (form Φ r y j) 0 a = j.elim 0 a := by
  have h (k) : pd k (form Φ r y j) 0 = if j = some k then 1 else 0 :=
    (fderiv_combination (fun i => (coordinate_mem_theta G i).1) _ _ _).trans
      (G.parameters.deriv y G.integral.mem j k)
  cases j <;> simp [fderiv_eq_sum, h]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
