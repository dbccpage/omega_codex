import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ τ : Type}

theorem polyradius_prod_pow_pos {ρ : σ → ℝ} (hρ : ∀ i, 0 < ρ i) (t : σ →₀ ℕ) : 0 < t.prod (ρ · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (hρ i) _

theorem polyradius_prod_pow_add (ρ : σ → ℝ) (s t : σ →₀ ℕ) :
    (s + t).prod (ρ · ^ ·) = s.prod (ρ · ^ ·) * t.prod (ρ · ^ ·) := by
  classical
  exact Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ _ _)

theorem hasGaussNorm_of_isRestricted {ρ : σ → ℝ} {f : MvPowerSeries σ K} (hf : IsRestricted ρ f) :
    HasGaussNorm (fun a : K => ‖a‖) ρ f :=
  Filter.Tendsto.bddAbove_range_of_cofinite hf

theorem polyradius_gaussNorm_nonneg (ρ : σ → ℝ) (f : MvPowerSeries σ K) :
    0 ≤ gaussNorm (fun a : K => ‖a‖) ρ f :=
  gaussNorm_nonneg _ ρ f (fun a => norm_nonneg a)

theorem norm_coeff_mul_prod_pow_le_gaussNorm {ρ : σ → ℝ} {f : MvPowerSeries σ K} (hf : IsRestricted ρ f) (t : σ →₀ ℕ) :
    ‖coeff t f‖ * t.prod (ρ · ^ ·) ≤ gaussNorm (fun a : K => ‖a‖) ρ f :=
  le_gaussNorm _ ρ f (hasGaussNorm_of_isRestricted hf) t

theorem gaussNorm_le_of_norm_coeff_mul_prod_pow_le {ρ : σ → ℝ} {f : MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, ‖coeff t f‖ * t.prod (ρ · ^ ·) ≤ b) : gaussNorm (fun a : K => ‖a‖) ρ f ≤ b :=
  Real.iSup_le h hb

theorem polyradius_gaussNorm_mul_le {ρ : σ → ℝ} (hρ : ∀ i, 0 < ρ i) {f h : MvPowerSeries σ K}
    (hf : IsRestricted ρ f) (hh : IsRestricted ρ h) :
    gaussNorm (fun a : K => ‖a‖) ρ (f * h) ≤
      gaussNorm (fun a : K => ‖a‖) ρ f * gaussNorm (fun a : K => ‖a‖) ρ h :=
  gaussNorm_mul_le _ ρ f h (fun i => (hρ i).le) (fun a => norm_nonneg a) (fun a b => norm_mul_le a b)
    (fun a b => IsUltrametricDist.norm_add_le_max a b) norm_zero (hasGaussNorm_of_isRestricted hf) (hasGaussNorm_of_isRestricted hh)

theorem polyradius_gaussNorm_one_le (ρ : σ → ℝ) : gaussNorm (fun a : K => ‖a‖) ρ (1 : MvPowerSeries σ K) ≤ 1 := by
  classical
  refine gaussNorm_le_of_norm_coeff_mul_prod_pow_le zero_le_one fun t => ?_
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem isRestricted_prod_and_gaussNorm_prod_le {ι : Type*} {ρ : τ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (F : ι → MvPowerSeries τ K) (s : Finset ι) (hF : ∀ i ∈ s, IsRestricted ρ (F i)) :
    IsRestricted ρ (∏ i ∈ s, F i) ∧
      gaussNorm (fun a : K => ‖a‖) ρ (∏ i ∈ s, F i) ≤ ∏ i ∈ s, gaussNorm (fun a : K => ‖a‖) ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨isRestricted_one ρ, by simpa using polyradius_gaussNorm_one_le ρ⟩
  | insert a s has ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.prod_insert has]
    refine ⟨isRestricted.mul ρ ha h1, (polyradius_gaussNorm_mul_le hρ ha h1).trans ?_⟩
    exact mul_le_mul_of_nonneg_left h2 (polyradius_gaussNorm_nonneg _ _)

theorem isRestricted_pow_and_gaussNorm_pow_le {ρ : τ → ℝ} (hρ : ∀ i, 0 < ρ i) {x : MvPowerSeries τ K}
    (hx : IsRestricted ρ x) (n : ℕ) :
    IsRestricted ρ (x ^ n) ∧
      gaussNorm (fun a : K => ‖a‖) ρ (x ^ n) ≤ gaussNorm (fun a : K => ‖a‖) ρ x ^ n := by
  have := isRestricted_prod_and_gaussNorm_prod_le hρ (fun _ : Fin n => x) Finset.univ (fun _ _ => hx)
  simpa using this

theorem isRestricted_finsupp_prod_pow_and_gaussNorm_le (ρ : σ → ℝ) {ρ' : τ → ℝ} (hρ' : ∀ i, 0 < ρ' i)
    {a : σ → MvPowerSeries τ K} (haR : ∀ j, IsRestricted ρ' (a j))
    (hab : ∀ j, gaussNorm (fun x : K => ‖x‖) ρ' (a j) ≤ ρ j) (d : σ →₀ ℕ) :
    IsRestricted ρ' (d.prod fun s e => a s ^ e) ∧
      gaussNorm (fun x : K => ‖x‖) ρ' (d.prod fun s e => a s ^ e) ≤ d.prod (ρ · ^ ·) := by
  obtain ⟨h1, h2⟩ := isRestricted_prod_and_gaussNorm_prod_le hρ' (fun s => a s ^ d s) d.support
    (fun s _ => (isRestricted_pow_and_gaussNorm_pow_le hρ' (haR s) (d s)).1)
  refine ⟨h1, h2.trans ?_⟩
  refine Finset.prod_le_prod₀ (fun s _ => polyradius_gaussNorm_nonneg _ _) fun s _ => ?_
  exact (isRestricted_pow_and_gaussNorm_pow_le hρ' (haR s) (d s)).2.trans
    (pow_le_pow_left₀ (polyradius_gaussNorm_nonneg _ _) (hab s) _)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
