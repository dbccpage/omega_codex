import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1LowerBound.Finiteness
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerIntegralRep
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1LowerBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H : Subgroup (Γ p)} {m n : ℕ}

def Near (H : Subgroup (Γ p)) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) (c : Fin n → Γ p → Fin m → ℚ_[p])
    (r : ℝ) (a : Fin n → ℚ_[p]) : Prop :=
  ∃ w : Fin m → ℚ_[p], ∀ g ∈ H, ∀ l, ‖(∑ i, a i • c i g - (ArtinGalois.TateEulerLimit.integralMatrixRep p R g w - w)) l‖ ≤ r

variable {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]} {c : Fin n → Γ p → Fin m → ℚ_[p]}

theorem near_mono {r r' : ℝ} (h : r ≤ r') {a : Fin n → ℚ_[p]} (ha : Near H R c r a) : Near H R c r' a := by
  obtain ⟨w, hw⟩ := ha
  exact ⟨w, fun g hg l => (hw g hg l).trans h⟩

theorem near_close (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) {a b : Fin n → ℚ_[p]}
    (ha : Near H R c r a) (hab : ∀ i, ‖b i - a i‖ ≤ r) : Near H R c r b := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨w, fun g hg l => ?_⟩
  have e : (∑ i, b i • c i g - (ArtinGalois.TateEulerLimit.integralMatrixRep p R g w - w)) l =
      (∑ i, a i • c i g - (ArtinGalois.TateEulerLimit.integralMatrixRep p R g w - w)) l + ∑ i, (b i - a i) * c i g l := by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw g hg l) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => ?_
  rw [norm_mul]
  calc ‖b i - a i‖ * ‖c i g l‖ ≤ r * 1 := mul_le_mul (hab i) (hT i g hg l) (norm_nonneg _) hr
    _ = r := mul_one r

theorem near_smul (u : ℚ_[p]) {r : ℝ} {a : Fin n → ℚ_[p]} (ha : Near H R c r a) :
    Near H R c (‖u‖ * r) (u • a) := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨u • w, fun g hg l => ?_⟩
  have e : (∑ i, (u • a) i • c i g - (ArtinGalois.TateEulerLimit.integralMatrixRep p R g (u • w) - u • w)) l =
      u * (∑ i, a i • c i g - (ArtinGalois.TateEulerLimit.integralMatrixRep p R g w - w)) l := by
    simp only [map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (hw g hg l) (norm_nonneg u)

def CoboundaryLinearMap₄ (H : Subgroup (Γ p)) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) :
    (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] (H → Fin m → ℚ_[p]) :=
  LinearMap.pi fun g : H => ArtinGalois.TateEulerLimit.integralMatrixRep p R g - LinearMap.id

theorem sum_smul_mem_coboundaries_of_near {a : Fin n → ℚ_[p]} (h : ∀ e : ℕ, Near H R c ((p : ℝ)⁻¹ ^ e) a) :
    (∑ i, a i • c i) ∈ ArtinGalois.TateEulerLimit.B1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R) := by
  choose w hw using h
  let z : H → Fin m → ℚ_[p] := fun g => ∑ i, a i • c i g
  have hcl : IsClosed (LinearMap.range (CoboundaryLinearMap₄ H R) : Set (H → Fin m → ℚ_[p])) :=
    Submodule.closed_of_finiteDimensional _
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h0 : Filter.Tendsto (fun e : ℕ => (p : ℝ)⁻¹ ^ e) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1
  have hlim : Filter.Tendsto (fun e => CoboundaryLinearMap₄ H R (w e)) Filter.atTop (nhds z) := by
    rw [tendsto_pi_nhds]
    intro g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun e => ?_) h0
    rw [norm_sub_rev]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    have := hw e g g.2 l
    simpa [CoboundaryLinearMap₄, z] using this
  have hmem : z ∈ LinearMap.range (CoboundaryLinearMap₄ H R) :=
    hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun e => LinearMap.mem_range_self _ _)
  obtain ⟨u, hu⟩ := hmem
  show ∃ u, ∀ g ∈ H, (∑ i, a i • c i) g = ArtinGalois.TateEulerLimit.integralMatrixRep p R g u - u
  refine ⟨u, fun g hg => ?_⟩
  have := congrFun hu ⟨g, hg⟩
  simp only [CoboundaryLinearMap₄, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, z] at this
  rw [Finset.sum_apply]
  simpa using this.symm

theorem exists_far (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1)
    (hind : ∀ a : Fin n → ℚ_[p], (∑ i, a i • c i) ∈ ArtinGalois.TateEulerLimit.B1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R) → a = 0) :
    ∃ e : ℕ, ∀ a : Fin n → ℚ_[p], ‖a‖ = 1 → ¬ Near H R c ((p : ℝ)⁻¹ ^ e) a := by
  by_contra hne
  push Not at hne
  let t : ℕ → Set (Fin n → ℚ_[p]) := fun e => Metric.sphere 0 1 ∩ {a | Near H R c ((p : ℝ)⁻¹ ^ e) a}
  have hp0 : (0:ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hdec : ∀ e, t (e + 1) ⊆ t e := fun e a ha =>
    ⟨ha.1, near_mono (pow_le_pow_of_le_one hp0 hp1 (Nat.le_succ e)) ha.2⟩
  have hne' : ∀ e, (t e).Nonempty := fun e => by
    obtain ⟨a, ha1, ha⟩ := hne e
    exact ⟨a, by simpa using ha1, ha⟩
  have hcl : ∀ e, IsClosed (t e) := fun e => by
    refine Metric.isClosed_sphere.inter (isClosed_of_closure_subset fun a ha => ?_)
    have hr : 0 < (p : ℝ)⁻¹ ^ e := pow_pos (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)) e
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha _ hr
    refine near_close hT hr.le hb fun i => ?_
    have h2 : ‖a - b‖ < (p : ℝ)⁻¹ ^ e := by rwa [← dist_eq_norm]
    have h3 : ‖(a - b) i‖ ≤ ‖a - b‖ := norm_le_pi_norm (a - b) i
    rw [Pi.sub_apply] at h3
    exact h3.trans h2.le
  have hcpt : IsCompact (t 0) := (isCompact_sphere 0 1).of_isClosed_subset (hcl 0) Set.inter_subset_left
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne' hcpt hcl
  rw [Set.mem_iInter] at ha
  have h0 := hind a (sum_smul_mem_coboundaries_of_near fun e => (ha e).2)
  have h1 := (ha 0).1
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at h1
  exact zero_ne_one h1

end
end ArtinGaloisProofs.TorsionH1LowerBound
