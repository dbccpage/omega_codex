import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorNonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPartialProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergIntegrals

theorem prod_more {ι : Type} (S : Finset ι) (v : ι) (hv : v ∉ S) (F : ι → ℂ) (P P' : ℂ)
    (h : HasProd (fun x : {x // x ∉ S} => F x.1) P) (h' : HasProd (fun x : {x // x ∉ insert v S} => F x.1) P') :
    P = F v * P' := by
  have h1 : HasProd ({x | x ∉ S}.mulIndicator F) P := (hasProd_subtype_iff_mulIndicator (s := {x | x ∉ S}) (f := F)).mp h
  have h2 : HasProd ({x | x ∉ insert v S}.mulIndicator F) P' :=
    (hasProd_subtype_iff_mulIndicator (s := {x | x ∉ insert v S}) (f := F)).mp h'
  have h3 : HasProd (fun x => if x = v then F v else 1) (F v) := hasProd_ite_eq v (F v)
  refine h1.unique ?_
  convert h3.mul h2 using 1
  funext x
  by_cases hx : x = v
  · subst hx
    rw [Set.mulIndicator_of_mem (s := {x | x ∉ S}) hv, Set.mulIndicator_of_notMem (s := {y | y ∉ insert x S}) (by simp)]
    simp
  · by_cases hS : x ∈ S
    · rw [Set.mulIndicator_of_notMem (s := {x | x ∉ S}) (by simpa using hS),
        Set.mulIndicator_of_notMem (s := {y | y ∉ insert v S}) (by simp [hS])]
      simp [hx]
    · rw [Set.mulIndicator_of_mem (s := {x | x ∉ S}) hS, Set.mulIndicator_of_mem (s := {y | y ∉ insert v S}) (by simp [hS, hx])]
      simp [hx]

theorem norm_sq_mem_multisetTensor_conj (a : Multiset ℂ) (z : ℂ) (hz : z ∈ a) : ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ ten a (a.map conj) := by
  unfold ten
  refine Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨conj z, Multiset.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩⟩
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem le_of_rpow (q y : ℝ) (hq : 0 < q) (h : ∀ x : ℝ, 1 < x → y ≤ q ^ x) : y ≤ q := by
  have t : Tendsto (fun x : ℝ => q ^ x) (𝓝[>] 1) (𝓝 (q ^ (1 : ℝ))) :=
    ((Real.continuous_const_rpow hq.ne').tendsto 1).mono_left nhdsWithin_le_nhds
  rw [Real.rpow_one] at t
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

theorem tend (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) :
    Tendsto (fun x : ℝ => H x) (𝓝[>] 1) (𝓝 (H 1)) := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have c : ContinuousAt H ((1 : ℝ) : ℂ) :=
    (hH.differentiableAt (ho.mem_nhds (by simp))).continuousAt
  have := (c.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  simpa [Function.comp_def] using this

variable {k : Type} [Field k] [NumberField k]

theorem strict (hq1 : NumberFieldPlaces.St_q1) (hlog : St_log) (hself : St_self) (S : Finset (Pl k)) (a : Sys k) (ha : satakeSystemTheory.Cusp S a)
    (v : Pl k) (hv : v ∉ S) (z : ℂ) (hz : z ∈ a v) : ‖z‖ ^ 2 < q v := by
  have h2 := (hq1 k).1 v
  have hq0 : 0 < q v := by linarith
  obtain ⟨hs, H, hH, hH1, hP⟩ := hself k S a ha
  have ha' : satakeSystemTheory.Cusp (insert v S) a := by
    obtain ⟨f, hf⟩ := ha
    exact ⟨f, fun w hw => hf w fun h => hw (Finset.mem_insert_of_mem h)⟩
  obtain ⟨-, H', hH', hH1', hP'⟩ := hself k (insert v S) a ha'
  have hle : ∀ y ∈ ten (a v) (cj a v), ‖y‖ ≤ q v := fun y hy =>
    le_of_rpow _ _ hq0 fun x hx => ((hlog k S _).2 x (hs x hx)).1 v hv y hy
  have hm := norm_sq_mem_multisetTensor_conj (a v) z hz
  refine lt_of_le_of_ne (by simpa using hle _ hm) fun he => ?_
  have hE : ∀ x : ℝ, 1 < x → eulerFactorPolynomial (ten (a v) (cj a v)) (qs v x) ≠ 0 := fun x hx => by
    refine EulerFactorNonvanishing.eul_ne _ _ fun y hy => ?_
    have e : ‖qs v x‖ = q v ^ (-x) := by
      unfold qs
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
    rw [norm_mul, e]
    calc ‖y‖ * q v ^ (-x) ≤ q v * q v ^ (-x) := mul_le_mul_of_nonneg_right (hle y hy) (Real.rpow_nonneg hq0.le _)
      _ < q v * q v ^ (-1 : ℝ) := by
        refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)) hq0
      _ = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hq0.ne'
  have hev : ∀ x : ℝ, 1 < x → H x * eulerFactorPolynomial (ten (a v) (cj a v)) (qs v x) = H' x := fun x hx => by
    have h1 : (1 : ℝ) < ((x : ℝ) : ℂ).re := by simpa using hx
    have := prod_more S v hv (fun w => (eulerFactorPolynomial (ten (a w) (cj a w)) (qs w x))⁻¹) _ _ (hP x h1) (hP' x h1)
    have n1 : ((x : ℂ) - 1) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have n2 := hE x hx
    field_simp at this
    linear_combination this
  have t1 : Tendsto (fun x : ℝ => H x * eulerFactorPolynomial (ten (a v) (cj a v)) (qs v x)) (𝓝[>] 1)
      (𝓝 (H 1 * eulerFactorPolynomial (ten (a v) (cj a v)) (qs v 1))) :=
    tend (fun s => H s * eulerFactorPolynomial (ten (a v) (cj a v)) (qs v s))
      (hH.mul fun s _ => (EulerFactorNonvanishing.analyticAt_eulerFactor_qs hq1 _ v s).differentiableAt.differentiableWithinAt)
  have t2 := tend H' hH'
  have ev : (fun x : ℝ => H x * eulerFactorPolynomial (ten (a v) (cj a v)) (qs v x)) =ᶠ[𝓝[>] 1] fun x : ℝ => H' x :=
    eventually_mem_nhdsWithin.mono fun x hx => hev x hx
  have e := tendsto_nhds_unique (t1.congr' ev) t2
  refine hH1' (e ▸ ?_)
  have : eulerFactorPolynomial (ten (a v) (cj a v)) (qs v 1) = 0 := by
    unfold eulerFactorPolynomial
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, hm, ?_⟩)
    rw [he]; unfold qs
    rw [Complex.cpow_neg_one]
    exact sub_eq_zero.2 (mul_inv_cancel₀ (by exact_mod_cast hq0.ne')).symm
  rw [this, mul_zero]

end GeneralLinearForms.Proofs₂.RankinSelbergPartialProducts
