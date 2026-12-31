import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.NormalFrame
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.TropicalTheta

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open Matrix ProP.Family
open ProP.Count (Mat)
open Submodule (span subset_span span_le)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} {F : Subfield ℂ} {s t : Quarter g → ℂ}

theorem exists_coord_neg (β : Quarter g) :
    ∃ c : ℂ, IsAlgebraic ℚ c ∧ ∀ Ω x, coord Ω (-x) (-β) = c * coord Ω x β := by
  have (b : Fin 4) : ∃ n : ℤ, (((-b : Fin 4) : ℕ) : ℤ) = 4 * n - (b : ℕ) := ⟨if b = 0 then 0 else 1, by decide +revert⟩
  choose n hn using fun i => this (β i)
  have e (i) : (((-β) i : ℕ) : ℝ) = 4 * n i - (β i : ℕ) := by simpa using congrArg (Int.cast (R := ℝ)) (hn i)
  refine ⟨_, (Complex.isIntegral_exp_rat_mul_pi_mul_I (∑ i, ((β (Fin.natAdd g i) : ℕ) / 4 * n (Fin.castAdd g i) -
    (β (Fin.castAdd g i) : ℕ) / 4 * n (Fin.natAdd g i) -
      n (Fin.castAdd g i) * n (Fin.natAdd g i)))).tower_top.isAlgebraic, fun Ω x => ?_⟩
  simp only [coord, e]
  rw [show (-x + fun i => (4 * n i - (β i : ℕ) : ℝ) / 4) = -(x + fun i => ((β i : ℕ) : ℝ) / 4) + Int.cast ∘ n by
    ext; simp; ring, ProP.Reduction.theta_add_intCast, Tropical.theta_neg, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  simp only [ProP.Reduction.dotProduct_riemannForm_mulVec]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem exists_thetaForm_neg (hΩ : IsPeriodMatrix Ω) : ∃ c : Quarter g → ℂ, (∀ β, IsAlgebraic ℚ (c β)) ∧
    ∀ s x, thetaForm Ω (fun β => c β * s (-β)) x = thetaForm Ω s (-x) := by
  choose c hc e using exists_coord_neg (g := g)
  refine ⟨c, hc, fun s x => ?_⟩
  obtain ⟨y, v, hv, rfl⟩ := exists_eq_real_add hΩ x
  rw [neg_add, (thetaForm_mem hΩ _).2.1 v hv, (thetaForm_mem hΩ _).2.1 (-v) (by rw [mulVec_neg, hv, neg_zero])]
  congr 1
  · simp only [cocycle, mulVec_neg, neg_dotProduct_neg]
  rw [show (-fun i => (y i : ℂ)) = fun i => ((-y) i : ℂ) by ext; simp, thetaForm_ofReal, thetaForm_ofReal]
  exact Fintype.sum_equiv (.neg _) _ _ fun β => by simp only [Equiv.neg_apply, e]; ring

variable (Ω F s) in
def IsFormOver : Prop := ∀ β β', s β * null Ω β' ∈ F

namespace IsFormOver

theorem add (h : IsFormOver Ω F s) (k : IsFormOver Ω F t) : IsFormOver Ω F (s + t) := fun β β' => by
  simpa only [Pi.add_apply, add_mul] using add_mem (h β β') (k β β')

theorem sub (h : IsFormOver Ω F s) (k : IsFormOver Ω F t) : IsFormOver Ω F (s - t) := fun β β' => by
  simpa only [Pi.sub_apply, sub_mul] using sub_mem (h β β') (k β β')

theorem smul (h : IsFormOver Ω F s) {c : ℂ} (hc : c ∈ F) : IsFormOver Ω F (c • s) := fun β β' => by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using mul_mem hc (h β β')

theorem origin (h : IsFormOver Ω F s) : thetaForm Ω s 0 ∈ F :=
  thetaForm_origin (Ω := Ω) s ▸ sum_mem fun β _ => h β β

end IsFormOver

theorem exists_span_le (ι : ℂ ≃+* ℂ_[2]) {n : ℕ} (v : Fin (g + n) → Fin g → ℂ) :
    ∃ e : Fin g → Fin (g + n), ∀ i, v i ∈ span (Charts.integers ι) (Set.range fun a => v (e a)) := by
  induction n with
  | zero => exact ⟨id, fun i => subset_span ⟨i, rfl⟩⟩
  | succ n ih =>
    change Fin (g + n + 1) → _ at v
    obtain ⟨c, relation, j, hj⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent ℂ v => by
      simpa using h.fintype_card_le_finrank
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖ι (c i)‖
    have nonzero : c i ≠ 0 := fun h => hj (by simpa [h] using hi j)
    obtain ⟨e, he⟩ := ih fun j => v (i.succAbove j)
    refine ⟨fun a => i.succAbove (e a), i.forall_iff_succAbove.2 ⟨?_, he⟩⟩
    rw [i.sum_univ_succAbove, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ nonzero] at relation
    simp only [relation, smul_neg, Finset.smul_sum, smul_smul]
    exact neg_mem <| sum_mem fun j _ => Submodule.smul_mem _ (⟨(c i)⁻¹ * c (i.succAbove j), by
      simpa [Charts.mem_integers] using inv_mul_le_one_of_le₀ (hi _) (norm_nonneg _)⟩ : Charts.integers ι) (he j)

theorem exists_parameters_of_generates (hΩ : IsPeriodMatrix Ω) {n : ℕ} {w : Fin n → Quarter g → ℂ}
    (generates : Generates ι Ω fun i => thetaForm Ω (w i)) (hw : ∀ i, IsFormOver Ω F (w i)) (hs : IsFormOver Ω F s)
    (integral : SupLE ι 1 (thetaForm Ω s)) (one : thetaForm Ω s 0 = 1) (even : (thetaForm Ω s).Even) :
    ∃ r, AreParameters ι Ω r ∧ ∀ j, IsFormOver Ω F (r j) := by
  obtain ⟨per, h, -⟩ := exists_isFrame hΩ.1 isUnit_one
  obtain ⟨D, hD⟩ : ∃ D : (Quarter g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ t, fderiv ℂ (thetaForm Ω t) 0 = 0 ↔ D t = 0 :=
    ⟨.pi fun a => (ContinuousLinearMap.apply ℂ ℂ (per⁻¹ *ᵥ Fin.append (Pi.single a 1) 0)).toLinearMap ∘ₗ differential hΩ,
      fun t => by
        rw [h.fderiv_eq_zero_iff (thetaForm_mem hΩ t)]
        simp [constantCoeff_pderiv_frameGerm per ((thetaForm_mem hΩ t).1 0), funext_iff, fderiv_thetaForm hΩ]⟩
  let u : Fin (g + n) → Quarter g → ℂ := Fin.append 0 fun i => w i - thetaForm Ω (w i) 0 • s
  have hu (i) : IsFormOver Ω F (u i) ∧ SupLE ι 1 (thetaForm Ω (u i)) ∧ thetaForm Ω (u i) 0 = 0 := by
    induction i using Fin.addCases with
    | left a => simp [u, IsFormOver, SupLE]
    | right i =>
      have k := ((generates _).1 (subset_span ⟨i, rfl⟩)).2
      simpa [u, one] using And.intro ((hw i).sub (hs.smul (hw i).origin)) (k.sub (integral.smul k.origin))
  obtain ⟨e, he⟩ := exists_span_le ι fun i => D (u i)
  refine ⟨fun j => j.elim s fun a => u (e a), ⟨by simp [Option.forall, one, hu], even,
    Option.forall.2 ⟨integral, fun _ => (hu _).2.1⟩, fun t ht _ => ?_⟩, Option.forall.2 ⟨hs, fun _ => (hu _).1⟩⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((generates _).2 ⟨thetaForm_mem hΩ t, ht⟩)
  have sum : D (t - ∑ i, b i • w i) = 0 := by simp only [← hD]; simp [hb]
  have mem : D t ∈ span (Charts.integers ι) (Set.range fun a => D (u (e a))) := by
    simp only [map_sub, sub_eq_zero, map_sum, LinearMap.map_smul_of_tower] at sum
    refine sum ▸ sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    simpa [u, (hD s).1 (fderiv_eq_zero_of_even ((thetaForm_mem hΩ s).1 0) even)] using he (Fin.natAdd g i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  refine ⟨fun a => c a, fun a => (c a).2, (hD _).2 ?_⟩
  simp only [map_sub, sub_eq_zero, map_sum, map_smul]
  exact hc.symm

theorem exists_parameters (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) (hF : ∀ c, IsAlgebraic ℚ c → c ∈ F)
    (ratio : ∀ β β', null Ω β / null Ω β' ∈ F) : ∃ r, AreParameters ι Ω r ∧ ∀ j, IsFormOver Ω F (r j) := by
  obtain ⟨s, hs, one, even⟩ := H.even
  obtain ⟨β₀, hβ⟩ : ∃ β, null Ω β ≠ 0 := Function.ne_iff.1 fun h : null Ω = 0 => by simp [thetaForm_origin, h] at one
  have defined {s} (h : ∀ β, IsAlgebraic ℚ (s β * null Ω β₀)) : IsFormOver Ω F s := fun β β' => by
    simpa only [mul_assoc, mul_div_cancel₀ _ hβ] using mul_mem (hF _ (h β)) (ratio β' β₀)
  obtain ⟨n, w, hw, generates⟩ := exists_algebraic_generators hΩ H hβ
  obtain ⟨t, ht, algebraic⟩ := exists_algebraic_form hΩ H hβ (c := 4) (by simp) s
  obtain ⟨c, hc, neg⟩ := exists_thetaForm_neg hΩ
  obtain ⟨u, hu, e⟩ : ∃ u, IsFormOver Ω F u ∧
      thetaForm Ω u = thetaForm Ω s + (2 : ℂ) • (thetaForm Ω t + fun x => thetaForm Ω t (-x)) := by
    refine ⟨_, ((defined algebraic).add (defined (s := fun β => c β * (s + (4 : ℂ) • t) (-β)) fun β =>
      (mul_assoc (c β) ..).symm ▸ (hc β).mul (algebraic _))).smul (inv_mem (ofNat_mem F 2)), funext fun x => ?_⟩
    rw [map_smul, map_add, Pi.smul_apply, Pi.add_apply, neg]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, even x]
    ring
  have sum : SupLE ι 1 (thetaForm Ω t + fun x => thetaForm Ω t (-x)) := ht.add fun x => by simpa using ht (-x)
  have unit : ‖ι (thetaForm Ω u 0)‖ = 1 := by
    have lt := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_two_lt_one ι) sum.origin
    rw [← norm_mul, ← map_mul] at lt
    rw [e, Pi.add_apply, one, map_add, map_one, Pi.smul_apply, smul_eq_mul,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (norm_one.trans_ne lt.ne'), norm_one, max_eq_left lt.le]
  refine exists_parameters_of_generates hΩ generates (fun i => defined (hw i)) (hu.smul (inv_mem hu.origin)) ?_ ?_ ?_ <;>
    rw [map_smul]
  · exact .smul (e ▸ hs.add (sum.smul (norm_two_lt_one ι).le)) (by simp [unit])
  · exact inv_mul_cancel₀ fun h => by simp [h] at unit
  · exact fun x => by simp [e, even x, add_comm]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
