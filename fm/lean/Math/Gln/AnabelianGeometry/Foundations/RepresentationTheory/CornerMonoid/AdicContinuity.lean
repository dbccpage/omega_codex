import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.WittArtinianReduction
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.AdicLift

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel Topology Filter

section
variable {W : Type} [CommRing W] {p : W}

theorem eq_of_forall_quotient_pow_eq (hc : IsAdicComplete (Ideal.span {p}) W) (x y : W)
    (h : ∀ κ, Ideal.Quotient.mk (Ideal.span {p ^ κ}) x = Ideal.Quotient.mk (Ideal.span {p ^ κ}) y) :
    x = y := by
  have := hc.toIsHausdorff.haus (x - y) (fun n => (AdicLiftOfCompatibleSystem.smod_iff (p := p) n _ _).2 (by
    rw [map_sub, h n, sub_self, map_zero]))
  exact sub_eq_zero.1 this

theorem matrix_eq_of_forall_map_quotient_pow_eq₂ {m n : Type} (hc : IsAdicComplete (Ideal.span {p}) W) (A B : Matrix m n W)
    (h : ∀ κ, A.map (Ideal.Quotient.mk (Ideal.span {p ^ κ})) = B.map (Ideal.Quotient.mk (Ideal.span {p ^ κ}))) :
    A = B := by
  ext i j
  exact eq_of_forall_quotient_pow_eq hc _ _ (fun κ => congrFun (congrFun (h κ) i) j)

theorem exists_matrix_lift_of_compatible {m n : Type} (hc : IsAdicComplete (Ideal.span {p}) W) (M : ∀ κ, Matrix m n (PowerQuotientRing W p κ))
    (hM : ∀ κ, (M (κ + 1)).map (red W p κ) = M κ) :
    ∃ A : Matrix m n W, ∀ κ, A.map (Ideal.Quotient.mk (Ideal.span {p ^ κ})) = M κ := by
  have : ∀ i j, ∃ x : W, ∀ κ, Ideal.Quotient.mk (Ideal.span {p ^ κ}) x = M κ i j := fun i j =>
    AdicLiftOfCompatibleSystem.lift hc (fun κ => M κ i j) (fun κ => congrFun (congrFun (hM κ) i) j)
  choose A hA using this
  exact ⟨Matrix.of A, fun κ => by ext i j; exact hA i j κ⟩

end

section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_of_eventually_p_pow_dvd_sub {T : Type} [TopologicalSpace T] (W0 : Subring (PadicAlgCl p))
    (hn : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (hnu : ¬ IsUnit (p : W0)) (f : T → W0)
    (hf : ∀ κ t, ∀ᶠ t' in 𝓝 t, (p : W0) ^ κ ∣ f t' - f t) : Continuous f := by
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    by_contra hc
    push_neg at hc
    have h1 : ‖((1 : W0) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ 1‖ := by
      rw [pow_one]; simpa using hc
    obtain ⟨c, hc'⟩ := (hn 1 1).1 h1
    exact hnu (isUnit_iff_exists_inv.2 ⟨c, by rw [pow_one] at hc'; exact hc'.symm⟩)
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ, hκ⟩ := exists_pow_lt_of_lt_one hε hp1
  filter_upwards [hf κ t] with t' ht'
  rw [dist_eq_norm]
  have := (hn κ (f t' - f t)).2 ht'
  rw [norm_pow] at this
  calc ‖f t' - f t‖ = ‖((f t' - f t : W0) : PadicAlgCl p)‖ := rfl
    _ ≤ ‖(p : PadicAlgCl p)‖ ^ κ := this
    _ < ε := hκ

end

end Hzk
end G
end PadicSections
