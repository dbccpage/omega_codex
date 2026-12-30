import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GradedOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.PointCount

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Weil Filter Finset Super Module Setting Ground

variable [Ground]

theorem s_part : St_part := fun P e z id dgr cm => by
  have k (j) : ∀ y ∈ dg P j ⊓ LinearMap.range e, ac P z y ∈ dg P j ⊓ LinearMap.range e := fun y ⟨m, x, h⟩ =>
    ⟨ac_mem z j y m, ac P z x, by rw [← h]; exact LinearMap.congr_fun cm.eq x⟩
  have r (j) : rootsOn z (dg P j ⊓ LinearMap.range e) = ((ac P z).restrict (k j)).charpoly.roots := dite_eq_left _
  have w (j) : ∀ a ∈ rootsOn z (dg P j ⊓ LinearMap.range e), ‖a‖ ^ 2 = modulus z ^ j := fun a m =>
    have ⟨_, a, b, c⟩ := exists_eigen _ (r j ▸ m); norm_eigen a.1 b c
  have t (n : ℕ) : H.str (e * ac P (z ^ n)) = ∑ j ∈ range (2 * P.d + 1), (-1) ^ j * ((rootsOn z (dg P j ⊓ LinearMap.range e)).map (· ^ n)).sum := by
    have h (j) : ∀ y ∈ dg P j, (e * ac P (z ^ n)) y ∈ dg P j := fun y m => dgr j _ (ac_mem _ j y m)
    rw [str_eq h]
    refine sum_congr rfl fun j _ => congrArg _ ?_
    let g : dg P j →ₗ[ℂ] ↥(dg P j ⊓ LinearMap.range e) := ((e * ac P (z ^ n)) ∘ₗ (dg P j).subtype).codRestrict _ fun y => ⟨h j y y.2, _, rfl⟩
    rw [r, show (e * ac P (z ^ n)).restrict (h j) = Submodule.inclusion inf_le_left ∘ₗ g from rfl, LinearMap.trace_comp_comm']
    refine .trans (congrArg _ ?_) (GaussianCohomology.Weil.trace_pow_complex _ n)
    rw [End.pow_restrict]
    refine LinearMap.ext fun ⟨y, m, x, h⟩ => Subtype.ext ?_
    subst h
    change (e * ac P (z ^ n) * e) x = (ac P z ^ n * e) x
    rw [ac_pow, (cm.pow_right n).eq, mul_assoc, id]
  refine ⟨w, t, fun l h => LinearMap.ext fun y => ?_⟩
  have := weights (β := 0) (D := 2 * P.d + 1) l w (by simp) fun n p => by rw [← t, h n p]; simp
  induction y using DirectSum.Decomposition.inductionOn (dg P) with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | @homogeneous j y =>
    obtain l | l := lt_or_ge (2 * P.d) j
    · exact (dg_eq_bot_of_two_mul_lt l).le (dgr j y y.2)
    have := congrArg Multiset.card ((r j).symm.trans (this j (by omega)))
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree] at this
    exact (Submodule.finrank_eq_zero.1 this).le ⟨dgr j y y.2, _, rfl⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
