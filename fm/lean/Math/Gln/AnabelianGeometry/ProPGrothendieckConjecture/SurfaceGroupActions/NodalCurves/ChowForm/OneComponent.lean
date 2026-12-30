import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.DeterminantProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.SectionValues

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical

theorem ch1_all : ComponentChowForm := by
  intro k _ _ _ M E h m w Z hm hdeg hw hZ
  have : Infinite M.FunctionFieldPlace := infinite_places
  have hinf : ∀ z : Fin m → M.FunctionFieldPlace, ¬ ∀ P, P ∈ Set.range z := fun z hz =>
    Set.infinite_univ ((Set.finite_range z).subset fun P _ => hz P)
  by_cases h0 : ∀ j, w j = 0
  · refine ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, by simp, fun a b => ?_, fun a z _ hz _ => ?_⟩
    · simp [e2, hZ, h0]
    · exact (hinf z fun P => (hz P).mp (by simp [hZ, h0])).elim
  push Not at h0
  set A : Dv k M.F := dw k (1 : M.F) + E with hA
  have hAd : deg A = m := by rw [hA, deg_add, deg_form_divisor_one, hdeg]
  have hwA : ∀ j, w j ∈ RiemannRochSubspace₄ A := fun j => by
    have := hw j
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, sub_neg_eq_add] at this
    exact Submodule.subset_span this
  have hS : ∀ a : Fin h → k, ∑ j, a j • w j ∈ RiemannRochSubspace₄ A := fun a =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hwA j)
  have hZ' : ∀ a P, Z a P ↔ ∑ j, a j • w j = 0 ∨ -A P < ord P (∑ j, a j • w j) := by
    intro a P
    rw [hZ]
    refine or_congr_right' fun a0 => ?_
    rw [ordw_eq_ord_add_ordw_one P a0, hA, Finsupp.add_apply, form_divisor_apply_eq_formOrder]
    omega
  obtain ⟨j, hj⟩ := h0
  have hex : ∃ w ∈ RiemannRochSubspace₄ A, w ≠ 0 := ⟨_, hwA j, hj⟩
  obtain ⟨G, hG, hd⟩ := ch1_gen M
  have := riemannRochSpace_finiteDimensional (A + G)
  have := riemannRochSpace_finiteDimensional (A + (A + G))
  have hU : Module.finrank k (RiemannRochSubspace₄ (A + G)) = m := by
    have := hd A hex
    omega
  have hT : Module.finrank k (RiemannRochSubspace₄ (A + (A + G))) = 2 * m := by
    have := hd (A + A) ⟨_, ch1_mul (hwA j) (hwA j), mul_ne_zero hj hj⟩
    rw [add_assoc, deg_add] at this
    omega
  let μ : (Fin h → k) →ₗ[k] RiemannRochSubspace₄ (A + G) →ₗ[k] RiemannRochSubspace₄ (A + (A + G)) := LinearMap.mk₂ k
    (fun a u => ⟨(∑ j, a j • w j) * u, ch1_mul (hS a) u.2⟩)
    (fun a b u => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib, add_mul]))
    (fun c a u => Subtype.ext (by simp [mul_smul, ← Finset.smul_sum]))
    (fun a u v => Subtype.ext (by simp [mul_add]))
    (fun c a u => Subtype.ext (by simp))
  have hμ : ∀ a u, (μ a u : M.F) = (∑ j, a j • w j) * u := fun _ _ => rfl
  obtain ⟨F, h1, h2, h3, h4⟩ := ch1_alg hU hT μ
  refine ⟨F, h1, h2, fun a b => ?_, fun a z hz hza hE => ?_⟩
  · simp only [hZ']
    rw [h3, ← ch1_common (by omega) hG hd hex (hS a) (hS b)]
    constructor
    · rintro ⟨u, v, huv, e⟩
      exact ⟨u, u.2, v, v.2, by simpa using huv, congrArg Subtype.val e⟩
    · rintro ⟨u, hu, v, hv, huv, e⟩
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, by simpa using huv, Subtype.ext e⟩
  · have a0 : ∑ j, a j • w j ≠ 0 := fun e => hinf z fun P => (hza P).mp ((hZ' a P).mpr (Or.inl e))
    have hA0 : ∀ l, A (z l) = 0 := fun l => by rw [hA, Finsupp.add_apply, form_divisor_apply_eq_formOrder, (hE l).1, (hE l).2, add_zero]
    have o1 := ch1_ord hAd (hS a) a0 hz fun l => ((hZ' a _).mp ((hza _).mpr ⟨l, rfl⟩)).resolve_left a0
    have o2 : ∀ P, P ∉ Set.range z → ord P (∑ j, a j • w j) ≤ -A P := fun P hP =>
      not_lt.mp fun hl => hP ((hza P).mp ((hZ' a P).mpr (Or.inr hl)))
    choose s s0 hs using fun l => exists_ord_eq (z l) (G (z l))
    have hs1 : ∀ l, ord (z l) (s l) = (A + G) (z l) := fun l => by rw [hs, Finsupp.add_apply, hA0, zero_add]
    have hs2 : ∀ l, ord (z l) (s l) = (A + (A + G)) (z l) := fun l => by
      rw [hs1, Finsupp.add_apply A (A + G), hA0, zero_add]
    have hmem : ∀ (b : Fin h → k) l, ∑ j, b j • w j ∈ (z l).1 := fun b l => by
      have := ch1_mem (P := z l) one_ne_zero (by rw [ord_one, hA0]) (hS b)
      rwa [one_mul] at this
    have hev : ∀ b v l, sectionValues₂ _ z s s0 hs2 (μ b v) l = CoordinatisedFunctionField.ev (z l) (∑ j, b j • w j) * sectionValues₂ _ z s s0 hs1 v l := by
      intro b v l
      change CoordinatisedFunctionField.ev (z l) (s l * ((∑ j, b j • w j) * v)) = _ * CoordinatisedFunctionField.ev (z l) (s l * v)
      rw [mul_left_comm, place_ev_mul₂ _ (hmem b l) (ch1_mem (s0 l) (hs1 l) v.2)]
    obtain ⟨c, hc, H⟩ := h4 a (sectionValues₂ _ z s s0 hs2) (sectionValues₂ _ z s s0 hs1)
      (fun u hu => Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val hu)).resolve_left a0))
      (fun u hu => Subtype.ext ((div_eq_zero_iff.mp (hG _ (ch1_div s0 hs1 a0 o1 o2 u hu))).resolve_right a0))
      (fun t => ⟨fun ht => ⟨⟨_, ch1_div s0 hs2 a0 o1 o2 t ht⟩, Subtype.ext (mul_div_cancel₀ _ a0)⟩, by
        rintro ⟨u, rfl⟩
        funext l
        rw [hev, (place_ev_eq_zero_iff _ (hmem a l)).mpr ((val_lt_one_iff _ _).mpr (Or.inr (by rw [o1, hA0]; simp))), zero_mul]
        rfl⟩)
    exact ⟨c, hc, fun b => H b _ (hev b)⟩

theorem ch1_of_nrm : FunctionAndNormValues₂ → ComponentChowForm := fun _ => ch1_all
end ProPGrothendieck.NodalCurveReduction
