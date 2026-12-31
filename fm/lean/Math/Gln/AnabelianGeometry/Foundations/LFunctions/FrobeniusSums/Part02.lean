import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusSums.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusSums.RemovingEulerFactors
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.AdditiveCharacterUniformizers
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula IntegralDerivations DifferentAndSwanConductor CoverConductors FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ RemovingEulerFactors
theorem frobeniusSum_one_implication_holds : HeckeRootsImplication := by
  intro hb hK hR hE hI hD _ hN h0 hX l p _ ka K _ _ _ hB V t H Z χ ht hH hZ h
  obtain ⟨ka', K', _, _, _, j, i, r, b, pi, D⟩ := ex hE hI hB hH
  obtain ⟨a1, a2, _, _, a3⟩ := id D.bs
  obtain ⟨g, K0, om, hW, k0⟩ := exists_wDat_and_dd hD hI hB D.bs ht _ D.fx fun s hs => b.symm ⟨mk H s, out_ne hs⟩
  obtain ⟨ψ, hψ⟩ := psiEx_holds l ka'
  have hv : FunctionalEquationEnv g K0 om ψ pi := ⟨a3, hW, hψ, D.un⟩
  have hr : 1 ≤ r := by
    obtain ⟨s, hs⟩ := RankOneTwistsMain.up1 V.1
    have x := b.symm ⟨mk H s, out_ne (RankOneTwistsMain.nt (hs ▸ V.2.2))⟩
    exact Nat.pos_of_ne_zero fun e => frobeniusDegree_ne_zero D.ek hH (b x).2 (by rw [D.dg, e, zero_mul])
  obtain ⟨μ, m1, m2⟩ := lift h
  obtain ⟨T, hT⟩ := CoverConductors.fs D hZ
  obtain ⟨f, ch, u, v, w⟩ := rc D hR (isOpenKernelRepresentation_mono m1 hH le_rfl Set.subset_union_left) hT
  have f1 : ∀ x ∈ f.support, f x = 1 := fun x hx => by
    have z := (hT x).1 (v hx)
    refine le_antisymm (conductor_le_of_conductorBound D u w ((hN l p ka K hB H H 1 μ _ 1 0 le_rfl hH (b x).2 (rf_o1_one hH) (isOpenKernelRepresentation_mono m1 hH le_rfl (by simp))
      (fun a ha y => ⟨ha, o1_one.1 (m1.2.2 a ha (.inr (wildInertiaOver_mono (by simpa using z) y)))⟩) (one_mul _).symm).1
      ⟨le_rfl, Z, 0, hZ, z, rf_o1_one hH, fun _ _ _ _ _ => by simp [dv, o1]⟩)) (RankOneTwistsPart01.sup u.1.1 hx)
  have s1 := frobenius_sum_eq_ite_dvd (ch := ch) D h.1 hr hT fun x hx => (w x fun e => hx (v e)).trans (m2 _ (H.inv_mem (fm D x)))
  obtain ⟨R, r1, r2, r3⟩ := eul D h0 hr v u.1.2.1
  obtain ⟨P, Q, b1, b2, b3⟩ : ∃ P Q : Multiset (PadicAlgClosure₃ l), (∀ m, 1 ≤ m → tS pi f.support (fun _ => 1) ch m = psm Q m - psm P m) ∧
      (∀ b ∈ P + Q, ‖b‖ = 1) ∧ (P.card : ℤ) - Q.card = 2 * g - 2 + f.deg := by
    by_cases f0 : f = 0
    · subst f0
      obtain ⟨P, Q, b1, b2, b3, -⟩ := hb l p a1 a2 ka' K' g K0 om ψ pi hv ∅ ch ⟨u.1.2.1, u.1.2.2.1, fun x hx _ => u.1.2.2.2 x (Subgroup.subset_closure
        ⟨hx, fun w => BoundedPoleProjection.of_mem (sub_mem ((w.1.valuation_le_one_iff _).1 (hx w).le) (one_mem _))⟩)⟩
      exact ⟨P, Q, fun m hm => (b1 m hm).1, b2, b3⟩
    · obtain ⟨P, b1, b2, b3, -⟩ := hK l p a1 a2 ka' K' g K0 om ψ pi hv f ch u f0
      exact ⟨P, 0, fun m hm => by simpa [psm, ps] using (b1 m hm).1, by simpa using b2, by simpa using b3⟩
  obtain ⟨P', p1, p2, p3⟩ := exists_multiset_powerSum_nth_roots h0 hr (P + R) fun y hy => (Multiset.mem_add.1 hy).elim (fun e => b2 y (by simp [e])) (r1 y)
  obtain ⟨Q', q1, q2, q3⟩ := exists_multiset_powerSum_nth_roots h0 hr Q fun y hy => b2 y (by simp [hy])
  refine ⟨P', Q', ⟨fun b hb => (Multiset.mem_add.1 hb).elim (p1 b) (q1 b), fun n hn => ?_⟩, ?_⟩
  · simp only [o1, Matrix.trace_fin_one_of]
    rw [s1, p3, q3]
    split_ifs with z
    · have a := Nat.div_pos (Nat.le_of_dvd hn z) hr
      rw [psm_add_multiset]
      linear_combination r * (b1 _ a - r3 _ a)
    · simp
  have e : ∀ x, epsilon (IsOrderOfDifferential H (algebraMap K _ t) (b x).1.out) = K0 x := fun x =>
    ((hX l p ka K hB V t H ht hH).1 _ (b x).2).1.unique (epsilon_spec ⟨_, k0 x _ (D.comapEqPlace₂ x)⟩) (k0 x _ (D.comapEqPlace₂ x))
  have d1 : f.deg = ∑ x ∈ f.support, (x.deg : ℤ) := Finset.sum_congr rfl fun x hx => by simp [f1 x hx]
  rw [eH, fa b _ fun o e => finsum_eq_if.trans (if_neg fun a => a e)]
  simp only [e, D.dg, ← hT, eq_true (b _).2, finsum_true, mul_add]
  rw [finsum_add_distrib, finsum_eq_sum_of_support_subset (s := K0.support), finsum_eq_sum_of_support_subset (s := T)]
  · have d2 : ∑ x ∈ K0.support, K0 x * x.deg = 2 * g - 2 := hW.2.1
    have d3 := Finset.sum_sdiff (f := fun x => (x.deg : ℤ)) v
    rw [Finset.sum_congr (s₁ := T) (g := fun x => (r : ℤ) * x.deg) rfl fun x hx => by simp [hx],
      Finset.sum_congr (s₁ := K0.support) (g := fun x => (r : ℤ) * (K0 x * x.deg)) rfl fun x _ => by push_cast; ring,
      ← Finset.mul_sum, ← Finset.mul_sum, p2, q2, Multiset.card_add, r2, d2, ← d3, ← d1]
    push_cast
    linear_combination r * b3
  · exact fun x hx => by_contra fun a => hx (by simp [show x ∉ T from a])
  · exact fun x hx => by_contra fun a => hx (by simp [Finsupp.notMem_support_iff.1 a])
  · exact K0.support.finite_toSet.subset fun x hx => by_contra fun a => hx (by simp [Finsupp.notMem_support_iff.1 a])
  · exact T.finite_toSet.subset fun x hx => by_contra fun a => hx (by simp [show x ∉ T from a])
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
