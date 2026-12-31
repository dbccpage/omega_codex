import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SecondReduction
open HE HR
open InductionInGroup BrauerInductionTensorProduct InductiveInvariant FiniteQuotientRepresentations LocalFrobenius ProductOverDivisor EulerProducts₂ DivisorPushforward₃ TwistingFormula
theorem rg (l : ℕ) [Fact l.Prime] : IsAdmissibleCoefficientRing l (PadicAlgClosure₃ l) := by
  have : Algebra.IsAlgebraic ℤ_[l] (PadicAlgClosure₃ l) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[l])).2 inferInstance
  refine Or.inr (integralClosure.isFractionRing_of_algebraic fun x hx => ?_)
  rwa [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l], map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])] at hx
theorem rt (hB : B1) (hM : Monomiality) (h1 : E1) (h2 : E2) : CoefficientRingSecondCondition := by
  intro l p _ ka K _ _ _ hb Rr S J c₀ D a hF hT hFW H χ χ' d d' M W hA rχ rM rχ' rW hQ _
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hb H h).2
  have L : EulerProductFacts p K (PadicAlgClosure₃ l) := h2 l p ka K hb _
  obtain ⟨N, hN, hl, _, hW, hk⟩ := ker rM
  have := fi hN
  have h := hA.1
  have zS : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ S := iz_antitone Set.subset_union_right
  have zR : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ Rr := iz_antitone Set.subset_union_left
  have n1 : ∀ g ∈ H, g ∈ InertiaOff₂ Rr → g ∈ N := fun g a b => hk g a (rM.2.2 g a b)
  obtain ⟨ι, _, Hs, μ, e, V, ε, hs, hd, key⟩ := dec hB hM (rg l) hl hW
  have h' := fun i => op_le hN (hs i).1
  have r0 := isOpenKernelRepresentation_mono rχ h le_rfl (Set.empty_subset _)
  have r1 := fun i => isOpenKernelRepresentation_mul (isOpenKernelRepresentation_mono rχ (h' i) (hs i).2.1 le_rfl) (isOpenKernelRepresentation_of_trivial_on ⟨(hs i).2.2.1.1, fun g hg => o1_one.2 ((hs i).2.2.2 g hg).1⟩
    (hs i).1 hN fun g x => n1 g ((hs i).2.1 x))
  have r2 := fun i => isOpenKernelRepresentation_mono (r1 i) (h' i) le_rfl (Set.empty_subset _)
  have hc := divisorCondition E hF hT h r0
  refine lt E L hN hl (fun g x => n1 g x.1 (zR x.2)) Set.subset_union_right hW
    (fun i => ⟨(hs i).1, (hs i).2.1, rn_sc (hs i).2.2.1.1 (hs i).2.2.1.2.1 (hs i).2.2.2⟩) key
    (isOpenKernelRepresentation_mul (isOpenKernelRepresentation_mono hF.wi.2.2.1 h le_top zS) (isOpenKernelRepresentation_mono rχ h le_rfl zR)) (isOpenKernelRepresentation_mono (rf_sc_up_of_rf rχ' rW) h le_rfl Set.subset_union_left)
    (fun i => divisorCondition E hF hT (h' i) (r2 i) (e i)) (fun i => ?_) (by_contra fun o => ((hc d).2.2 _ o).1 rfl) fun s hs0 => ?_
  · obtain ⟨u1, u2, u, v, u3, u4, u5, u6⟩ := (hs i).2.2.1
    obtain ⟨w, w0, w1⟩ := ord rχ
    have := hFW (Hs i) (χ * μ i) χ' _ _ (V i) W ⟨h' i, fun g hg => (hs i).1 (n1 g (hA.2 hg)
      (hg.elim (zR ·) fun x => wildInertiaOver_subset_inertiaOff hF.fin.2.2.1.symm (hF.wi.1 x)))⟩ (r1 i)
      (isOpenKernelRepresentation_of_trivial_on ⟨u2, fun g hg => ((hs i).2.2.2 g hg).2⟩ (hs i).1 hN fun g x => n1 g ((hs i).2.1 x))
      (isOpenKernelRepresentation_mono rχ' (h' i) (hs i).2.1 le_rfl) (isOpenKernelRepresentation_mono rW (h' i) (hs i).2.1 le_rfl)
      ⟨(r1 i).1, u2, w * u, v, by rw [Nat.cast_mul]; exact (Nat.cast_ne_zero.2 w0).isUnit.mul u3, u4, u5, fun g hg => ⟨by
        rw [Pi.mul_apply, mul_pow, pow_mul, w1 g ((hs i).2.1 hg), mul_comm w, pow_mul, (u6 g hg).1]; simp, (u6 g hg).2⟩⟩ trivial
    rwa [← mul_assoc, sc_sc] at this
  · rw [← hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushforward_eq_relIndex_mul E h (h' i) (hs i).2.1 hs0 (c := fun s => e i * (ee H s * D s + a H χ s)) (hc (e i)).1 fun t => ?_]
    · ring
    · have := (hT H χ h r0).2.2 _ (hs i).2.1 _ (h' i) (r2 i) (fun g x y => by
        have := hk g x (hQ g x y)
        exact ⟨(hs i).1 this, by rw [Pi.mul_apply, ((hs i).2.2.2 g this).1, mul_one]⟩) t
      linear_combination (e i : ℤ) * this
theorem rs (hB : B1) (hM : Monomiality) (h1 : E1) (h2 : E2) : CoefficientRingThirdCondition := by
  intro l p _ ka K _ _ _ hb R _ _ _ hR Rr a d M hT rM
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hb H h).2
  have L : EulerProductFacts p K R := h2 l p ka K hb _
  obtain ⟨N, hN, hl, _, hW, hk⟩ := ker rM
  have := fi hN
  have h : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  have n1 : ∀ g, g ∈ InertiaOff₂ Rr → g ∈ N := fun g b => hk g trivial (rM.2.2 g trivial b)
  obtain ⟨ι, _, Hs, μ, e, V, ε, hs, hd, key⟩ := dec hB hM hR hl hW
  have h' := fun i => op_le hN (hs i).1
  have r1 := fun i => isOpenKernelRepresentation_of_trivial_on ⟨(hs i).2.2.1.1, fun g hg => o1_one.2 ((hs i).2.2.2 g hg).1⟩ (hs i).1 hN fun g _ => n1 g
  have r2 := fun i => isOpenKernelRepresentation_mono (r1 i) (h' i) le_rfl (Set.empty_subset _)
  refine ⟨fun U => ∑ i, ε i * pu p ⊤ (Hs i) (fun s => e i * a (Hs i) (μ i) s) (epsilon fun s => below s = U), ?_⟩
  intro S J c₀ D hF hFW d' W rW
  have zS : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ S := iz_antitone Set.subset_union_right
  have zR : InertiaOff₂ (Rr ∪ S) ⊆ InertiaOff₂ Rr := iz_antitone Set.subset_union_left
  have hD := hF.fin.2.2.2.2.2
  refine lt E L hN hl (fun g x => n1 g (zR x.2)) Set.subset_union_right hW
    (fun i => ⟨(hs i).1, (hs i).2.1, rn_sc (hs i).2.2.1.1 (hs i).2.2.1.2.1 (hs i).2.2.2⟩) key
    (isOpenKernelRepresentation_mono hF.wi.2.2.1 h le_top zS) (isOpenKernelRepresentation_mono rW h le_rfl Set.subset_union_left)
    (fun i => divisorCondition E hF hT (h' i) (r2 i) (e i)) (fun i => ?_) ?_ fun s hs0 => ?_
  · have := hFW (Hs i) (μ i) 1 _ _ (V i) W ⟨h' i, fun g hg => (hs i).1 (n1 g
      (hg.elim (zR ·) fun x => wildInertiaOver_subset_inertiaOff hF.fin.2.2.1.symm (hF.wi.1 x)))⟩ (r1 i)
      (isOpenKernelRepresentation_of_trivial_on ⟨(hs i).2.2.1.2.1, fun g hg => ((hs i).2.2.2 g hg).2⟩ (hs i).1 hN fun g _ => n1 g)
      (rf_o1_one (h' i)) (isOpenKernelRepresentation_mono rW (h' i) le_top le_rfl) (hs i).2.2.1 trivial
    rwa [sc_one, sc_sc] at this
  · have : D ⊤ = 0 := by_contra fun o => (hD.2.2 _ o).1 rfl
    simp [this]
  have e1 : ∀ i, pu p ⊤ (Hs i) (fun s => e i * (ee (Hs i) s * D s + a (Hs i) (μ i) s)) s =
      (Hs i).relIndex ⊤ * (e i * D s) + pu p ⊤ (Hs i) (fun s => e i * a (Hs i) (μ i) s) s := fun i => by
    rw [← pushforward_eq_relIndex_mul E h (h' i) le_top hs0 (c := fun s => e i * D s) (c' := fun s => e i * (ee (Hs i) s * D s))
      (fun g x t => by simp only [hD.1 g x]) (fun t => by simp only [ee, Subgroup.relIndex_top_left]; push_cast; ring),
      ← pushforward_add E h (h' i) le_top hs0]
    congr 1; funext t; simp only [Pi.add_apply, mul_add]
  simp only [e1]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← hd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  split_ifs with h0
  · obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj _ _ (epsilon_spec (p := fun t : ClosureValuationSubring K => below t = below s) ⟨s, rfl⟩).symm
    simp only [← hg, pushforward_act₂ (Subgroup.mem_top g)]
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [pushforward_eq_zero (divisor_eq_zero_of_not_isPlaceOff (S := Rrᶜ) (fun t ht => ?_) fun o => h0 ⟨o.1, not_not.1 o.2⟩), mul_zero]
    have := (hT _ _ (h' i) (r2 i)).2.1 t (right_ne_zero_of_mul ht)
    exact ⟨this.1, not_not.2 this.2⟩

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SecondReduction
