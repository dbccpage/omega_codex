import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_alt_sum {K ι : Type} [Field K] [DecidableEq ι] (f : ι → ι → K) (h0 : ∀ i, f i i = 0)
    (h1 : ∀ i j, f i j = - f j i) (s : Finset ι) : ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h0 a, zero_add]
    have e : ∑ i ∈ s, ∑ j ∈ insert a s, f i j = ∑ i ∈ s, f i a + ∑ i ∈ s, ∑ j ∈ s, f i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_insert ha
    rw [e, ih, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [h1 a i]; ring

theorem nondegenerate_alternating_eq_sum_hyperbolic {K : Type} [Field K] : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (om : V →ₗ[K] V →ₗ[K] K), Module.finrank K V = n →
    (∀ x, om x x = 0) → (∀ x, (∀ y, om x y = 0) → x = 0) →
    ∃ (g : ℕ) (A B : Fin g → V →ₗ[K] K), g + g = n ∧
      ∀ x y, om x y = ∑ k, (A k x * B k y - B k x * A k y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ om hn h0 hnd
    have hsk : ∀ x y, om x y = - om y x := by
      intro x y
      have h := h0 (x + y)
      simp only [map_add, LinearMap.add_apply, h0, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    by_cases hV : ∀ x : V, x = 0
    · have : Subsingleton V := ⟨fun a b => by rw [hV a, hV b]⟩
      refine ⟨0, fun k => k.elim0, fun k => k.elim0, ?_, fun x y => ?_⟩
      · rw [← hn, Module.finrank_zero_of_subsingleton]
      · rw [hV x]; simp
    · obtain ⟨x0, hx0⟩ := not_forall.1 hV
      have hy : ∃ y, om x0 y ≠ 0 := by
        by_contra hc
        exact hx0 (hnd x0 fun y => by_contra fun h => hc ⟨y, h⟩)
      obtain ⟨y1, hy1⟩ := hy
      obtain ⟨y0, hxy⟩ : ∃ y0, om x0 y0 = 1 :=
        ⟨(om x0 y1)⁻¹ • y1, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy1]⟩
      have hyx : om y0 x0 = -1 := by rw [hsk, hxy]
      let φ : V →ₗ[K] K × K := (om x0).prod (om y0)
      have hφ : Function.Surjective φ := by
        rintro ⟨s, t⟩
        refine ⟨s • y0 - t • x0, ?_⟩
        show (om x0 (s • y0 - t • x0), om y0 (s • y0 - t • x0)) = (s, t)
        simp [hxy, hyx, h0]
      have hdim : 2 + Module.finrank K (LinearMap.ker φ) = n := by
        have h := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_prod, Module.finrank_self,
          hn] at h
        exact h
      have hmem : ∀ v : V, v ∈ LinearMap.ker φ ↔ om x0 v = 0 ∧ om y0 v = 0 := by
        intro v
        rw [LinearMap.mem_ker]
        show (om x0 v, om y0 v) = ((0 : K), (0 : K)) ↔ _
        exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
      let π : V →ₗ[K] V :=
        LinearMap.id + (om y0).smulRight x0 - (om x0).smulRight y0
      have hπ : ∀ v, π v = v + om y0 v • x0 - om x0 v • y0 := fun v => rfl
      have hπm : ∀ v, π v ∈ LinearMap.ker φ := by
        intro v
        rw [hmem, hπ]
        constructor <;> simp [hxy, hyx, h0]
      let P : V →ₗ[K] LinearMap.ker φ := π.codRestrict _ hπm
      have hP : ∀ v, ((P v : LinearMap.ker φ) : V) = v + om y0 v • x0 - om x0 v • y0 := fun v => rfl
      have key : ∀ v v', om v v' = (- om y0 v) * om x0 v' - om x0 v * (- om y0 v')
          + om (π v) (π v') := by
        intro v v'
        rw [hπ, hπ]
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hxy, hyx, h0, hsk v x0, hsk v y0]
        ring
      obtain ⟨g, A, B, hg, hAB⟩ := ih (Module.finrank K (LinearMap.ker φ)) (by omega)
        (LinearMap.ker φ) (om.domRestrict₁₂ _ _) rfl (fun x => h0 x) (by
          intro w hw
          apply Subtype.ext
          apply hnd
          intro v
          have hw0 := (hmem w).1 w.2
          have h1 := key w v
          have h2 : π (w : V) = w := by rw [hπ, hw0.1, hw0.2]; simp
          have h3 : om (w : V) (π v) = 0 := hw (P v)
          rw [h2, h3, hw0.1, hw0.2] at h1
          simpa using h1)
      refine ⟨g + 1, Fin.cons (- om y0) (fun k => (A k).comp P),
        Fin.cons (om x0) (fun k => (B k).comp P), by omega, fun v v' => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply, LinearMap.neg_apply]
      rw [← hAB (P v) (P v')]
      exact key v v'

theorem a3_alt {K : Type} [Field K] (h : ℕ) (c : Fin h → Fin h → K) (h0 : ∀ i, c i i = 0)
    (h1 : ∀ i j, c i j = - c j i)
    (hnd : ∀ a : Fin h → K, (∀ j, ∑ i, a i * c i j = 0) → a = 0) :
    ∃ (g : ℕ) (A B : Fin g → Fin h → K), g + g = h ∧
      ∀ i j, c i j = ∑ k, (A k i * B k j - B k i * A k j) := by
  classical
  let om : (Fin h → K) →ₗ[K] (Fin h → K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y => ∑ i, ∑ j, x i * c i j * y j)
      (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun r x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hom : ∀ x y, om x y = ∑ i, ∑ j, x i * c i j * y j := fun x y => rfl
  have hs : ∀ x j, om x (Pi.single j 1) = ∑ i, x i * c i j := by
    intro x j
    rw [hom]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, mul_one]
  have hss : ∀ i j, om (Pi.single i 1) (Pi.single j 1) = c i j := by
    intro i j
    rw [hs, Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun hj => absurd (Finset.mem_univ i) hj), Pi.single_eq_same, one_mul]
  obtain ⟨g, A, B, hg, hAB⟩ := nondegenerate_alternating_eq_sum_hyperbolic h (Fin h → K) om (by simp)
    (fun x => by
      rw [hom]
      exact a3_alt_sum (fun i j => x i * c i j * x j) (fun i => by simp [h0])
        (fun i j => by rw [h1 i j]; ring) Finset.univ)
    (fun x hx => hnd x fun j => by rw [← hs]; exact hx _)
  exact ⟨g, fun k i => A k (Pi.single i 1), fun k i => B k (Pi.single i 1), hg,
    fun i j => by rw [← hss, hAB]⟩

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
