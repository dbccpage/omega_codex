import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.SmallSubgroup.GroupLawFromReflections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
noncomputable section
variable {C : Type} [NontriviallyNormedField C] [IsAlgClosed C] [CharZero C]
  {X : Cv C} {u y : X.F} {pl : C → Place C X.F}

theorem co_tr (h : IsChartAtPlace u y pl) : ∀ᶠ a : C in 𝓝 0, ∀ (τ : C ≃+* C) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
    (∀ c : C, ‖τ c‖ = ‖c‖) → σ u = u → σ y = y → Tr σ (pl a) (pl (τ a)) := by
  obtain ⟨δ, hδ, hu⟩ := h.unq
  obtain ⟨k1, d, k2, -⟩ := h.reg y (mem_place_of_val₈ h.y0)
  have k3 : Tendsto (fun a : C => vl (pl a) y) (𝓝 0) (𝓝 0) := by
    have := k2.hasDerivAt.continuousAt.tendsto
    rwa [vl_eq_of_val h.y0] at this
  have k4 : ∀ᶠ a : C in 𝓝 0, ‖a‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : C) hδ] with a ha using mem_ball_zero_iff.1 ha
  filter_upwards [h.par, k1, k3.eventually k4, k4] with a e1 e2 e3 e4 τ σ hs hτ hu' hy'
  obtain ⟨W, hW⟩ := placeValue_tr hs (pl a)
  have e5 := placeValue_tr_val hs hW e1
  have e6 := placeValue_tr_val hs hW (val_vl_of_mem e2)
  rw [hu'] at e5
  rw [hy'] at e6
  rw [← hu W _ _ e5 e6 (by rwa [hτ]) (by rwa [hτ])]; exact hW

theorem exists_tendsto_chart_of_cvg (h : IsChartAtPlace u y pl) {𝓕 : Filter ℕ} {W : ℕ → Place C X.F} (hW : Cvg 𝓕 W (pl 0)) :
    ∃ a : ℕ → C, Tendsto a 𝓕 (𝓝 0) ∧ ∀ᶠ n : ℕ in 𝓕, W n = pl (a n) := by
  obtain ⟨δ, hδ, hu⟩ := h.unq
  have u0 : Val (pl 0) u 0 := h.par.self_of_nhds
  obtain ⟨k1, k2⟩ := hW u (mem_place_of_val₈ u0)
  obtain ⟨k3, k4⟩ := hW y (mem_place_of_val₈ h.y0)
  rw [vl_eq_of_val u0] at k2
  rw [vl_eq_of_val h.y0] at k4
  have k5 : ∀ᶠ a : C in 𝓝 0, ‖a‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : C) hδ] with a ha using mem_ball_zero_iff.1 ha
  refine ⟨_, k2, ?_⟩
  filter_upwards [k1, k3, k2.eventually k5, k4.eventually k5] with n e1 e2 e3 e4
  exact hu _ _ _ (val_vl_of_mem e1) (val_vl_of_mem e2) e3 e4

omit [IsAlgClosed C] [CharZero C] in
theorem co_cs_sum {I : Type} [Fintype I] (p q : I → C → Place C X.F) (z : I ⊕ I → C) :
    cs (Sum.elim p q) z = cs p (fun i => z (Sum.inl i)) + cs q (fun i => z (Sum.inr i)) := by
  unfold cs; rw [Fintype.sum_sum_type]; rfl

theorem co_cs_zero {I : Type} [Fintype I] (p : I → C → Place C X.F) : cs p 0 = 0 :=
  Finset.sum_eq_zero fun _ _ => cl_self₂ _

theorem co_cs_single {I : Type} [Fintype I] [DecidableEq I] (p : I → C → Place C X.F) (i : I) (a : C) :
    cs p (Pi.single i a) = cl (p i a) (p i 0) := by
  unfold cs
  rw [Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]; exact cl_self₂ _
  · intro h; exact absurd (Finset.mem_univ i) h

variable [IsUltrametricDist C] [CompleteSpace C]

theorem co_refl (hR : NonspecialDivisorReflection X) {g : ℕ} (hg : IsRiemannGenus C X.F g) {A : Type} [Fintype A] {u y : Place C X.F → X.F}
    {ZA : A → Place C X.F} {ZB : Fin g → Place C X.F} {p : Place C X.F → C → Place C X.F}
    (h0 : ∀ Z : Place C X.F, p Z 0 = Z) (hp : ∀ Z : Place C X.F, IsChartAtPlace (u Z) (y Z) (p Z)) (hA : Function.Injective ZA)
    (hB : Function.Injective ZB) (hAB : ∀ (i : A) (j : Fin g), ZA i ≠ ZB j)
    (hd : dm C (LL (∑ i : Fin g, Finsupp.single (ZB i) (1 : ℤ))) = 1) :
    ∃ β : (A → C) → (Fin g → C), isLocalUniqueSolution C (cs fun i => p (ZA i)) (cs fun j => p (ZB j)) β := by
  obtain ⟨β, L, k1, k2, k3⟩ := hR g A (Fin g) (fun i => u (ZA i)) (fun i => y (ZA i)) (fun i => u (ZB i))
    (fun i => y (ZB i)) (fun i => p (ZA i)) (fun i => p (ZB i)) hg (Fintype.card_fin g) (fun _ => hp _)
    (fun _ => hp _) (by simpa only [h0] using hA) (by simpa only [h0] using hB) (by simpa only [h0] using hAB)
    (by simpa only [h0] using hd)
  exact ⟨β, k1, ⟨L, k2⟩, k3⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
