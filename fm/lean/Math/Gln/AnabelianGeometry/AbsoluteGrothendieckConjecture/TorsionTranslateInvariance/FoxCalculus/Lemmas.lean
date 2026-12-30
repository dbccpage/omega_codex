import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {h h' : ℕ}

theorem holR_mono {β : (Fin h → ℤ_[p]) → CC} {β' : (Fin h' → ℤ_[p]) → CC}
    (hs : ∀ a, ∃ a', β' a' = β a) {r : ℝ} (hr : 0 ≤ r) {f : PowerSeries CC} (hf : IsHolomorphicOverRadius β r f) :
    IsHolomorphicOverRadius β' r f := by
  classical
  obtain ⟨T, g, hfe, hg⟩ := hf
  choose φ hφ using hs
  refine ⟨T.image φ, fun a' => ∑ a ∈ T.filter (fun a => φ a = a'), g a, ?_, ?_⟩
  · rw [hfe, ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := T.image φ)
      (fun a ha => Finset.mem_image_of_mem φ ha)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2.symm, hφ]
  · intro a' _
    exact conv_sum hr _ _ fun a ha => hg a (Finset.mem_filter.mp ha).1

theorem hol_mono_of_range_subset {β : (Fin h → ℤ_[p]) → CC} {β' : (Fin h' → ℤ_[p]) → CC}
    (hs : ∀ a, ∃ a', β' a' = β a) {f : PowerSeries CC} (hf : Hol β f) : Hol β' f :=
  fun r hr => holR_mono hs hr.le (hf r hr)

theorem hol_iff_of_range_eq {β : (Fin h → ℤ_[p]) → CC} {β' : (Fin h' → ℤ_[p]) → CC}
    (hs : ∀ a, ∃ a', β' a' = β a) (hs' : ∀ a', ∃ a, β a = β' a') (f : PowerSeries CC) :
    Hol β f ↔ Hol β' f := ⟨hol_mono_of_range_subset hs, hol_mono_of_range_subset hs'⟩
end

section
variable {CC : Type} [CommRing CC] {h h' : ℕ}

theorem lin_comp_linearMap_eq_sum (io : ℂ_[p] →+* CC) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (a : Fin h' → ℤ_[p]) :
    β (π a) = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (π (Pi.single i 1)) := by
  have hadd : ∀ x y, β (x + y) = β x + β y := fun x y => by
    rw [hβ (x + y), hβ x, hβ y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, map_add, add_mul]
  have hsm : ∀ (t : ℤ_[p]) x, β (t • x) = io (GaussFieldAbelConverse.zc p t) * β x := fun t x => by
    rw [hβ (t • x), hβ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  have h0 : β 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (add_eq_left.mp this.symm)
  let L : (Fin h' → ℤ_[p]) →+ CC := ⟨⟨fun x => β (π x), by
    show β (π 0) = 0
    rw [map_zero, h0]⟩, fun x y => by
    show β (π (x + y)) = β (π x) + β (π y)
    rw [map_add, hadd]⟩
  have e : β (π a) = L (∑ i, Pi.single i (a i)) := by rw [Finset.univ_sum_single]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show β (π (Pi.single i (a i))) = _
  rw [show (Pi.single i (a i) : Fin h' → ℤ_[p]) = a i • Pi.single i 1 by
    funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj], map_smul, hsm]
end

end
end AbsoluteGrothendieck.W72.Fox
