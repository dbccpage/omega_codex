import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Eigenfunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ClassStabiliser

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Fn AbsoluteGrothendieck.W71.Ch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

theorem holomorphic_disc_zero (r : ℝ) : IsHolomorphicOverRadius β r 0 :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

theorem holomorphic_disc_sum (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {r : ℝ} (hr : 0 < r)
    {ι : Type} (s : Finset ι) (F : ι → PowerSeries CC) (hF : ∀ i ∈ s, IsHolomorphicOverRadius β r (F i)) :
    IsHolomorphicOverRadius β r (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphic_disc_zero (β := β) r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (holR_add_mul_derivative (pointMap_padicInt_linear hβ).2.1 r hr _ _ (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).1

theorem holomorphic_disc_shift (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {r : ℝ} (hr : 0 < r)
    (b : Fin h → ℤ_[p]) (f : PowerSeries CC) (hf : IsHolomorphicOverRadius β r f) : IsHolomorphicOverRadius β r (es (-β b) * f) := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  have := holR_idx (β := β) hr.le T (fun a => a + -b) g hg
  convert this using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(pointMap_padicInt_linear hβ).2.1, (pointMap_padicInt_linear hβ).2.2.1, expSeries_add₅]
  ring

theorem del_eqv_refl (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (u : CC) : Eqv β u u :=
  ⟨0, by rw [(pointMap_padicInt_linear hβ).1, add_zero]⟩

theorem del_eqv_symm (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {u v : CC}
    (h1 : Eqv β u v) : Eqv β v u := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨-a, by rw [(pointMap_padicInt_linear hβ).2.2.1, ha]; ring⟩

theorem del_eqv_trans (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {u v w : CC}
    (h1 : Eqv β u v) (h2 : Eqv β v w) : Eqv β u w := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [(pointMap_padicInt_linear hβ).2.1, hb, ha]; ring⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
