import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.QuadraticDensity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

omit [AdeleTopologyProperties k] in
theorem bdd (hBox : St_box) (hS : St_sa) (F : (ι → Ad k) → ℂ) (hF : Continuous F) (hP : Per F) : ∃ C, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨R, hR⟩ := (hS k).2.2.1
  have hK : IsCompact (Set.univ.pi fun _ : ι => box (k := k) R) := isCompact_univ_pi fun _ => hBox k R
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun x => ?_⟩
  choose ξ hξ _ using fun i => (hS k).1 (x i)
  rw [← hP ξ x]
  exact hC _ fun i _ => hR (hξ i)

theorem avg_const (hA : AdelicAverageProperties k ι) (c : ℂ) : avg (fun _ : ι → Ad k => c) = c := by
  have := hA.prob
  unfold avg
  simp

theorem average_swap_of_bounded_continuous {k' : Type} [Field k'] [NumberField k'] [AdeleTopologyProperties k'] {κ : Type} [Fintype κ] (hA : AdelicAverageProperties k ι) (hA' : AdelicAverageProperties k' κ)
    (G : (κ → Ad k') → (ι → Ad k) → ℂ) (hc : Continuous G.uncurry) (C : ℝ) (hC : ∀ z x, ‖G z x‖ ≤ C) :
    avg (fun z => avg (G z)) = avg fun x => avg fun z => G z x := by
  have := hA.prob
  have := hA'.prob
  unfold avg
  exact integral_integral_swap (Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun p => hC p.1 p.2))
end

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k']

def RelativeBasisCombination {ι : Type} (X : Ext k k') (θ : k') (x y : ι → Ad k) : ι → Ad k' :=
  fun i => X.ι (x i) + algebraMap k' _ θ * X.ι (y i)

theorem basisCombination_add₂ {ι : Type} (X : Ext k k') (θ : k') (x y x' y' : ι → Ad k) :
    RelativeBasisCombination X θ (x + x') (y + y') = RelativeBasisCombination X θ x y + RelativeBasisCombination X θ x' y' := by
  funext i
  simp only [RelativeBasisCombination, Pi.add_apply, map_add]
  ring

theorem Ph_ra_ra_eq_ra_add_mul {ι : Type} (X : Ext k k') (θ : k') (η ζ : ι → k) :
    RelativeBasisCombination X θ (ra η) (ra ζ) = ra fun i => algebraMap k k' (η i) + θ * algebraMap k k' (ζ i) := by
  funext i
  simp only [RelativeBasisCombination, ra, X.alg, map_add, map_mul]

theorem continuous_basisCombination {ι : Type} (X : Ext k k') (θ : k') :
    Continuous fun p : (ι → Ad k) × (ι → Ad k) => RelativeBasisCombination X θ p.1 p.2 := by
  refine continuous_pi fun i => ?_
  exact (X.cont.comp ((continuous_apply i).comp continuous_fst)).add
    (continuous_const.mul (X.cont.comp ((continuous_apply i).comp continuous_snd)))

theorem avg_rel (hB : St_bas) (hBox : St_box) (hS : St_sa) (hAv : St_avg) (X : Ext k k') (θ : k')
    (hθ : ∀ z : k', ∃ a b : k, z = algebraMap k k' a + θ * algebraMap k k' b)
    (ι : Type) [Fintype ι] (F : (ι → Ad k') → ℂ) (hF : Continuous F) (hP : Per F) :
    avg F = avg fun y : ι → Ad k => avg fun x : ι → Ad k => F (RelativeBasisCombination X θ x y) := by
  obtain ⟨C, hC⟩ := bdd hBox hS F hF hP
  have hP' : ∀ (ξ : ι → k') x, F (ra ξ + x) = F x := hP
  have hA := hAv k ι
  have hA' := hAv k' ι
  have g3 : Continuous fun p : ((ι → Ad k') × (ι → Ad k)) × (ι → Ad k) => F (p.1.1 + RelativeBasisCombination X θ p.2 p.1.2) :=
    hF.comp ((continuous_fst.comp continuous_fst).add
      ((continuous_basisCombination X θ).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have g2 : Continuous fun p : (ι → Ad k') × (ι → Ad k) => avg fun x => F (p.1 + RelativeBasisCombination X θ x p.2) :=
    hA.cont _ (fun (p : (ι → Ad k') × (ι → Ad k)) x => F (p.1 + RelativeBasisCombination X θ x p.2)) g3
  have g1 : Continuous fun z : ι → Ad k' => avg fun y => avg fun x => F (z + RelativeBasisCombination X θ x y) :=
    hA.cont _ (fun z y => avg fun x => F (z + RelativeBasisCombination X θ x y)) g2
  have p2 : Continuous fun p : (ι → Ad k) × (ι → Ad k) => F (RelativeBasisCombination X θ p.2 p.1) :=
    hF.comp ((continuous_basisCombination X θ).comp (continuous_snd.prodMk continuous_fst))
  have q1 : Continuous fun y : ι → Ad k => avg fun x => F (RelativeBasisCombination X θ x y) :=
    hA.cont _ (fun y x => F (RelativeBasisCombination X θ x y)) p2
  have st1 : (fun z : ι → Ad k' => avg fun y => avg fun x => F (z + RelativeBasisCombination X θ x y)) =
      fun _ => avg fun y => avg fun x => F (RelativeBasisCombination X θ x y) := by
    refine Continuous.ext_on (dense_pi Set.univ fun (_ : ι) _ => dense1 hB hS X θ hθ) g1 continuous_const fun z hz => ?_
    choose ξ x0 y0 h using fun i => hz i (Set.mem_univ i)
    have hz' : z = ra ξ + RelativeBasisCombination X θ x0 y0 := funext h
    have e1 : ∀ x y, F (z + RelativeBasisCombination X θ x y) = F (RelativeBasisCombination X θ (x + x0) (y + y0)) := fun x y => by
      rw [hz', add_assoc, hP, basisCombination_add₂, add_comm]
    simp only [e1]
    have s1 : ∀ y, avg (fun x => F (RelativeBasisCombination X θ (x + x0) y)) = avg fun x => F (RelativeBasisCombination X θ x y) := fun y =>
      hA.shift (fun x => F (RelativeBasisCombination X θ x y)) x0 (p2.comp (continuous_const.prodMk continuous_id)) fun η x => by
        have : RelativeBasisCombination X θ (ra η + x) y = RelativeBasisCombination X θ (ra η) (ra 0) + RelativeBasisCombination X θ x y := by
          rw [← basisCombination_add₂]; congr 1; funext i; simp [ra]
        simp only [this, Ph_ra_ra_eq_ra_add_mul, hP']
    simp only [s1]
    refine hA.shift (fun y => avg fun x => F (RelativeBasisCombination X θ x y)) y0 q1 fun η y => ?_
    have : ∀ x, RelativeBasisCombination X θ x (ra η + y) = RelativeBasisCombination X θ (ra 0) (ra η) + RelativeBasisCombination X θ x y := fun x => by
      rw [← basisCombination_add₂]; congr 1; funext i; simp [ra]
    simp only [this, Ph_ra_ra_eq_ra_add_mul, hP']
  have st2 : avg (fun z : ι → Ad k' => avg fun y => avg fun x => F (z + RelativeBasisCombination X θ x y)) = avg F := by
    rw [average_swap_of_bounded_continuous hA hA' (fun z y => avg fun x => F (z + RelativeBasisCombination X θ x y)) g2 C fun z y => hA.le _ C fun x => hC _]
    have : ∀ y : ι → Ad k, avg (fun z : ι → Ad k' => avg fun x => F (z + RelativeBasisCombination X θ x y)) = avg F := fun y => by
      rw [average_swap_of_bounded_continuous hA hA' (fun z x => F (z + RelativeBasisCombination X θ x y))
        (g3.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)) C fun z x => hC _]
      simp only [hA'.shift F _ hF hP]
      exact avg_const hA _
    simp only [this]
    exact avg_const hA _
  rw [← st2, st1]
  exact avg_const hA' _

end GeneralLinearForms.Proofs₂.QuadraticExtensionData
