import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierAdelicProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem ind {ι : Type} {A : ι → Type} (P : Finset ι) (Good : (∀ u, A u) → Prop) (T B : ∀ u, A u → Prop)
    (step : ∀ Ψ v, v ∈ P → T v (Ψ v) → (∀ f, B v f → Good (Function.update Ψ v f)) → Good Ψ)
    (base : ∀ Ψ, (∀ u ∈ P, B u (Ψ u)) → Good Ψ) : ∀ Ψ, (∀ u ∈ P, T u (Ψ u)) → Good Ψ := by
  have key : ∀ Q : Finset ι, Q ⊆ P → ∀ Ψ, (∀ u ∈ Q, T u (Ψ u)) → (∀ u ∈ P, u ∉ Q → B u (Ψ u)) → Good Ψ := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => exact fun _ Ψ _ h => base Ψ fun u hu => h u hu (by simp)
    | insert v Q hv ih =>
      intro hQ Ψ hT hB
      refine step Ψ v (hQ (Finset.mem_insert_self _ _)) (hT v (Finset.mem_insert_self _ _)) fun f hf => ?_
      refine ih (fun u hu => hQ (Finset.mem_insert_of_mem hu)) _ (fun u hu => ?_) (fun u hu hu' => ?_)
      · have : u ≠ v := fun h => hv (h ▸ hu)
        rw [Function.update_of_ne this]
        exact hT u (Finset.mem_insert_of_mem hu)
      · by_cases h : u = v
        · subst h
          rw [Function.update_self]
          exact hf
        · rw [Function.update_of_ne h]
          exact hB u hu (by simp [h, hu'])
  exact fun Ψ h => key P subset_rfl Ψ h fun u hu hu' => absurd hu hu'

theorem hasCompactSupport_sum_mul {α ι : Type} [TopologicalSpace α] (X : Finset ι) (a : ι → ℂ) (g : ι → α → ℂ) (h : ∀ i ∈ X, HasCompactSupport (g i)) :
    HasCompactSupport (fun x => ∑ i ∈ X, a i * g i x) := by
  induction X using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : α → ℂ))
  | insert v Q hv ih =>
    simp only [Finset.sum_insert hv]
    exact ((h v (Finset.mem_insert_self _ _)).mul_left (f := fun _ => a v)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem int_sum {α ι : Type} [MeasurableSpace α] (μ : Measure α) (X : Finset ι) (a : ι → ℂ) (g : ι → α → ℂ) (p : α → ℂ)
    (hi : ∀ i ∈ X, Integrable (fun x => g i x * p x) μ) : ∫ x, (∑ i ∈ X, a i * g i x) * p x ∂μ = ∑ i ∈ X, a i * ∫ x, g i x * p x ∂μ := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i h => (hi i h).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem SB_eq_sum_update {ι : Type} (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (v : Pl k) (hv : v ∈ P)
    (X : Finset ι) (a : ι → ℂ) (f : ι → Mx n (v.adicCompletion k) → ℂ) (h : ∀ x, Ψ v x = ∑ i ∈ X, a i * f i x) (x : Fin (n * n) → Ad k) :
    AdelicProductTestFunction P Ψ b x = ∑ i ∈ X, a i * AdelicProductTestFunction P (Function.update Ψ v (f i)) b x := by
  unfold AdelicProductTestFunction
  split_ifs
  · rw [← Finset.mul_prod_erase P _ hv, h, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase P _ hv, Function.update_self]
    have : ∏ u ∈ P.erase v, Function.update Ψ v (f i) u (mv u x) = ∏ u ∈ P.erase v, Ψ u (mv u x) :=
      Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [this]; ring
  · simp

theorem sc_v [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (v : Pl k) : SecondCountableTopology (v.adicCompletion k) := by
  have : Topology.IsEmbedding (ev v) := Function.LeftInverse.isEmbedding (f := pv v) (fun x => (hb.ev v x).2.1) (hb.cont.2.2 v).1 (hb.cont.2.2 v).2
  exact this.secondCountableTopology

theorem localFourier_sum [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hψ : Continuous (psi (k := k))) (hψ1 : ∀ x : Ad k, ‖psi x‖ = 1) {ι : Type} (v : Pl k) (μ : Measure (v.adicCompletion k))
    (X : Finset ι) (a : ι → ℂ) (f : ι → Mx n (v.adicCompletion k) → ℂ) (hf : ∀ i ∈ X, Integrable (f i) (muM μ n n)) (y : Mx n (v.adicCompletion k)) :
    LocalMatrixFourierTransform₂ v μ (fun x => ∑ i ∈ X, a i * f i x) y = ∑ i ∈ X, a i * LocalMatrixFourierTransform₂ v μ (f i) y := by
  have := sc_v hb v
  unfold LocalMatrixFourierTransform₂
  have hc : Continuous fun x : Mx n (v.adicCompletion k) => conj (psi (ev v (∑ a, ∑ b, x a b * y a b))) := by
    refine continuous_conj.comp (hψ.comp ((hb.cont.2.2 v).2.comp ?_))
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (show Continuous fun x : Fin n → Fin n → v.adicCompletion k => x a b from continuous_apply_apply a b).mul continuous_const
  have hi : ∀ i ∈ X, Integrable (fun x => f i x * conj (psi (ev v (∑ a, ∑ b, x a b * y a b)))) (muM μ n n) := fun i hi =>
    (hf i hi).mul_bdd (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun x => by simp [hψ1])
  exact int_sum _ X a _ _ hi

theorem adelicFourier_sum [AdeleTopologyProperties k] (hψ : Continuous (psi (k := k))) {ι m : Type} [Fintype m] (hh : (muP k m).IsAddHaarMeasure)
    (X : Finset ι) (a : ι → ℂ) (g : ι → (m → Ad k) → ℂ) (hc : ∀ i ∈ X, Continuous (g i)) (hs : ∀ i ∈ X, HasCompactSupport (g i)) (y : m → Ad k) :
    ft (fun x => ∑ i ∈ X, a i * g i x) y = ∑ i ∈ X, a i * ft (g i) y := by
  unfold ft
  have hp : Continuous fun x : m → Ad k => conj (psi (x ⬝ᵥ y)) := by
    refine continuous_conj.comp (hψ.comp ?_)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hi : ∀ i ∈ X, Integrable (fun x => g i x * conj (psi (x ⬝ᵥ y))) (muP k m) := fun i hi =>
    ((hc i hi).mul hp).integrable_of_hasCompactSupport ((hs i hi).mul_right)
  exact int_sum _ X a _ _ hi

end GeneralLinearForms.Proofs₂.FourierAdelicProduct
