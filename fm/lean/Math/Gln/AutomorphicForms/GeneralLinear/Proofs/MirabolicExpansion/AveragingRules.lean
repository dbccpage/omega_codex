import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.L_c69
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem avg_const (ha : St_avg) (ι : Type) [Fintype ι] (c : ℂ) : avg (fun _ : ι → Ad k => c) = c := by
  have := (ha k ι).prob
  simp [avg]

theorem avg_mul_const {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) (c : ℂ) : avg (fun x => F x * c) = avg F * c := by
  simp only [avg]; exact integral_mul_const _ _

theorem avg_zero (ι : Type) [Fintype ι] : avg (fun _ : ι → Ad k => (0 : ℂ)) = 0 := by simp [avg]

theorem marg (ha : St_avg) {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ → ι) (hf : Function.Injective f) (H : (κ → Ad k) → ℂ)
    (hH : Continuous H) : avg (fun x : ι → Ad k => H (x ∘ f)) = avg H := by
  let _ : Fintype ↥(Set.range f)ᶜ := Fintype.ofFinite _
  let e : ι ≃ κ ⊕ ↥(Set.range f)ᶜ :=
    ((Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))).symm
  have he : ∀ a, e (f a) = Sum.inl a := by
    intro a
    rw [Equiv.symm_apply_eq]
    simp
  rw [(ha k ι).sum κ _ e (fun x : ι → Ad k => H (x ∘ f)) (hH.comp (continuous_pi fun a => continuous_apply _))]
  congr 1; funext x
  have : ∀ y : ↥(Set.range f)ᶜ → Ad k, H ((Sum.elim x y ∘ e) ∘ f) = H x := by
    intro y; congr 1; funext a; simp [he]
  simp only [this]
  exact avg_const ha _ _

def J {ι : Type} (κ : ι → Prop) (y : {i // ¬ κ i} → Ad k) (z : {i // κ i} → Ad k) : ι → Ad k :=
  fun q => if h : κ q then z ⟨q, h⟩ else y ⟨q, h⟩

theorem split (ha : St_avg) {ι : Type} [Fintype ι] (κ : ι → Prop) (F : (ι → Ad k) → ℂ) (hF : Continuous F) :
    avg F = avg fun y => avg fun z => F (J κ y z) := by
  rw [(ha k ι).sum _ _ ((Equiv.sumCompl κ).symm.trans (Equiv.sumComm _ _)) F hF]
  congr 1; funext y; congr 1; funext z; congr 1; funext q
  by_cases h : κ q
  · simp [J, h, Equiv.sumCompl_symm_apply_of_pos]
  · simp [J, h, Equiv.sumCompl_symm_apply_of_neg]

theorem shear (ha : St_avg) {ι : Type} [Fintype ι] (κ : ι → Prop) (s : (ι → Ad k) → ι → Ad k) (hs : Continuous s)
    (h1 : ∀ x q, ¬ κ q → s x q = 0) (h2 : ∀ x x', (∀ q, ¬ κ q → x q = x' q) → s x = s x')
    (F : (ι → Ad k) → ℂ) (hF : Continuous F) (hP : Per F) : avg (fun x => F (x + s x)) = avg F := by
  rw [split ha κ (fun x => F (x + s x)) (hF.comp (continuous_id.add hs)), split ha κ F hF]
  congr 1; funext y
  have hJ : Continuous fun z => J κ y z := by
    refine continuous_pi fun q => ?_
    by_cases h : κ q
    · simp only [J, dif_pos h]; exact continuous_apply _
    · simp only [J, dif_neg h]; exact continuous_const
  have e1 : ∀ z, J κ y z + s (J κ y z) = J κ y (z + fun q => s (J κ y 0) q.1) := by
    intro z
    have : s (J κ y z) = s (J κ y 0) := h2 _ _ fun q h => by simp [J, h]
    rw [this]
    funext q
    by_cases h : κ q
    · simp [J, h]
    · simp [J, h, h1 _ q h]
  simp only [e1]
  refine (ha k _).shift (fun z => F (J κ y z)) _ (hF.comp hJ) fun ξ z => ?_
  have : J κ y (ra ξ + z) = ra (fun q => if h : κ q then ξ ⟨q, h⟩ else 0) + J κ y z := by
    funext q
    by_cases h : κ q
    · simp [J, h, ra]
    · simp [J, h, ra]
  show F (J κ y (ra ξ + z)) = F (J κ y z)
  rw [this, hP]

end GeneralLinearForms.Proofs₂.L_c69
