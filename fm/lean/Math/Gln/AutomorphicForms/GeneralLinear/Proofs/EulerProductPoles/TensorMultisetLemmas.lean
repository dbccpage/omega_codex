import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerTermsOfProducts
open GeneralLinearForms.SatakeSystemBackground

theorem sum_single_apply_eq_count {α : Type} (m : Multiset α) (x : α) :
    ((m.map fun y => Finsupp.single y (1 : ℂ)).sum) x = (m.count x : ℂ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = x
    · subst h
      simp
      ring
    · simp [h, Ne.symm h]

theorem multiset_sum_map_apply {α ι : Type} (m : Multiset α) (f : α → ι → ℂ) (p : ι) :
    (m.map f).sum p = (m.map fun x => f x p).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem uniq_lin {α V : Type} [AddCommGroup V] [Module ℂ V] (f : α → V) (hf : LinearIndependent ℂ f)
    (m m' : Multiset α) (h : (m.map f).sum = (m'.map f).sum) : m = m' := by
  have e : ∀ n : Multiset α, Finsupp.linearCombination ℂ f ((n.map fun y => Finsupp.single y (1 : ℂ)).sum) = (n.map f).sum := by
    intro n
    rw [map_multiset_sum, Multiset.map_map]
    apply congrArg
    apply Multiset.map_congr rfl
    intro y _
    simp [Finsupp.linearCombination_single]
  have h2 : (m.map fun y => Finsupp.single y (1 : ℂ)).sum = (m'.map fun y => Finsupp.single y (1 : ℂ)).sum := by
    apply hf.finsuppLinearCombination_injective
    rw [e, e, h]
  apply Multiset.ext.2
  intro x
  have := congrArg (fun g : α →₀ ℂ => g x) h2
  simp only [sum_single_apply_eq_count] at this
  exact_mod_cast this

def sg (z : ℂ) : ℂ := (conj z)⁻¹

theorem complexInvolution_mul (z w : ℂ) : sg (z * w) = sg z * sg w := by
  unfold sg
  rw [map_mul, mul_inv]

theorem sg_mul_ofReal (z : ℂ) (r : ℝ) : sg (z * (r : ℂ)) = sg z * ((r⁻¹ : ℝ) : ℂ) := by
  rw [complexInvolution_mul]
  simp [sg, Complex.conj_ofReal]

theorem map_complexInvolution_eq_self_of_inv_eq_conj (s : Multiset ℂ) (h : s.map (·⁻¹) = s.map conj) : s.map sg = s := by
  have e : s.map sg = (s.map conj).map (·⁻¹) := by
    rw [Multiset.map_map]
    rfl
  rw [e, ← h, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro z _
  simp

theorem map_sg_tensor (a b : Multiset ℂ) : (ten a b).map sg = ten (a.map sg) (b.map sg) := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  apply Multiset.bind_congr
  intro z _
  rw [Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro w _
  simp [complexInvolution_mul]

theorem tensor_comm_terms (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  apply Multiset.bind_congr
  intro w _
  apply Multiset.map_congr rfl
  intro z _
  ring

end GeneralLinearForms.Proofs₂.EulerTermsOfProducts
