import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.ColumnConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces

variable {k : Type} [Field k] [NumberField k] {n l : ℕ}

theorem exists_lattice_finite_quotient (A : AdeleComponentProperties k) (hx : St_box) (S : Finset (Pl k)) (l : ℕ) (d d' : Ad k) : ∃ (Λ : AddSubgroup (Fin l → Ad k)) (Λ' : AddSubgroup Λ),
    (∀ o, o ∈ Λ ↔ ∀ i, o i ∈ box 0 ∧ ∀ v ∉ S, pv v (o i) = 0) ∧ (∀ o, o ∈ Λ' ↔ ∀ i, IsIntegralAdele₂ (d * o.1 i) ∧ IsIntegralAdele₂ (d' * o.1 i)) ∧ Finite (Λ ⧸ Λ') := by
  have ia : ∀ {x y : Ad k}, IsIntegralAdele₂ x → IsIntegralAdele₂ y → IsIntegralAdele₂ (x + y) := fun a b v => by
    rw [map_add]; exact ((A.nrm v _).2.2 _).2.trans (max_le (a v) (b v))
  let Λ : AddSubgroup (Fin l → Ad k) :=
    { carrier := Set.univ.pi fun _ => box 0 ∩ {o | ∀ v ∉ S, pv v o = 0}
      add_mem' := fun a b i t => ⟨⟨by simp [norm_le_zero_iff.1 (a i t).1.1, norm_le_zero_iff.1 (b i t).1.1],
        ia (a i t).1.2 (b i t).1.2⟩, fun v c => by simp [(a i t).2 v c, (b i t).2 v c]⟩
      zero_mem' := by simp [box, IsIntegralAdele₂]
      neg_mem' := fun a => by simpa [box, IsIntegralAdele₂] using a }
  let Λ' : AddSubgroup Λ :=
    { carrier := {o | ∀ i, IsIntegralAdele₂ (d * o.1 i) ∧ IsIntegralAdele₂ (d' * o.1 i)}
      add_mem' := fun a b i => by
        simpa only [AddSubgroup.coe_add, Pi.add_apply, mul_add] using ⟨ia (a i).1 (b i).1, ia (a i).2 (b i).2⟩
      zero_mem' := by simp [IsIntegralAdele₂]
      neg_mem' := fun a => by simpa [IsIntegralAdele₂] using a }
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => (hx k 0).inter_right (by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (A.cont.2.2 v).1 continuous_const))
  refine ⟨Λ, Λ', fun _ => Set.mem_univ_pi, fun _ => .rfl, Λ'.quotient_finite_of_isOpen ?_⟩
  show IsOpen {o : Λ | ∀ i, _}
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => (A.opn.2.preimage (f := fun o : Λ => d * o.1 i)
    (continuous_const.fun_mul ((continuous_apply i).comp' continuous_subtype_val))).inter (A.opn.2.preimage (f := fun o : Λ => d' * o.1 i)
    (continuous_const.fun_mul ((continuous_apply i).comp' continuous_subtype_val)))

theorem additiveChar_zero (hp : St_psi) : psi (0 : Ad k) = 1 := by simp [(hp k).2.2.2.2 0 (by simp [IsIntegralAdele₂]), ee]
theorem psi_fs (hp : St_psi) {ι : Type} (s : Finset ι) (f : ι → Ad k) : psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using additiveChar_zero hp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, (hp k).1, ih]
theorem additiveChar_different_mul_eq_one (A : AdeleComponentProperties k) (hp : St_psi) {D : (Ad k)ˣ} (hD : IsDif D) (S : Finset (Pl k)) {y : Ad k} (h0 : pinf y = 0) (h1 : IsIntegralAdele₂ y)
    (h2 : ∀ v ∉ S, pv v y = 0) : psi (D.val * y) = 1 := by
  have : y = ∑ v ∈ S, ev v (pv v y) := A.ext _ _ (by simp [map_sum, (A.ev _ _).1, h0]) fun w => by
    rw [map_sum]
    by_cases e : w ∈ S
    · rw [Finset.sum_eq_single_of_mem w e (fun v _ ne => (A.ev v _).2.2 w ne.symm), (A.ev w _).2.1]
    · rw [h2 w e, Finset.sum_eq_zero fun v hv => (A.ev v _).2.2 w (fun x => e (x ▸ hv))]
  rw [this, Finset.mul_sum, psi_fs hp, Finset.prod_eq_one fun v _ => by simpa using (hD.2.2 v 1).2 (by simp) (pv v y) (h1 v)]
theorem triv (A : AdeleComponentProperties k) (hp : St_psi) {D N : (Ad k)ˣ} (hD : IsDif D) {S : Finset (Pl k)} {d o : Fin l → Ad k}
    (h : ∀ v ∈ S, ∀ j, ‖pv v (d j)‖ ≤ ‖pv v N.val‖) (ho : ∀ i, o i ∈ box 0 ∧ ∀ v ∉ S, pv v (o i) = 0) :
    psi (d ⬝ᵥ (D * N⁻¹).val • o) = 1 := by
  rw [dotProduct, psi_fs hp]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [show d j * ((D * N⁻¹).val • o) j = D.val * (N⁻¹.val * d j * o j) by simp only [Pi.smul_apply, smul_eq_mul, Units.val_mul]; ring]
  refine additiveChar_different_mul_eq_one A hp hD S (by simp [norm_le_zero_iff.1 (ho j).1.1]) (fun v => ?_) fun v e => by simp [(ho j).2 v e]
  by_cases e : v ∈ S
  · rw [map_mul, map_mul, map_units_inv, norm_mul, norm_mul, norm_inv]
    exact mul_le_one₀ ((inv_mul_le_one₀ (norm_pos_iff.2 (N.isUnit.map _).ne_zero)).2 (h v e j)) (norm_nonneg _) ((ho j).1.2 v)
  · simp [(ho j).2 v e]
theorem exe {ι : Type} (S : Finset ι) (a r : ι → ℝ) (r0 : ∀ v, 0 ≤ r v) (r1 : ∀ v ∈ S, r v < 1) (a0 : ∀ v, 0 ≤ a v) :
    ∃ e : ℕ, ∀ v ∈ S, a v * r v ^ e ≤ 1 := by
  have : ∀ v, ∃ e : ℕ, v ∈ S → a v * r v ^ e ≤ 1 := fun v => by
    by_cases c : v ∈ S
    · obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (x := (a v + 1)⁻¹) (by have := a0 v; positivity) (r1 v c)
      refine ⟨e, fun _ => (mul_le_mul_of_nonneg_left he.le (a0 v)).trans ?_⟩
      rw [← div_eq_mul_inv, div_le_one (by have := a0 v; positivity)]; linarith
    · exact ⟨0, fun x => (c x).elim⟩
  choose f hf using this
  exact ⟨S.sup f, fun v hv => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (r0 v) (r1 v hv).le (Finset.le_sup hv)) (a0 v)).trans (hf v hv)⟩

end GeneralLinearForms.Proofs₂.CutoffBaseCase
