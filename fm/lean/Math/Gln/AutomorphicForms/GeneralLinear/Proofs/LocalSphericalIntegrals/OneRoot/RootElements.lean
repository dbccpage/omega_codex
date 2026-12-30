import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

section alg
variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem sh_single (α : RadicalRoot d n) : ∃ e : Fin n → R, ∀ (y : R) l, sh (Pi.single α y : RadicalRoot d n → R) l = y * e l := by
  refine ⟨fun l => sh (Pi.single α (1 : R) : RadicalRoot d n → R) l, fun y l => ?_⟩
  unfold sh
  split_ifs with h
  · by_cases e : (⟨(l, l), .inr ⟨rfl, h⟩⟩ : RadicalRoot d n) = α
    · subst e; simp
    · simp [Pi.single_eq_of_ne e]
  · simp

theorem bracket_single_single (α : RadicalRoot d n) (x y : R) : br (Pi.single α x : RadicalRoot d n → R) (Pi.single α y) = 0 := by
  obtain ⟨e, he⟩ := sh_single (R := R) α
  funext β
  simp only [br, he, Pi.zero_apply]
  ring

theorem nn_add (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (x y : R) :
    nn (Pi.single α x : RadicalRoot d n → R) * nn (Pi.single α y) = nn (Pi.single α (x + y)) := by
  rw [hN.mul.2, bracket_single_single, add_zero, ← Pi.single_add]

theorem oppositeUnipotent_single_mul_single (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (x y : R) :
    nb (Pi.single α x : RadicalRoot d n → R) * nb (Pi.single α y) = nb (Pi.single α (x + y)) := by
  simp only [nb, mul_assoc, inv_mul_cancel_left]
  rw [← nn_add hN, mul_assoc]

theorem nn_inv (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (x : R) : (nn (Pi.single α x : RadicalRoot d n → R))⁻¹ = nn (Pi.single α (-x)) := by
  rw [(hN.val _).2, ← Pi.single_neg]

theorem oppositeUnipotent_single_eq_bruhat (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : Rˣ) : nb (Pi.single α y.val : RadicalRoot d n → R) =
    nn (Pi.single α (-sg α (y⁻¹).val)) * mm α y * nn (Pi.single α (-sg α (y⁻¹).val)) := by
  rw [← nn_inv hN]
  simp only [mm, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]

theorem rootWeylElement_mem (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : Rˣ) : mm α y ∈ SpinorNormaliser R n d :=
  mul_mem (mul_mem (hN.mem _).1 (hN.mem _).2) (hN.mem _).1

theorem rootSign_rootSign (α : RadicalRoot d n) (y : R) : sg α (sg α y) = y := by
  unfold sg; split_ifs <;> simp

theorem prod_one (χ : Fin n → ℂ) (i : Fin n) (f : Fin n → ℤ) (e : ℤ) (hf : ∀ l, f l = if l = i then e else 0) :
    ∏ l, χ l ^ f l = χ i ^ e := by
  rw [Finset.prod_eq_single i]
  · rw [hf, if_pos rfl]
  · intro l _ hl; rw [hf, if_neg hl, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end alg

section od
variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem order_mul_of_haar (hmu : LocalHaarMeasureProperties) (c c' : (kv v)ˣ) : od (c * c').val = od c.val + od c'.val := ((hmu k v).2.2.2.1 c).2.2.2.2 c'
theorem order_units_one_of_haar (hmu : LocalHaarMeasureProperties) : od ((1 : (kv v)ˣ)).val = 0 := by
  have := order_mul_of_haar hmu (1 : (kv v)ˣ) 1
  rw [mul_one] at this; linarith
theorem order_inv_of_haar (hmu : LocalHaarMeasureProperties) (c : (kv v)ˣ) : od (c⁻¹).val = -od c.val := by
  have := order_mul_of_haar hmu c c⁻¹
  rw [mul_inv_cancel, order_units_one_of_haar hmu] at this; linarith
theorem norm_eq_zpow_neg_order_of_haar (hmu : LocalHaarMeasureProperties) (c : (kv v)ˣ) : ‖c.val‖ = q v ^ (-od c.val) := ((hmu k v).2.2.2.1 c).2.1
theorem od_ite_one_eq_ite (hmu : LocalHaarMeasureProperties) (p : Prop) [Decidable p] (c : (kv v)ˣ) : od ((if p then c else 1 : (kv v)ˣ)).val = if p then od c.val else 0 := by
  split_ifs
  · rfl
  · exact order_units_one_of_haar hmu
theorem exists_order_eq₂ (hmu : LocalHaarMeasureProperties) (hpl : TwistsAndConjugates.UniformiserAndDetCompatibility) (e : ℤ) : ∃ t : (kv v)ˣ, od t.val = e := by
  obtain ⟨ϖ, hϖ⟩ := (hpl k 1 v).1
  have h1 : od ϖ.val = 1 := ((hmu k v).2.2.2.1 ϖ).2.2.2.1 hϖ
  have hn : ∀ j : ℕ, od (ϖ ^ j).val = j := by
    intro j
    induction j with
    | zero => simpa using order_units_one_of_haar hmu
    | succ j ih => rw [pow_succ, order_mul_of_haar hmu, ih, h1]; push_cast; ring
  obtain ⟨j, rfl | rfl⟩ := e.eq_nat_or_neg
  · exact ⟨ϖ ^ j, hn j⟩
  · exact ⟨(ϖ ^ j)⁻¹, by rw [order_inv_of_haar hmu, hn j]⟩
end od

end GeneralLinearForms.Proofs₂.OneRootIntegration
