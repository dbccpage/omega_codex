import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section pure
variable {H : Type} [Group H]
def loc (N J : Subgroup H) (ψ χ : H → ℂ) (g : H) : ℂ :=
  if h : ∃ y j, y ∈ N ∧ j ∈ J ∧ g = y * j then ψ h.choose * χ h.choose_spec.choose else 0

structure CompatibleCharacterPair (N J : Subgroup H) (ψ χ : H → ℂ) : Prop where
  hψ : ∀ y ∈ N, ∀ y' ∈ N, ψ (y * y') = ψ y * ψ y'
  hχ : ∀ y ∈ J, ∀ y' ∈ J, χ (y * y') = χ y * χ y'
  ag : ∀ z ∈ N, z ∈ J → ψ z = χ z

variable {N J : Subgroup H} {ψ χ : H → ℂ}

theorem wd (c : CompatibleCharacterPair N J ψ χ) {y j y' j' : H} (hy : y ∈ N) (hj : j ∈ J) (hy' : y' ∈ N) (hj' : j' ∈ J)
    (e : y * j = y' * j') : ψ y' * χ j' = ψ y * χ j := by
  have hz : y'⁻¹ * y = j' * j⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
  have hzN : y'⁻¹ * y ∈ N := N.mul_mem (N.inv_mem hy') hy
  have hzJ : y'⁻¹ * y ∈ J := hz ▸ J.mul_mem hj' (J.inv_mem hj)
  have e1 : ψ y = ψ y' * ψ (y'⁻¹ * y) := by rw [← c.hψ _ hy' _ hzN, mul_inv_cancel_left]
  have e2 : χ j' = χ (y'⁻¹ * y) * χ j := by rw [← c.hχ _ hzJ _ hj, hz, inv_mul_cancel_right]
  rw [e1, e2, c.ag _ hzN hzJ]; ring

theorem loc_val (c : CompatibleCharacterPair N J ψ χ) {y j : H} (hy : y ∈ N) (hj : j ∈ J) : loc N J ψ χ (y * j) = ψ y * χ j := by
  have h : ∃ y' j', y' ∈ N ∧ j' ∈ J ∧ y * j = y' * j' := ⟨y, j, hy, hj, rfl⟩
  rw [loc, dif_pos h]
  obtain ⟨hy', hj', e⟩ := h.choose_spec.choose_spec
  exact wd c hy hj hy' hj' e

theorem loc_ne {g : H} (h : loc N J ψ χ g ≠ 0) : ∃ y j, y ∈ N ∧ j ∈ J ∧ g = y * j := by
  by_contra h'; exact h (dif_neg h')

theorem loc_left (c : CompatibleCharacterPair N J ψ χ) {y : H} (hy : y ∈ N) (g : H) : loc N J ψ χ (y * g) = ψ y * loc N J ψ χ g := by
  by_cases h : ∃ y' j, y' ∈ N ∧ j ∈ J ∧ g = y' * j
  · obtain ⟨y', j, hy', hj, rfl⟩ := h
    rw [← mul_assoc, loc_val c (N.mul_mem hy hy') hj, loc_val c hy' hj, c.hψ _ hy _ hy', mul_assoc]
  · have h2 : ¬ ∃ y' j, y' ∈ N ∧ j ∈ J ∧ y * g = y' * j := by
      rintro ⟨y', j, hy', hj, e⟩
      exact h ⟨y⁻¹ * y', j, N.mul_mem (N.inv_mem hy) hy', hj, by rw [mul_assoc, ← e, inv_mul_cancel_left]⟩
    rw [loc, loc, dif_neg h, dif_neg h2, mul_zero]

theorem loc_right (c : CompatibleCharacterPair N J ψ χ) {x : H} (hx : x ∈ J) (g : H) : loc N J ψ χ (g * x) = χ x * loc N J ψ χ g := by
  by_cases h : ∃ y' j, y' ∈ N ∧ j ∈ J ∧ g = y' * j
  · obtain ⟨y', j, hy', hj, rfl⟩ := h
    rw [mul_assoc, loc_val c hy' (J.mul_mem hj hx), loc_val c hy' hj, c.hχ _ hj _ hx]; ring
  · have h2 : ¬ ∃ y' j, y' ∈ N ∧ j ∈ J ∧ g * x = y' * j := by
      rintro ⟨y', j, hy', hj, e⟩
      exact h ⟨y', j * x⁻¹, hy', J.mul_mem hj (J.inv_mem hx), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
    rw [loc, loc, dif_neg h, dif_neg h2, mul_zero]

theorem one_of {c : ℂ} (h : c = c * c) (h1 : ‖c‖ = 1) : c = 1 := by
  have h0 : c ≠ 0 := by rintro rfl; simp at h1
  exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h)).symm
end pure

def UpperUnipotentSubgroup₂ {R : Type} [CommRing R] {n : ℕ} (h : MatApi R n) : Subgroup (GL (Fin n) R) where
  carrier := {y | Uni y}
  mul_mem' := fun {a b} ha hb => ((h.z0 _).2.1).2 ((h.zs 0).2.1 a b (((h.z0 _).2.1).1 ha) (((h.z0 _).2.1).1 hb))
  one_mem' := ((h.z0 _).2.1).2 (h.zs 0).1
  inv_mem' := fun {a} ha => ((h.z0 _).2.1).2 ((h.zs 0).2.2 a (((h.z0 _).2.1).1 ha))

theorem sup_one {R : Type} [CommRing R] {n : ℕ} (h : MatApi R n) : sup 0 (1 : GL (Fin n) R) = 0 := by
  have := h.sup 0 1 1 (UpperUnipotentSubgroup₂ h).one_mem (UpperUnipotentSubgroup₂ h).one_mem
  rw [mul_one] at this
  exact left_eq_add.mp this

theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (h : MatApi R n) (h' : MatApi R' n) (f : R →+* R') {y : GL (Fin n) R}
    (hy : Uni y) : Uni (GeneralLinearGroup.map f y) :=
  ((h'.z0 _).2.1).2 (((h.map R' f).2.2.2 y).2.2.2 0 (((h.z0 _).2.1).1 hy))

theorem sup_map {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (h : MatApi R n) (f : R →+* R') (y : GL (Fin n) R) :
    sup 0 (GeneralLinearGroup.map f y) = f (sup 0 y) := ((h.map R' f).2.2.2 y).2.1 0

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ev_add (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
theorem ev_zero (v : Pl k) : ev v (0 : v.adicCompletion k) = 0 := Prod.ext rfl (RestrictedProduct.single_zero ..)

theorem psi_zero (P : St_psi) : psi (0 : Ad k) = 1 :=
  one_of (by rw [← (P k).1, add_zero]) ((P k).2.1 0)

theorem psi_sum (P : St_psi) {ι : Type} (s : Finset ι) (f : ι → Ad k) : psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [psi_zero P]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, (P k).1, ih]

def localUnipotentCharacter₂ (v : Pl k) (y : GL (Fin m) (v.adicCompletion k)) : ℂ := psi (ev v (sup 0 y))

theorem cp (B : St_base) {v : Pl k} {δ ϖ : (v.adicCompletion k)ˣ} {J χ γ} (h : SimpleSupercuspidalTypeProps (m := m) v δ ϖ J χ γ) :
    CompatibleCharacterPair (UpperUnipotentSubgroup₂ (B.mat _ m)) J (localUnipotentCharacter₂ v) χ where
  hψ y hy y' hy' := by rw [localUnipotentCharacter₂, (B.mat _ m).sup 0 y y' hy hy', ev_add, (B.psi k).1]; rfl
  hχ y hy y' hy' := (h.mul y hy).2.2 y' hy'
  ag z hz hz' := (h.uni z hz' hz).symm

theorem chi_one {v : Pl k} {δ ϖ : (v.adicCompletion k)ˣ} {J χ γ} (h : SimpleSupercuspidalTypeProps (m := m) v δ ϖ J χ γ) : χ 1 = 1 :=
  one_of (by rw [← (h.mul 1 J.one_mem).2.2 1 J.one_mem, mul_one]) (h.mul 1 J.one_mem).1

end GeneralLinearForms.Proofs₂.LocalWhittakerTest
