import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.ConstantOnCosets

noncomputable section

namespace PadicSections
namespace G
namespace HE

theorem rootsField_le_of_level_le (F : Type) [Field F] (l : ℕ) {b b' : ℕ} (hbb : b ≤ b') :
    rootsField F l b ≤ rootsField F l b' := by
  apply Subfield.closure_mono
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbb
  rw [pow_add, pow_mul, hx, one_pow]

theorem card_rootsField_sub_one_dvd {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    [CharP F p] {b b' : ℕ} (hbb : b ≤ b') :
    (Nat.card (rootsField F l b) - 1) ∣ (Nat.card (rootsField F l b') - 1) := by
  classical
  have : Finite (rootsField F l b) := (rootsField_finite p l hp hl hpl b (F := F)).to_subtype
  have : Finite (rootsField F l b') := (rootsField_finite p l hp hl hpl b' (F := F)).to_subtype
  let _ : Fintype (rootsField F l b') := Fintype.ofFinite _
  have hq : 1 ≤ Nat.card (rootsField F l b') := Nat.card_pos
  rw [← Nat.card_units (rootsField F l b), ← IsCyclic.exponent_eq_card]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro x
  have hx0 : ((x : rootsField F l b) : F) ≠ 0 := by simp
  let y : rootsField F l b' := ⟨(x : rootsField F l b), rootsField_le_of_level_le F l hbb (x : rootsField F l b).2⟩
  have hy : y ^ Nat.card (rootsField F l b') = y := by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card y
  have hy' : ((x : rootsField F l b) : F) ^ Nat.card (rootsField F l b') = (x : rootsField F l b) := by
    have := congrArg (fun w : rootsField F l b' => (w : F)) hy
    simpa [y] using this
  have hx : ((x : rootsField F l b) : F) ^ (Nat.card (rootsField F l b') - 1) = 1 := by
    have : ((x : rootsField F l b) : F) ^ (Nat.card (rootsField F l b') - 1) * (x : rootsField F l b) =
        1 * (x : rootsField F l b) := by
      rw [← pow_succ, Nat.sub_add_cancel hq, hy', one_mul]
    exact mul_right_cancel₀ hx0 this
  ext
  simpa using hx

theorem div_mul_div_eq_div_of_dvd_of_dvd {a q q' : ℕ} (h1 : q ∣ q') (h2 : q' ∣ a) (hq : 0 < q) (hq' : 0 < q') :
    a / q' * (q' / q) = a / q := by
  obtain ⟨t, rfl⟩ := h1
  obtain ⟨s, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left _ hq', Nat.mul_div_cancel_left _ hq, mul_assoc,
    Nat.mul_div_cancel_left _ hq, mul_comm]

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem galoisSubgroup_antitone (hO : OmAx l D) {m m' b b' : ℕ} (hm : m ≤ m') (hbb : b ≤ b') :
    GLa l D m' b' ≤ GLa l D m b := by
  apply IntermediateField.fixingSubgroup_antitone
  apply sup_le_sup (hO.2.2.2.2.2.2.1 hm)
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  apply IntermediateField.subset_adjoin
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbb
  rw [pow_add, pow_mul, hx, one_pow]

theorem compositum_mono (hO : OmAx l D) {m m' b b' : ℕ} (hm : m ≤ m') (hbb : b ≤ b') :
    LevelCompositumField l D m b ≤ LevelCompositumField l D m' b' :=
  sup_le_sup (hO.2.1 hm) (rootsField_le_of_level_le D.Om l hbb)

theorem constEmbedding_pow {io : D.Om → Cl K} (hio : IsEquivariantConstantEmbedding p D io) {S : Subfield D.Om}
    (hS : ∀ x ∈ S, x ∈ algebraicConstants p D) {x : D.Om} (hx : x ∈ S) : ∀ k : ℕ, io (x ^ k) = io x ^ k
  | 0 => by simpa using hio.2.2.1
  | k + 1 => by
    rw [pow_succ, (hio.2.2.2.1 _ (hS _ (S.pow_mem hx k)) _ (hS _ hx)).2, constEmbedding_pow hio hS hx k,
      pow_succ]

end HE
end G
end PadicSections
