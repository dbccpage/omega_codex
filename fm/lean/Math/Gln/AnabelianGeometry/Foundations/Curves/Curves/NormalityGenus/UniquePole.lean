import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.BasisValuesAtPole
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.MonomialSubalgebra

noncomputable section

namespace PadicSections
namespace V

def TableMonomialWeight {m : ℕ} (d : Fin (m + 1) → ℕ) (a : ℕ × Fin (m + 1)) : ℕ := (m + 1) * a.1 + d a.2

def TableMaxSupportWeight {K : Type*} [Zero K] {m : ℕ} (d : Fin (m + 1) → ℕ) (l : ℕ × Fin (m + 1) →₀ K) : ℕ :=
  l.support.sup (TableMonomialWeight d)

theorem tableMonomialWeight_inj {m : ℕ} {d : Fin (m + 1) → ℕ} (hmod : ∀ i, d i % (m + 1) = (i : ℕ)) :
    Function.Injective (TableMonomialWeight d) := by
  intro a b h
  simp only [TableMonomialWeight] at h
  have h2 : a.2 = b.2 := by
    apply Fin.ext
    have e := congrArg (· % (m + 1)) h
    simp only [Nat.mul_add_mod, hmod] at e
    exact e
  rw [h2] at h
  have h1 : a.1 = b.1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (Nat.add_right_cancel h)
  exact Prod.ext h1 h2

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ} {d : Fin (m + 1) → ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}
  (V : ValuationSubring F)

theorem v_term (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) (a : ℕ × Fin (m + 1)) {r : K}
    (hr0 : r ≠ 0) :
    V.valuation (r • TableMonomial x om a) ^ (m + 1) = V.valuation x ^ TableMonomialWeight d a := by
  rw [Algebra.smul_def, map_mul, valuationSubring_valuation_const_eq_one V hK hr0, one_mul, TableMonomial, map_mul,
    mul_pow, map_pow, ← pow_mul, valuation_tableBasis_pow_eq V hK hd hrel hx, TableMonomialWeight, pow_add,
    mul_comm a.1 (m + 1)]

theorem v_ev (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) (l : ℕ × Fin (m + 1) →₀ K)
    (hl : l ≠ 0) :
    V.valuation (Finsupp.linearCombination K (TableMonomial x om) l) ^ (m + 1) =
      V.valuation x ^ TableMaxSupportWeight d l := by
  classical
  have hs : 1 < V.valuation x := lt_of_not_ge fun h => hx ((V.valuation_le_one_iff _).1 h)
  have hs0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hl
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image l.support (TableMonomialWeight d) hne
  have hW : TableMaxSupportWeight d l = TableMonomialWeight d a0 :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup ha0)
  have hterm : ∀ a ∈ l.support, V.valuation (l a • TableMonomial x om a) ^ (m + 1) =
      V.valuation x ^ TableMonomialWeight d a := fun a ha =>
    v_term V hK hd hrel hx a (Finsupp.mem_support_iff.1 ha)
  have hne0 : V.valuation (l a0 • TableMonomial x om a0) ≠ 0 := fun h => by
    have := hterm a0 ha0
    rw [h, zero_pow (by omega)] at this
    exact pow_ne_zero _ hs0 this.symm
  have hlt : ∀ b ∈ l.support, b ≠ a0 → V.valuation (l b • TableMonomial x om b) <
      V.valuation (l a0 • TableMonomial x om a0) := by
    intro b hb hba
    apply lt_of_pow_lt_pow_left₀ (m + 1) zero_le
    rw [hterm b hb, hterm a0 ha0]
    exact pow_lt_pow_right₀ hs (lt_of_le_of_ne (hmax b hb)
      (fun h => hba (tableMonomialWeight_inj hd.2.1 h)))
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    v_sum_eq V l.support (fun a => l a • TableMonomial x om a) ha0 hne0 hlt,
    hterm a0 ha0, hW]

theorem linearCombination_tableMonomial_ne_zero (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) {l : ℕ × Fin (m + 1) →₀ K}
    (hl : l ≠ 0) : Finsupp.linearCombination K (TableMonomial x om) l ≠ 0 := by
  intro h
  have := v_ev V hK hd hrel hx l hl
  have hs0 : V.valuation x ≠ 0 := fun h0 => hx (by
    rw [← V.valuation_le_one_iff, h0]; exact zero_le)
  rw [h, map_zero, zero_pow (by omega)] at this
  exact pow_ne_zero _ hs0 this.symm

theorem div_mem_iff_tableMaxSupportWeight_le (hK : ∀ a : K, algebraMap K F a ∈ V) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om) (hx : x ∉ V) (la lb : ℕ × Fin (m + 1) →₀ K)
    (hb : lb ≠ 0) :
    Finsupp.linearCombination K (TableMonomial x om) la /
        Finsupp.linearCombination K (TableMonomial x om) lb ∈ V ↔
      TableMaxSupportWeight d la ≤ TableMaxSupportWeight d lb := by
  have hs : 1 < V.valuation x := lt_of_not_ge fun h => hx ((V.valuation_le_one_iff _).1 h)
  by_cases ha : la = 0
  · subst ha
    simp [TableMaxSupportWeight]
  · have hb0 := linearCombination_tableMonomial_ne_zero V hK hd hrel hx hb
    rw [← V.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0)),
      ← pow_le_pow_iff_left₀ zero_le zero_le (Nat.succ_ne_zero m),
      v_ev V hK hd hrel hx la ha, v_ev V hK hd hrel hx lb hb,
      pow_le_pow_iff_right₀ hs]


theorem exists_eq_div_linearCombination_tableMonomial (hrel : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) (y : F) :
    ∃ la lb : ℕ × Fin (m + 1) →₀ K, y = Finsupp.linearCombination K (TableMonomial x om) la /
      Finsupp.linearCombination K (TableMonomial x om) lb := by
  have hy : y ∈ IntermediateField.adjoin K (insert x (Set.range om)) := by rw [hg]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_tableMonomialSpan hrel] at hr ht
  unfold TableMonomialSpan at hr ht
  obtain ⟨la, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hr
  obtain ⟨lb, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ht
  exact ⟨la, lb, by simp only [Finsupp.linearCombination_apply]⟩

theorem valuationSubring_eq_of_notMem_of_mulTable (V' : ValuationSubring F) (hK : ∀ a : K, algebraMap K F a ∈ V)
    (hK' : ∀ a : K, algebraMap K F a ∈ V') (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) (hx : x ∉ V) (hx' : x ∉ V') :
    V = V' := by
  ext y
  obtain ⟨la, lb, rfl⟩ := exists_eq_div_linearCombination_tableMonomial hrel hg y
  by_cases hb : lb = 0
  · subst hb
    simp
  · rw [div_mem_iff_tableMaxSupportWeight_le V hK hd hrel hx la lb hb, div_mem_iff_tableMaxSupportWeight_le V' hK' hd hrel hx' la lb hb]

end

end V
end PadicSections
