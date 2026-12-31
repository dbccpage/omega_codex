import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.RepresentativePrimes

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

abbrev Code : Type := Finset Qb × ℕ × Finset (Finset Qb × List Qb × Finset (List Qb × ℕ))

def decodeWith (F' : Fld) (c : Code) : LocalCharacterProblem where
  F' := F'
  l := c.2.1
  Z := c.2.2.image fun e => maximalIdealOverSpan F' e.1
  χ := fun R x => if h : ∃ e ∈ c.2.2, maximalIdealOverSpan F' e.1 = R ∧ ∃ n, (e.2.1.map x, n) ∈ e.2.2
    then ((Classical.choose (Classical.choose_spec h).2.2 : ℕ) : ZMod c.2.1) else 0

def decode (c : Code) : LocalCharacterProblem := decodeWith (IntermediateField.adjoin ℚ (c.1 : Set Qb)) c

def sOf (K : Fld) : Finset Qb :=
  if h : ∃ s : Finset Qb, IntermediateField.adjoin ℚ (s : Set Qb) = K then Classical.choose h else ∅

theorem sOf_spec (K : Fld) [FiniteDimensional ℚ K] : IntermediateField.adjoin ℚ (sOf K : Set Qb) = K := by
  unfold sOf; rw [dif_pos (fd_eq_adjoin K)]; exact Classical.choose_spec (fd_eq_adjoin K)

section
variable (t : LocalCharacterProblem) (P : Ideal Zb)

def representativeMaximalIdeal : Ideal Zb := maximalIdealOverSpan t.F' (gensOf t.F' (P.under (𝓞 t.F')))
def aP : AbsGaloisRat := if h : ∃ a ∈ Gal t.F', P = a • representativeMaximalIdeal t P then Classical.choose h else 1
def χP : AbsGaloisRat → ZMod t.l := fun x => t.χ P (aP t P * x * (aP t P)⁻¹)
def F1P : Fld := if h : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧
    ∀ x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F', ∀ y ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F' ⊓ Gal F1, χP t P (x * y) = χP t P x
  then Classical.choose h else ⊥
def FieldGeneratorList : List Qb := (sOf (F1P t P)).toList
def LocalCharacterValueFinset : Finset (List Qb × ℕ) := if h : (localCharacterValueTable t.F' (representativeMaximalIdeal t P) (FieldGeneratorList t P) (χP t P)).Finite then h.toFinset else ∅
def entry : Finset Qb × List Qb × Finset (List Qb × ℕ) := (gensOf t.F' (P.under (𝓞 t.F')), FieldGeneratorList t P, LocalCharacterValueFinset t P)
end

def code (t : LocalCharacterProblem) : Code := (sOf t.F', t.l, t.Z.image (entry t))

theorem entry_facts {F : Fld} {t : LocalCharacterProblem} (ht : t.Valid F) {P : Ideal Zb} (hP : P ∈ t.Z) :
    (representativeMaximalIdeal t P).IsMaximal ∧ (representativeMaximalIdeal t P).under (𝓞 t.F') = P.under (𝓞 t.F') ∧ aP t P ∈ Gal t.F' ∧ P = aP t P • representativeMaximalIdeal t P ∧
    LocChar t.l t.F' (representativeMaximalIdeal t P) (χP t P) ∧
    ∀ x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F', ∀ n : ℕ, ((FieldGeneratorList t P).map x, n) ∈ LocalCharacterValueFinset t P ↔ n = (χP t P x).val := by
  obtain ⟨-, hfd, hl, hZ, -⟩ := ht
  have : NeZero t.l := ⟨hl.ne_zero⟩
  obtain ⟨hPm, hPχ⟩ := hZ P hP
  have hex : ∃ R : Ideal Zb, R.IsMaximal ∧ R.under (𝓞 t.F') = spanIntegralElements t.F' (gensOf t.F' (P.under (𝓞 t.F'))) :=
    ⟨P, hPm, (gensOf_spec t.F' _).symm⟩
  obtain ⟨hRm, hRu⟩ := maximalIdealOverSpan_spec hex
  rw [gensOf_spec] at hRu
  have hRu' : (representativeMaximalIdeal t P).under (𝓞 t.F') = P.under (𝓞 t.F') := hRu
  have htr := trans_primes (F' := t.F') hRm.isPrime hPm.isPrime hRu'.symm
  have htr' : ∃ a ∈ Gal t.F', P = a • representativeMaximalIdeal t P := htr
  have ha : aP t P ∈ Gal t.F' ∧ P = aP t P • representativeMaximalIdeal t P := by
    unfold aP; rw [dif_pos htr']; exact Classical.choose_spec htr'
  have hloc : LocChar t.l t.F' (representativeMaximalIdeal t P) (χP t P) := LocChar_move ha.1 ha.2 hPχ
  refine ⟨hRm, hRu', ha.1, ha.2, hloc, ?_⟩
  obtain ⟨hadd, hc⟩ := hloc
  have hF1 : FiniteDimensional ℚ (F1P t P) ∧ ∀ x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F',
      ∀ y ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F' ⊓ Gal (F1P t P), χP t P (x * y) = χP t P x := by
    unfold F1P; rw [dif_pos hc]; exact Classical.choose_spec hc
  have : FiniteDimensional ℚ (F1P t P) := hF1.1
  have hadj := sOf_spec (F1P t P)
  have hfin := localCharacterValueTable_finite t.F' (representativeMaximalIdeal t P) (χP t P) (sOf (F1P t P))
  have hT : LocalCharacterValueFinset t P = hfin.toFinset := by unfold LocalCharacterValueFinset FieldGeneratorList; rw [dif_pos hfin]
  have hcons : ∀ x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F', ∀ g ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F',
      (FieldGeneratorList t P).map x = (FieldGeneratorList t P).map g → χP t P x = χP t P g := by
    intro x hx g hg he
    have hgx : g⁻¹ * x ∈ Gal (F1P t P) := by
      rw [← hadj]
      apply mem_Gal_adjoin
      intro y hy
      have hy' : y ∈ FieldGeneratorList t P := Finset.mem_toList.mpr hy
      have := List.map_inj_left.mp he.symm y hy'
      rw [AlgEquiv.mul_apply, ← this]
      simp
    have hmem : g⁻¹ * x ∈ DecompositionGroupAt (representativeMaximalIdeal t P) ⊓ Gal t.F' ⊓ Gal (F1P t P) :=
      Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hg) hx, hgx⟩
    have := hF1.2 g hg _ hmem
    rw [mul_inv_cancel_left] at this
    exact this
  intro x hx n
  rw [hT, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨g, hg, he⟩
    simp only [Prod.mk.injEq] at he
    rw [he.2, hcons x hx g hg he.1]
  · intro hn
    exact ⟨x, hx, by rw [hn]; rfl⟩

end ArtinGaloisProofs.b1_omega
