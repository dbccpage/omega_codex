import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ProPProjection.NearestRootOfUnity

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CharacterProPProjection

open DworkFamily.St

variable {p : ℕ} [Fact p.Prime]

def sa (ν : Rep p 1) (g : AbsGaloisRat) : Ql p := (ν g).val 0 0

theorem glOne_mul_entry₂ (x y : GL (Fin 1) (Ql p)) : (x * y).val 0 0 = x.val 0 0 * y.val 0 0 := by
  simp [Matrix.mul_apply]

theorem glOne_pow_entry (x : GL (Fin 1) (Ql p)) (n : ℕ) : (x ^ n).val 0 0 = x.val 0 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, glOne_mul_entry₂, ih, pow_succ]

theorem glOne_entry_mul_inv_entry₂ (x : GL (Fin 1) (Ql p)) : x.val 0 0 * (x⁻¹).val 0 0 = 1 := by
  rw [← glOne_mul_entry₂, mul_inv_cancel]; simp

theorem glOne_entry_ne_zero₂ (x : GL (Fin 1) (Ql p)) : x.val 0 0 ≠ 0 := by
  intro h; have := glOne_entry_mul_inv_entry₂ x; rw [h, zero_mul] at this; exact zero_ne_one this

theorem glOne_ext₂ {x y : GL (Fin 1) (Ql p)} (h : x.val 0 0 = y.val 0 0) : x = y := by
  apply Units.ext; ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

section
variable {Mf : Fld} {ν : Rep p 1} (hI : IsRep Mf ν)
include hI

theorem sa_mul {g h : AbsGaloisRat} (hg : g ∈ Gal Mf) (hh : h ∈ Gal Mf) : sa ν (g * h) = sa ν g * sa ν h := by
  unfold sa; rw [hI.1 g hg h hh, glOne_mul_entry₂]

theorem sa_one : sa ν 1 = 1 := by
  have h := sa_mul hI (Gal Mf).one_mem (Gal Mf).one_mem
  rw [mul_one] at h
  have h0 : sa ν 1 ≠ 0 := glOne_entry_ne_zero₂ _
  have := mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  exact this

theorem sa_inv {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : sa ν g⁻¹ = (sa ν g)⁻¹ := by
  have h := sa_mul hI hg ((Gal Mf).inv_mem hg)
  rw [mul_inv_cancel, sa_one hI] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem sa_pow {g : AbsGaloisRat} (hg : g ∈ Gal Mf) (n : ℕ) : sa ν (g ^ n) = sa ν g ^ n := by
  induction n with
  | zero => simp [sa_one hI]
  | succ n ih => rw [pow_succ, sa_mul hI ((Gal Mf).pow_mem hg n) hg, ih, pow_succ]

theorem sa_cont : ContinuousOn (sa ν) (Gal Mf) := by
  have hc := hI.2
  have : Continuous fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  exact this.comp_continuousOn hc

def CharacterCongruentOneSubgroup : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal Mf ∧ ‖sa ν g - 1‖ < 1}
  one_mem' := ⟨(Gal Mf).one_mem, by rw [sa_one hI]; simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨(Gal Mf).mul_mem hg hh, ?_⟩
    rw [sa_mul hI hg hh]
    have ny : ‖sa ν g‖ ≤ 1 := norm_le_of_near norm_one hg'
    have e : sa ν g * sa ν h - 1 = sa ν g * (sa ν h - 1) + (sa ν g - 1) := by ring
    rw [e]; refine padicAlgCl_norm_add_lt_one ?_ hg'
    rw [norm_mul]
    calc ‖sa ν g‖ * ‖sa ν h - 1‖ ≤ 1 * ‖sa ν h - 1‖ := by gcongr
      _ < 1 := by simpa using hh'
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(Gal Mf).inv_mem hg, ?_⟩
    rw [sa_inv hI hg]
    have ny : ‖sa ν g‖ = 1 := norm_eq_of_near norm_one hg'
    have h0 : sa ν g ≠ 0 := glOne_entry_ne_zero₂ _
    have e : (sa ν g)⁻¹ - 1 = (1 - sa ν g) / sa ν g := by field_simp
    rw [e, norm_div, ny, div_one, norm_sub_rev]; exact hg'

theorem mem_characterCongruentOneSubgroup {g : AbsGaloisRat} : g ∈ CharacterCongruentOneSubgroup hI ↔ g ∈ Gal Mf ∧ ‖sa ν g - 1‖ < 1 := Iff.rfl

theorem UU_le_Gal : CharacterCongruentOneSubgroup hI ≤ Gal Mf := fun _ h => h.1

theorem isOpen_characterCongruentOneSubgroup [FiniteDimensional ℚ Mf] : IsOpen (CharacterCongruentOneSubgroup hI : Set AbsGaloisRat) := by
  have hG : IsOpen (Gal Mf : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen Mf
  have := (sa_cont hI).isOpen_inter_preimage hG (Metric.isOpen_ball (x := (1 : Ql p)) (ε := 1))
  convert this using 1
  ext g; simp [mem_characterCongruentOneSubgroup, Metric.mem_ball, dist_eq_norm]

theorem conj_mem_characterCongruentOneSubgroup {g u : AbsGaloisRat} (hg : g ∈ Gal Mf) (hu : u ∈ CharacterCongruentOneSubgroup hI) : g * u * g⁻¹ ∈ CharacterCongruentOneSubgroup hI := by
  have hu' := hu.1
  refine ⟨(Gal Mf).mul_mem ((Gal Mf).mul_mem hg hu') ((Gal Mf).inv_mem hg), ?_⟩
  rw [sa_mul hI ((Gal Mf).mul_mem hg hu') ((Gal Mf).inv_mem hg), sa_mul hI hg hu', sa_inv hI hg]
  have h0 : sa ν g ≠ 0 := glOne_entry_ne_zero₂ _
  have e : sa ν g * sa ν u * (sa ν g)⁻¹ = sa ν u := by field_simp
  rw [e]; exact hu.2

theorem index_UU_ne_zero [FiniteDimensional ℚ Mf] : (CharacterCongruentOneSubgroup hI).index ≠ 0 := by
  haveI := Subgroup.quotient_finite_of_isOpen (CharacterCongruentOneSubgroup hI) (isOpen_characterCongruentOneSubgroup hI)
  exact Subgroup.index_ne_zero_of_finite

theorem relIndex_UU_ne_zero [FiniteDimensional ℚ Mf] (A : Subgroup AbsGaloisRat) : (CharacterCongruentOneSubgroup hI).relIndex A ≠ 0 := by
  intro h
  have := Subgroup.relIndex_eq_zero_of_le_right (le_top : A ≤ ⊤) h
  rw [Subgroup.relIndex_top_right] at this
  exact index_UU_ne_zero hI this

theorem pow_relIndex_mem_characterCongruentOneSubgroup [FiniteDimensional ℚ Mf] {g : AbsGaloisRat} (hg : g ∈ Gal Mf) :
    g ^ (CharacterCongruentOneSubgroup hI).relIndex (Gal Mf) ∈ CharacterCongruentOneSubgroup hI := by
  have : ((CharacterCongruentOneSubgroup hI).subgroupOf (Gal Mf)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_characterCongruentOneSubgroup hI g.2 hn⟩
  have := Subgroup.pow_index_mem ((CharacterCongruentOneSubgroup hI).subgroupOf (Gal Mf)) ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf] at this
  simpa [Subgroup.relIndex] using this

theorem sa_norm [FiniteDimensional ℚ Mf] {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : ‖sa ν g‖ = 1 := by
  set n := (CharacterCongruentOneSubgroup hI).relIndex (Gal Mf)
  have hn : n ≠ 0 := relIndex_UU_ne_zero hI _
  have h := (pow_relIndex_mem_characterCongruentOneSubgroup hI hg).2
  rw [sa_pow hI hg] at h
  have h1 := norm_eq_of_near norm_one h
  rw [norm_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h1

theorem exists_m [FiniteDimensional ℚ Mf] : ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧
    ∀ g ∈ Gal Mf, ‖sa ν g ^ m - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  set n := (CharacterCongruentOneSubgroup hI).relIndex (Gal Mf) with hndef
  have hn : n ≠ 0 := relIndex_UU_ne_zero hI _
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnm; exact hn hnm
  refine ⟨m, hm0, ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm, fun g hg => ?_⟩
  have h := (pow_relIndex_mem_characterCongruentOneSubgroup hI hg).2
  rw [sa_pow hI hg, ← hndef, hnm] at h
  refine frob ?_ e ?_
  · rw [norm_pow, sa_norm hI hg, one_pow]
  · rwa [← pow_mul, mul_comm]

theorem coprime_relIndex [FiniteDimensional ℚ Mf] (A : Subgroup AbsGaloisRat) (hA : A ≤ Gal Mf) :
    Nat.Coprime ((CharacterCongruentOneSubgroup hI).relIndex A) p := by
  have hp : p.Prime := Fact.out
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_).symm
  intro hdvd
  have : ((CharacterCongruentOneSubgroup hI).subgroupOf A).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_characterCongruentOneSubgroup hI (hA g.2) hn⟩
  have : ((CharacterCongruentOneSubgroup hI).subgroupOf A).FiniteIndex := ⟨relIndex_UU_ne_zero hI A⟩
  rw [Subgroup.relIndex, Subgroup.index_eq_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hgp : g ^ p ∈ (CharacterCongruentOneSubgroup hI).subgroupOf A := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    have h1 := pow_orderOf_eq_one (QuotientGroup.mk g : A ⧸ (CharacterCongruentOneSubgroup hI).subgroupOf A)
    rwa [hx] at h1
  have hg1 : (g : A) ∉ (CharacterCongruentOneSubgroup hI).subgroupOf A := by
    intro hmem
    rw [← QuotientGroup.eq_one_iff] at hmem
    rw [hmem, orderOf_one] at hx
    exact hp.one_lt.ne hx
  rw [Subgroup.mem_subgroupOf] at hgp hg1
  apply hg1
  have hgM : (g : AbsGaloisRat) ∈ Gal Mf := hA g.2
  refine ⟨hgM, ?_⟩
  have h := hgp.2
  push_cast at h
  rw [sa_pow hI hgM] at h
  refine frob (le_of_eq (sa_norm hI hgM)) 1 ?_
  simpa using h

end
end ArtinGaloisProofs.CharacterProPProjection
