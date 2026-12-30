import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.CharacterExistence
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.FromCharacters

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

def GlobalChar (F' : Fld) (l : ℕ) : Prop := ∃ θ : AbsGaloisRat → ZMod l, (∀ a ∈ Gal F', ∀ b ∈ Gal F', θ (a * b) = θ a + θ b) ∧
  (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F', ∀ h ∈ Gal F' ⊓ Gal F1, θ (a * h) = θ a) ∧ ∃ g ∈ Gal F', θ g ≠ 0

theorem nontrivLoc_of_global (hCh : CharactersWithLocalConditions.Chebotarev)
    (hG : ∀ F' : Fld, FiniteDimensional ℚ F' → TotReal F' → ∀ l, l.Prime → GlobalChar F' l) : NontrivLoc := by
  intro F' hfd hT l hl B hBp
  obtain ⟨θ, hadd, ⟨F1, hfd1, hcont⟩, g1, hg1, hyp412⟩ := hG F' hfd hT l hl
  set K := kerS F' θ hadd with hK
  have hmemK : ∀ a, a ∈ K ↔ a ∈ Gal F' ∧ θ a = 0 := fun a => Iff.rfl
  have h1 : θ 1 = 0 := add_zero_one hadd
  have hGK : Gal (F' ⊔ F1) ≤ K := by
    intro h hh
    have ha : h ∈ Gal F' := Gal_anti le_sup_left hh
    refine (hmemK h).mpr ⟨ha, ?_⟩
    have := hcont 1 (one_mem _) h (Subgroup.mem_inf.mpr ⟨ha, Gal_anti le_sup_right hh⟩)
    rwa [one_mul, h1] at this
  have hopen : IsOpen (K : Set AbsGaloisRat) := Subgroup.isOpen_mono hGK (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hopen
  set FF := IntermediateField.fixedField K with hFF
  have hGalEqSubgroup : Gal FF = K := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hclosed⟩ : ClosedSubgroup AbsGaloisRat)
  have hFFle : FF ≤ F' ⊔ F1 := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    exact mem_of_fix fun g hg => hx g (hGK hg)
  have hfdFF : FiniteDimensional ℚ FF := fd_of_le hFFle
  have hF'FF : F' ≤ FF := by
    rw [hFF, IntermediateField.le_iff_le]
    exact fun a ha => ((hmemK a).mp ha).1
  have hGal : CharactersWithLocalConditions.GalOver F' FF := by
    refine ⟨hF'FF, fun g hg h hh => ?_⟩
    have hh' : h ∈ K := hGalEqSubgroup ▸ hh
    show g * h * g⁻¹ ∈ Gal FF
    rw [hGalEqSubgroup]
    exact (hmemK _).mpr ⟨mul_mem (mul_mem hg ((hmemK h).mp hh').1) (inv_mem hg),
      by rw [add_conj hadd hg ((hmemK h).mp hh').1]; exact ((hmemK h).mp hh').2⟩
  obtain ⟨P0, hP0m, hP0B, -, φ, hfr, hφ⟩ := hCh F' FF hfdFF hGal g1 hg1 B hBp
  have hφF : φ ∈ Gal F' := hfr.1
  have hφD : φ ∈ DecompositionGroupAt P0 := frob_dec' hP0m hfr.2
  have hk : θ (φ⁻¹ * g1) = 0 := ((hmemK _).mp (hGalEqSubgroup ▸ hφ)).2
  have hθφ : θ φ = θ g1 := by
    have := hadd φ hφF (φ⁻¹ * g1) (mul_mem (inv_mem hφF) hg1)
    rw [mul_inv_cancel_left, hk, add_zero] at this
    exact this.symm
  refine ⟨P0, hP0m, hP0B, θ, ⟨fun a ha b hb => hadd a (Subgroup.mem_inf.mp ha).2 b (Subgroup.mem_inf.mp hb).2,
    F1, hfd1, fun a ha h hh => ?_⟩, φ, Subgroup.mem_inf.mpr ⟨hφD, hφF⟩, by rw [hθφ]; exact hyp412⟩
  obtain ⟨hh1, hh2⟩ := Subgroup.mem_inf.mp hh
  exact hcont a (Subgroup.mem_inf.mp ha).2 h (Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hh1).2, hh2⟩)

theorem zpowers_inv {c : AbsGaloisRat} (hc : c * c = 1) : ∀ a ∈ Subgroup.zpowers c, a = 1 ∨ a = c := by
  intro a ha
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hc2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hc
  have : c ^ k = c ^ (k % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
    rw [zpow_add, zpow_mul, hc2, one_zpow, one_mul]
  rw [this]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h]
  · left; simp
  · right; simp

theorem global_two (hB : LemmaB1_1) {F' : Fld} (hfd : FiniteDimensional ℚ F') (hT : TotReal F') : GlobalChar F' 2 := by
  let φ : Qb →+* ℂ := Classical.arbitrary _
  obtain ⟨c0, hc0⟩ := exists_cc φ
  have hc := (ccOf_eq hc0).symm ▸ hc0
  set c := ccOf φ with hcdef
  have hcc : c * c = 1 := cc_sq ⟨φ, hc⟩
  have hcF : c ∈ Gal F' := mem_Gal.mpr (hT c ⟨φ, hc⟩)
  set i := ArtinGalois.Data.sq (-1)
  have hi : i ^ 2 = -1 := by rw [sq_sq]; simp
  have hci : c i ≠ i := by
    intro h
    have h1 : φ i = star (φ i) := by rw [← hc, h]
    have h2 : φ i ^ 2 = -1 := by rw [← map_pow, hi]; simp
    have h3 : (φ i).re ^ 2 - (φ i).im ^ 2 = -1 ∧ 2 * (φ i).re * (φ i).im = 0 := by
      have := congrArg Complex.re h2
      have h' := congrArg Complex.im h2
      simp [pow_two] at this h'
      constructor <;> nlinarith [this, h']
    have him : (φ i).im = 0 := by
      have := congrArg Complex.im h1
      simp at this
      linarith
    rw [him] at h3
    nlinarith [h3.1, sq_nonneg (φ i).re]
  have hc1 : c ≠ 1 := fun h => hci (by rw [h]; rfl)
  let cv : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod 2 := fun _ g => if g = 1 then 0 else 1
  have hD : ∀ a ∈ DecompositionGroupAt₂ F' (Sum.inr φ), a = 1 ∨ a = c := fun a ha =>
    zpowers_inv hcc a (Subgroup.mem_inf.mp ha).1
  obtain ⟨θ, hadd, hcont, hloc⟩ := exists_character_restrict_eq_local hB hfd Nat.prime_two {Sum.inr φ} cv
    (fun v hv P hP => by rw [Finset.mem_singleton.mp hv] at hP; cases hP)
    (fun v hv v' hv' _ => by rw [Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hv'])
    (fun v hv a ha b hb => by
      rw [Finset.mem_singleton.mp hv] at ha hb ⊢
      rcases hD a ha with rfl | rfl <;> rcases hD b hb with rfl | rfl
      · simp [cv]
      · simp [cv, hc1]
      · simp [cv, hc1]
      · simp only [cv, hcc, if_pos, if_neg hc1]; decide)
    (fun v hv => ⟨sqrtF (-1), inferInstance, fun a ha h hh => by
      rw [Finset.mem_singleton.mp hv] at ha hh ⊢
      obtain ⟨hh1, hh2⟩ := Subgroup.mem_inf.mp hh
      rcases hD h hh1 with rfl | rfl
      · rw [mul_one]
      · exact absurd (mem_Gal.mp hh2 i (IntermediateField.subset_adjoin ℚ _ rfl)) hci⟩)
  refine ⟨θ, hadd, hcont, c, hcF, ?_⟩
  rw [hloc (Sum.inr φ) (Finset.mem_singleton_self _) c (Subgroup.mem_inf.mpr ⟨Subgroup.mem_zpowers c, hcF⟩)]
  simp [cv, hc1]

theorem omega2_of_globalOdd (hOdd : LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → ∀ F' : Fld, FiniteDimensional ℚ F' → TotReal F' →
    ∀ l, l.Prime → l ≠ 2 → GlobalChar F' l) : ArtinGalois.BNodes5.Omega2 := by
  apply omega2_of_psiAll
  intro h1 h2
  apply psiAll h1 h2
  apply nontrivLoc_of_global h2
  intro F' hfd hT l hl
  by_cases h : l = 2
  · subst h; exact global_two h1 hfd hT
  · exact hOdd h1 h2 F' hfd hT l hl h

end ArtinGaloisProofs.b1_omega
