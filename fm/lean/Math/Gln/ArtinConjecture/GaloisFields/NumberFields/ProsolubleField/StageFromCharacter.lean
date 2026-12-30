import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.FiniteStages
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.CountableFieldPairs

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

def PsiAll : Prop := ∀ F W Ω : Fld, FiniteDimensional ℚ F → FiniteDimensional ℚ W → F ≤ W → Stab F W →
  FinAllowed F W Ω → ∀ t : LocalCharacterProblem, t.Valid F → t.F' ≤ Ω →
  ∃ ψ : AbsGaloisRat → ZMod t.l, (∀ a ∈ Gal t.F', ∀ b ∈ Gal t.F', ψ (a * b) = ψ a + ψ b) ∧
    (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal t.F', ∀ h ∈ Gal t.F' ⊓ Gal F1, ψ (a * h) = ψ a) ∧
    (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ψ c = 0) ∧
    (∀ g ∈ Gal F, ∃ φ ∈ Gal Ω, (∀ x ∈ W, φ x = g x) ∧ ∀ g' ∈ Gal F, ψ (g'⁻¹ * φ * g') = 0) ∧
    (∃ g ∈ Gal t.F', ψ g ≠ 0) ∧ ∀ P ∈ t.Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal t.F', ψ g = t.χ P g

def kerS (F' : Fld) {l : ℕ} (ψ : AbsGaloisRat → ZMod l) (hadd : ∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b) :
    Subgroup AbsGaloisRat where
  carrier := {a | a ∈ Gal F' ∧ ψ a = 0}
  one_mem' := ⟨one_mem _, by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    exact left_eq_add.mp this⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hadd a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have h1 : ψ 1 = 0 := by
      have := hadd 1 (one_mem _) 1 (one_mem _)
      simp only [mul_one] at this
      exact left_eq_add.mp this
    have := hadd a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, h1, ha.2, zero_add] at this
    exact this.symm⟩

theorem localCharacterStageStep_of_character (hP : PsiAll) : StepBAll := by
  intro F W hfdF hfdW hFW hSW Ω hΩ t ht htΩ
  obtain ⟨ψ, hadd, ⟨F1, hfd1, hcont⟩, hcc, hfrob, hnt, hloc⟩ := hP F W Ω hfdF hfdW hFW hSW hΩ t ht htΩ
  obtain ⟨⟨hFΩ, hSΩ, hTΩ, hPΩ, hdis⟩, hfdΩ⟩ := hΩ
  have hfd' : FiniteDimensional ℚ t.F' := ht.2.1
  set K := kerS t.F' ψ hadd with hK
  have hmemK : ∀ a, a ∈ K ↔ a ∈ Gal t.F' ∧ ψ a = 0 := fun a => Iff.rfl
  have h1 : ψ 1 = 0 := ((hmemK 1).mp (one_mem K)).2
  have hGK : Gal (t.F' ⊔ F1) ≤ K := by
    intro h hh
    have ha : h ∈ Gal t.F' := Gal_anti le_sup_left hh
    have hb : h ∈ Gal F1 := Gal_anti le_sup_right hh
    refine (hmemK h).mpr ⟨ha, ?_⟩
    have := hcont 1 (one_mem _) h ⟨ha, hb⟩
    rw [one_mul, h1] at this
    exact this
  have : FiniteDimensional ℚ (t.F' ⊔ F1 : Fld) := inferInstance
  have hopen : IsOpen (K : Set AbsGaloisRat) := Subgroup.isOpen_mono hGK (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hopen
  set FF := IntermediateField.fixedField K with hFF
  have hGalEqSubgroup : Gal FF = K := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hclosed⟩ : ClosedSubgroup AbsGaloisRat)
  have hFFle : FF ≤ t.F' ⊔ F1 := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    exact mem_of_fix fun g hg => hx g (hGK hg)
  have hfdFF : FiniteDimensional ℚ FF := fd_of_le hFFle
  have hF'FF : t.F' ≤ FF := by
    rw [hFF, IntermediateField.le_iff_le]
    exact fun a ha => ((hmemK a).mp ha).1
  have hTFF : TotReal FF := by
    intro c hc x hx
    have hcF' : c ∈ Gal t.F' := mem_Gal.mpr fun y hy => hTΩ c hc y (htΩ hy)
    have : c ∈ Gal FF := by rw [hGalEqSubgroup]; exact (hmemK c).mpr ⟨hcF', hcc c hc⟩
    exact mem_Gal.mp this x hx
  obtain ⟨m, hm⟩ := exists_derived_le_gal_of_prosoluble hPΩ htΩ
  have hcomm : ∀ a ∈ Gal t.F', ∀ b ∈ Gal t.F', a * b * a⁻¹ * b⁻¹ ∈ Gal FF := by
    intro a ha b hb
    rw [hGalEqSubgroup]
    refine (hmemK _).mpr ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
    have hinv : ∀ c ∈ Gal t.F', ψ c⁻¹ = -ψ c := by
      intro c hc
      have := hadd c hc c⁻¹ (inv_mem hc)
      rw [mul_inv_cancel, h1] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    rw [hadd _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb), hadd _ (mul_mem ha hb) _ (inv_mem ha),
      hadd _ ha _ hb, hinv a ha, hinv b hb]
    ring
  have hfdE : FiniteDimensional ℚ (RelativeGaloisClosure F FF) := finiteDimensional_galoisClosure F FF
  have hdis' : (Ω ⊔ RelativeGaloisClosure F FF) ⊓ W = F := by
    refine le_antisymm ?_ (le_inf (hFΩ.trans le_sup_left) hFW)
    rintro x ⟨hx1, hx2⟩
    apply mem_of_fix
    intro g hg
    obtain ⟨φ, hφΩ, hφW, hφ0⟩ := hfrob g hg
    have hφE : φ ∈ Gal (RelativeGaloisClosure F FF) := by
      apply mem_gal_galoisClosure
      intro g' hg'
      rw [hGalEqSubgroup]
      exact (hmemK _).mpr ⟨Gal_anti htΩ (Gal_conj' hSΩ hg' hφΩ), hφ0 g' hg'⟩
    rw [← hφW x hx2]
    exact mem_Gal.mp (inf_le_Gal_sup Ω (RelativeGaloisClosure F FF) ⟨hφΩ, hφE⟩) x hx1
  refine ⟨Ω ⊔ RelativeGaloisClosure F FF, le_sup_left, ⟨⟨hFΩ.trans le_sup_left, Stab_sup hSΩ (stable_galoisClosure F FF),
    TotReal_sup hTΩ (totallyReal_galoisClosure hTFF), sup_le hPΩ (prosoluble_galoisClosure (Der_succ_le hm hcomm)), hdis'⟩, inferInstance⟩, ?_⟩
  refine ⟨ψ, hadd, ⟨FF, hF'FF, (le_galoisClosure F FF).trans le_sup_right, hfdFF, fun a ha h hh => ?_⟩, hnt, hloc⟩
  rw [hGalEqSubgroup] at hh
  rw [hadd a ha h ((hmemK h).mp hh).1, ((hmemK h).mp hh).2, add_zero]

theorem omega2_of_psi (hP : LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → PsiAll) (hEB : ∀ F : Fld, FiniteDimensional ℚ F → LocalCharacterProblemEnumeration F) :
    ArtinGalois.BNodes5.Omega2 :=
  omega2_of_steps (fun h1 h2 => localCharacterStageStep_of_character (hP h1 h2)) hEB fieldPairEnumeration_holds

end ArtinGaloisProofs.b1_omega
