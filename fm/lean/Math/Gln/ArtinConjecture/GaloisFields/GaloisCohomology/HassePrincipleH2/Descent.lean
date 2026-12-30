import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.RestrictionInjective
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RestrictionInjectiveH2
open Matrix ArtinGalois.Data DworkFamily.St

instance isGalois_rat_algClosure : IsGalois ℚ Qb := {}

theorem isOpen_gal (K : Fld) [FiniteDimensional ℚ K] : IsOpen ((Gal K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
  IntermediateField.fixingSubgroup_isOpen K

theorem exists_fld {V : Subgroup AbsGaloisRat} (hV : IsOpen (V : Set AbsGaloisRat)) : ∃ K : Fld, FiniteDimensional ℚ K ∧ Gal K = V := by
  have e : Gal (IntermediateField.fixedField V) = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen hV⟩
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by
    change IsOpen (Gal (IntermediateField.fixedField V) : Set AbsGaloisRat); rwa [e]), e⟩

theorem exists_normal {V : Subgroup AbsGaloisRat} (hV : IsOpen (V : Set AbsGaloisRat)) :
    ∃ N : Subgroup AbsGaloisRat, N.Normal ∧ IsOpen (N : Set AbsGaloisRat) ∧ N ≤ V := by
  have : Finite (AbsGaloisRat ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨V.normalCore, inferInstance,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV)),
    V.normalCore_le⟩

theorem descend {l d : ℕ} (F : Fld) [FiniteDimensional ℚ F] (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
    (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b)
    (hρ1 : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1)
    (z : AbsGaloisRat → AbsGaloisRat → Fin d → ZMod l) (hz : IsContinuousTwoCocycle ρ F z) (U : Subgroup AbsGaloisRat) (hUF : U ≤ Gal F)
    (hUo : IsOpen (U : Set AbsGaloisRat)) (hidx : IsUnit ((Nat.card (Gal F ⧸ U.subgroupOf (Gal F)) : ℕ) : ZMod l))
    (y : AbsGaloisRat → Fin d → ZMod l) (V : Subgroup AbsGaloisRat) (hVo : IsOpen (V : Set AbsGaloisRat)) (hyV : ∀ a ∈ U, ∀ h ∈ V, y (a * h) = y a)
    (hy : ∀ a ∈ U, ∀ b ∈ U, z a b = dd ρ y a b) : IsContinuousTwoCoboundary ρ (Gal F) z := by
  obtain ⟨F1, hF1, hρF1⟩ := hρ1
  obtain ⟨F2, hF2, hzF2⟩ := hz.2
  have o : IsOpen ((V ⊓ U ⊓ Gal F1 ⊓ Gal F2 ⊓ Gal F : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    (((hVo.inter hUo).inter (isOpen_gal F1)).inter (isOpen_gal F2)).inter (isOpen_gal F)
  obtain ⟨N, hN, hNo, hNle⟩ := exists_normal o
  have hfin : Finite (Gal F ⧸ U.subgroupOf (Gal F)) :=
    Subgroup.quotient_finite_of_isOpen' (Gal F) (U.subgroupOf (Gal F)) (isOpen_gal F)
      (hUo.preimage continuous_subtype_val)
  have mN : ∀ h ∈ N, h ∈ V ∧ h ∈ U ∧ h ∈ Gal F1 ∧ h ∈ Gal F2 ∧ h ∈ Gal F := fun h hh => by
    have := hNle hh
    simp only [Subgroup.mem_inf] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  classical
  set y' : AbsGaloisRat → Fin d → ZMod l := fun g => if g ∈ U then y g else 0 with hy'd
  have hy'N : ∀ a ∈ Gal F, ∀ h ∈ N, y' (a * h) = y' a := fun a _ h hh => by
    by_cases ha : a ∈ U
    · simp only [hy'd, if_pos ha, if_pos (U.mul_mem ha (mN h hh).2.1), hyV a ha h (mN h hh).1]
    · have : a * h ∉ U := fun e => ha (by simpa using U.mul_mem e (U.inv_mem (mN h hh).2.1))
      simp only [hy'd, if_neg ha, if_neg this]
  have hy' : ∀ a ∈ U, ∀ b ∈ U, z a b = dd ρ y' a b := fun a ha b hb => by
    simp only [dd, hy'd, if_pos ha, if_pos hb, if_pos (U.mul_mem ha hb)]; exact hy a ha b hb
  obtain ⟨w, hwN, hw⟩ := cores ρ (Gal F) U N hUF (fun h hh => (mN h hh).2.1) hidx hρ
    (fun h hh => hρF1 h ⟨(mN h hh).2.2.1, (mN h hh).2.2.2.2⟩) z hz.1
    (fun a ha b hb h hh h' hh' => hzF2 a ha b hb h (mN h hh).2.2.2.1 h' (mN h' hh').2.2.2.1)
    y' hy'N hy'
  obtain ⟨K, hK, hKN⟩ := exists_fld hNo
  exact ⟨w, ⟨K, hK, fun a ha h hh => hwN a ha h (hKN ▸ hh.2)⟩, fun a ha b hb => hw a ha b hb⟩

end ArtinGaloisProofs.RestrictionInjectiveH2
