import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.RelationDescent
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.FiniteLevels
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.DivisibleClassGroup
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.SeparableStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.DegreeOnePlaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem constClosurePlace_pair (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n)
    (W W' : letI := constantExtensionAlgebra ka K; B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :
    letI := constantExtensionAlgebra ka K
    ∃ (E Db : B.HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) (b : ConstantFieldCompositum₃ ka K) (m : ℕ), b ≠ 0 ∧
      B.IsDivOf (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) b Db ∧
      Finsupp.single W 1 - Finsupp.single W' 1 = (n : ℤ) • E + Db ∧ 0 < m ∧
      ∀ f : ℕ, 0 < f → m ∣ f → ∀ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f →
        (b : HE.Cl K) ∈ K1 := by
  letI := constantExtensionAlgebra ka K
  haveI := isAlgClosed_closureConstantSubfield ka K
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP (closureConstantSubfield ka K) p := ⟨fun x => by
    rw [← (closureConstantSubfield ka K).subtype_injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (HE.Cl K) p]⟩
  have hnk : (n : closureConstantSubfield ka K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]; exact hpn
  have hD : B.HDiv.deg (Finsupp.single W (1 : ℤ) - Finsupp.single W' 1) = 0 := by
    change B.degHom _ _ (Finsupp.single W (1 : ℤ) - Finsupp.single W' 1) = 0
    rw [map_sub]
    change B.HDiv.deg _ - B.HDiv.deg _ = 0
    rw [divisor_deg_single_one, divisor_deg_single_one, constExt_place_deg_eq_one ka K hK, constExt_place_deg_eq_one ka K hK]
    simp
  obtain ⟨E, Db, b, hb, hDb, hrel⟩ := exists_eq_zsmul_add_principal_of_deg_eq_zero (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)
    (Or.inr (closureConstantSubfield_isAlgebraicOverFiniteField ka K)) (constantExtension_isFunField ka K hK) n hn hnk _ hD
  obtain ⟨m, hm, hmf⟩ := exists_forall_mem_constantExtension_of_dvd p hp ka K (b : HE.Cl K) b.2
  exact ⟨E, Db, b, m, hb, hDb, hrel, hm, hmf⟩

theorem cFDBigRelSL_holds : SepConstExtPlacesCongrModMultiple := by
  intro p hp ka K _ _ _ _ _ hK M n hn hpn
  letI := constantExtensionAlgebra ka K
  set S : Set (B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :=
    {W | ∃ v ∈ M, W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = v.1} with hSdef
  have hS : S.Finite := by
    have : S = ⋃ v ∈ M, {W : B.HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) |
        W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = v.1} := by
      ext; simp [hSdef]
    rw [this]
    exact M.finite_toSet.biUnion fun v _ => ((PlaceFiberCount.kkMain ka K hK).2 v.1 v.2.2).1
  have hpair := fun W W' => constClosurePlace_pair p hp ka K hK n hn hpn W W'
  choose E Db b m hb hDb hrel hm hmf using hpair
  refine ⟨∏ x ∈ hS.toFinset ×ˢ hS.toFinset, m x.1 x.2,
    Finset.prod_pos (fun x _ => hm x.1 x.2), ?_⟩
  intro f hf hdvd K1 hCE hfd hsep ka1 _ _ _ _ hK1 hcard P P' v v' hv hv' hPv hPv'
  have h1 := constantExtension_le_constantFieldCompositum p hp ka K f hf K1 hCE hsep
  obtain ⟨Pb, hPb⟩ := place_lift_constantFieldCompositum ka K K1 h1 P
  obtain ⟨Pb', hPb'⟩ := place_lift_constantFieldCompositum ka K K1 h1 P'
  have hPv0 : P.1.comap (algebraMap K K1) = v.1 := hPv
  have hPv0' : P'.1.comap (algebraMap K K1) = v'.1 := hPv'
  have hmem : Pb ∈ S := ⟨v, hv, by
    rw [← hPv0, ← hPb]; ext a; exact Iff.rfl⟩
  have hmem' : Pb' ∈ S := ⟨v', hv', by
    rw [← hPv0', ← hPb']; ext a; exact Iff.rfl⟩
  have hmd : m Pb Pb' ∣ f :=
    (Finset.dvd_prod_of_mem (fun x => m x.1 x.2)
      (Finset.mk_mem_product (hS.mem_toFinset.2 hmem) (hS.mem_toFinset.2 hmem'))).trans hdvd
  have hbK1 := hmf Pb Pb' f hf hmd K1 hCE
  set b1 : K1 := ⟨(b Pb Pb' : HE.Cl K), hbK1⟩ with hyp366
  have hιb : (IntermediateField.inclusion h1).toRingHom b1 = b Pb Pb' := rfl
  have hb1 : b1 ≠ 0 := fun h => hb Pb Pb' (by rw [← hιb, h, map_zero])
  exact divisor_relation_descent_constantExtension p hp ka K hK K1 h1 hK1 n P P' Pb Pb' hPb hPb' (E Pb Pb') (Db Pb Pb') b1
    hb1 (by rw [hιb]; exact hDb Pb Pb') (hrel Pb Pb')

theorem cFDBigSL_holds : ExistsLargeSepConstantExtension :=
  cFDBigSL_of cFDBigDegSL_holds sepConstExtExistsDegreeOnePlace_holds cFDBigRelSL_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
