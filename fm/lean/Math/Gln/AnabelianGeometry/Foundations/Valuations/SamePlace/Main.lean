import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.SamePlace.ConjugatePlace
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.AdicProjectionProL
import Gln.AnabelianGeometry.Foundations.Valuations.SamePlace.FixedRatio
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Powers

noncomputable section

namespace PadicSections
namespace G
open HE

theorem associatedPlacesAgree_holds : PadicSections.G.AssociatedPlacesAgree := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hS io ch hKO m t ht htk e1 MD hC hN1 hN2 hComm hN4 hK3
    s ta W W' hSyl hW hW' P Q hPQ hQ0
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨m', hmm', hco⟩ := LevelZeroFixedRatio.exists_level_coeff_mem_levelConstants p l D hS P Q m hPQ
  obtain ⟨-, hDat, hBasic, -, -, -, hC3, -⟩ := hC
  have h01 := hDat.2.1
  obtain ⟨hTG, hCS, -⟩ := h01.isProfinite₂
  obtain ⟨x, hx1, hxI, -, hxla⟩ := hW
  obtain ⟨x', hx'1, hx'I, -, hx'la⟩ := hW'
  obtain ⟨e, he, hxe⟩ := hxla m' 0 hmm'
  obtain ⟨e', he', hxe'⟩ := hx'la m' 0 hmm'
  obtain ⟨-, -, -, -, hpow⟩ := hBasic m' 0 hmm'
  have hA : (ta ^ (e * e'), x ^ (e * e')) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' 0 := by
    have h := hpow _ _ _ _ (ProfiniteInteger.ofNat e') hxe (isProfinitePow_ofNat _ e') (isProfinitePow_ofNat _ e')
    rwa [← pow_mul, ← pow_mul] at h
  have hB : (ta ^ (e * e'), x' ^ (e * e')) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' 0 := by
    have h := hpow _ _ _ _ (ProfiniteInteger.ofNat e) hxe' (isProfinitePow_ofNat _ e) (isProfinitePow_ofNat _ e)
    rwa [← pow_mul, ← pow_mul, mul_comm e' e] at h
  have hgla : ta ^ (e * e') ∈ GLa l D m' 0 :=
    LevelZeroFixedRatio.fst_mem_of_mem_partnerPairLimitSet p D e1 t _ _ (LevelZeroFixedRatio.isClosed_levelSubgroup_zero p l D hS m') hA
  have hgpl : IsProLElement l (ta ^ (e * e')) := PlaceStabilizerPowers.proL_pow hSyl.2.2.1 _
  have hfix : ∀ n : ℕ, ∀ c ∈ kSet (K := K) p, (ta ^ n) c = c := by
    intro n c hc
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, PlaceStabilizerPowers.const_fix p hSyl.2.1 c hc, ih]
  have hgbar : ta ^ (e * e') ∈ barPart (K := K) p (GLa l D m' 0) := ⟨hgla, hfix _⟩
  have := hTG
  have := hCS
  obtain ⟨y1, hy1⟩ := ProfinitePowerExistence.exists_pow (x ^ (e * e')) (ProfiniteLAdicProjector.proj l hl)
  have hga : IsProfinitePow (ta ^ (e * e')) (ProfiniteLAdicProjector.proj l hl) (ta ^ (e * e')) :=
    ProjectionProL.proj_fix l hl _ (fun N hN => hgpl N hN.1)
  have hA1 : (ta ^ (e * e'), y1) ∈ PartnerPairLimitSetOfLevel p l D e1 t m' 0 := hpow _ _ _ _ _ hA hga hy1
  have hy1proL : IsProLElement l y1 := ProjectionProL.adicProjection_isProL l hl _ _ hy1
  obtain ⟨d, -, hd⟩ := hC3 m' 0 hmm' _ hgla (Or.inl ⟨hgpl, hgbar⟩) _ hA _ hA1
  have hypl : IsProLElement l (x ^ (e * e')) := by
    have h := PlaceStabilizerPowers.proL_conj hy1proL d⁻¹
    have e2 : d⁻¹ * (d * x ^ (e * e') * d⁻¹) * d⁻¹⁻¹ = x ^ (e * e') := by group
    rwa [hd, e2] at h
  obtain ⟨c, hc, hcy⟩ := hC3 m' 0 hmm' _ hgla (Or.inl ⟨hgpl, hgbar⟩) _ hA _ hB
  have hy1' : x ^ (e * e') ≠ 1 := fun h => hx1 (h01.noTors x (e * e') (Nat.mul_pos he he') h)
  have hz1 : x' ^ (e * e') ≠ 1 := by
    rw [hcy]
    intro h
    apply hy1'
    have e3 : c⁻¹ * (c * x ^ (e * e') * c⁻¹) * c = x ^ (e * e') := by group
    rw [← e3, h]
    group
  have hzpl : IsProLElement l (x' ^ (e * e')) := by rw [hcy]; exact PlaceStabilizerPowers.proL_conj hypl c
  have hWt := PlaceStabilizerPowers.ne_top_of_inert hx1 hxI
  have hW't := PlaceStabilizerPowers.ne_top_of_inert hx'1 hx'I
  have hk1 : ∀ a, (x' ^ (e * e')) a ∈ W' ↔ a ∈ W' := PlaceStabilizerPowers.keeps_pow hx'I.1 _
  have hk2 : ∀ a, (x' ^ (e * e')) a ∈ PlaceStabilizerPowers.mv c W ↔ a ∈ PlaceStabilizerPowers.mv c W := by
    rw [hcy]; exact PlaceStabilizerPowers.keeps_conj (PlaceStabilizerPowers.keeps_pow hxI.1 _) c
  have hEq : W' = PlaceStabilizerPowers.mv c W :=
    hN2 l hl (Ne.symm hpl) _ hz1 hzpl W' _ hW't (PlaceStabilizerPowers.mv_ne_top hWt c) hk1 hk2
  have hci : c⁻¹ ∈ LevelConstantsFixingSubgroup p l D e1 m' 0 := inv_mem hc
  rw [hEq, PlaceStabilizerPowers.mem_mv, LevelZeroFixedRatio.fix_ratio p l D e1 m' 0 c⁻¹ hci P Q hco]

end G
end PadicSections
