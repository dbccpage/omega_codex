import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Coprimality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rc2Fac_holds : Rc2Fac := by
  classical
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hko m t ht htk e1 he1 m' b hmm' hb P₀ Bp hmon
    hco hsep hroot
  haveI : CharP D.Om p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (datum_natCast_char_eq_zero (ka := ka) D hR)
  set L := HE.LevelCompositumField l D m' b with hLdef
  have htL : t ∈ L := by
    have h1 : t ∈ D.Omm m' := hR.2.1.2.1 hmm' ht
    have h2 : D.Omm m' ≤ L := by rw [hLdef]; unfold HE.LevelCompositumField; exact le_sup_left
    exact h2 h1
  have hkP : ∀ n i, (P₀.coeff n).coeff i ∈ HE.algebraicConstants p D := fun n i => (hco n i).1.2
  have hkB : ∀ n i, (Bp.coeff n).coeff i ∈ HE.algebraicConstants p D := fun n i => (hco n i).2.2
  have hcoL : ∀ P : Polynomial (Polynomial D.Om), (∀ n i, (P.coeff n).coeff i ∈ L) →
      ∀ n, (specializeCoeffsAt t P).coeff n ∈ L := by
    intro P hP n
    rw [specializeCoeffsAt, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
    exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hP n i) (Subfield.pow_mem _ htL _)
  have hlift : ∀ P : Polynomial (Polynomial D.Om), (∀ n i, (P.coeff n).coeff i ∈ L) →
      ∃ Q : Polynomial L, Q.map L.subtype = specializeCoeffsAt t P := fun P hP =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoL P hP n⟩, rfl⟩)
  obtain ⟨Q, hQ⟩ := hlift P₀ fun n i => (hco n i).1.1
  obtain ⟨B', hB⟩ := hlift Bp fun n i => (hco n i).2.1
  have hsepT : (specializeCoeffsAt t P₀).Separable :=
    rc1Sep_holds p K D inferInstance e1 he1 t htk P₀ hmon hkP hsep
  have hQm : Q.Monic := monic_of_injective L.subtype.injective (by rw [hQ]; exact hmon.map _)
  have hQs : Q.Separable := (separable_map L.subtype).1 (by rw [hQ]; exact hsepT)
  have hcop : IsCoprime (specializeCoeffsAt t P₀) (specializeCoeffsAt t Bp) :=
    isCoprime_specializeCoeffsAt_of_no_common_root p D e1 he1 t htk P₀ Bp hmon hkP hkB hroot
  have hQB : IsCoprime Q B' := (isCoprime_map L.subtype).1 (by rw [hQ, hB]; exact hcop)
  obtain ⟨fl, hfl, hprod⟩ := resultantSpecialization_factor Q hQm
  have hdvd : ∀ j : Fin fl.length, fl[j.1] ∣ Q := fun j => hprod ▸ List.dvd_prod (List.getElem_mem _)
  refine ⟨hsepT, fl.length, fun j => (fl[j.1]).map L.subtype, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨fl[j.1], (hfl _ (List.getElem_mem _)).1, (hfl _ (List.getElem_mem _)).2,
      hQs.of_dvd (hdvd j), rfl⟩
  · rw [← Polynomial.map_prod, Fin.prod_univ_getElem, hprod, hQ]
  · intro j
    refine ⟨B', hB.symm, fun P' hP' => ?_⟩
    have h1 : fl[j.1] = P' := map_injective _ L.subtype.injective hP'
    subst h1
    exact hQB.of_isCoprime_of_dvd_left (hdvd j)
  · intro j
    rw [natDegree_map]
    calc (fl[j.1]).natDegree ≤ Q.natDegree := natDegree_le_of_dvd (hdvd j) hQm.ne_zero
      _ = (specializeCoeffsAt t P₀).natDegree := by rw [← hQ, natDegree_map]
      _ = P₀.natDegree := hmon.natDegree_map _

end G
end PadicSections
