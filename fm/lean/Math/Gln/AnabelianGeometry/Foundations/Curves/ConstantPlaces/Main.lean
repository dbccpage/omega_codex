import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.TorsionClassesDescend
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

theorem con2_holds : ConstantPlacesFixed := by
  intro k K _ _ _ _ hK Q s hT Om _ _ _ _ _ F _ _ _ act eta xP cP hSD
  obtain ⟨hB, hK', hOm, -, heta, hxP, hcP⟩ := hSD
  have hF := isFunField_of_isBaseChangeFunctionField hB
  obtain ⟨ξ, hξ⟩ := exists_ringHom_eq_algebraMap_symm_pow (Om := Om) hT
  have hxPW : ∀ a : K, xP.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1 :=
    fun a => by rw [hξ]; exact hxP a
  refine ⟨hF, constantPlace_injective cP hcP, fun σ P => push_constantPlace hB (act σ) (hK' σ) cP hcP P,
    fun σ => ⟨push_act_eq_of_valuation_sub_lt_one hB act hK' hOm (algebraMap K Om) (fun σ a => σ.commutes a) eta heta σ,
      push_act_eq_of_valuation_sub_lt_one hB act hK' hOm ξ (fun σ a => by rw [hξ]; exact σ.commutes _) xP hxPW σ⟩,
    ?_, fun P => ⟨?_, ?_⟩, fun f D hf hD => isDivOf_algebraMap_conDiv hB cP hcP hf hD,
    fun f D z h => divisor_eval_algebraMap_conDiv hB cP hcP h, mem_principal_of_conDiv_mem_principal hB cP hcP,
    fun n _ hn0 y hy => exists_conDiv_mk_eq_of_torsion hB cP hcP n hn0 y hy⟩
  · intro h
    obtain ⟨a, ha⟩ := frobenius_exists_symm_pow_ne_self hK hT
    apply ha
    have h1 := embedding_eq_of_valuation_sub_lt_one eta (algebraMap K Om) ξ heta (by rw [h]; exact hxPW) a
    rw [hξ] at h1
    exact ((algebraMap K Om).injective h1).symm
  · intro h
    exact comap_ne_place_of_valuation_sub_lt_one eta (algebraMap K Om) heta P (by rw [h]; exact hcP P)
  · intro h
    exact comap_ne_place_of_valuation_sub_lt_one xP ξ hxPW P (by rw [h]; exact hcP P)

theorem con_holds_of_div (hDiv : Pic0DivisiblePrimeToChar.{0}) : ConstantsStatement := by
  intro k K _ _ _ _ hK Q s hT Om _ _ _ _ _ F _ _ _ act eta xP cP hSD
  have hB := hSD.1
  have : IsAlgClosed Om := hB.2.2.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    con2_holds k K hK Q s hT Om F act eta xP cP hSD
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun n hn hn0 => ⟨h10 n hn hn0, ?_⟩⟩
  have hn1 : (n : Om) ≠ 0 := by
    rw [← map_natCast (algebraMap k Om)]; exact (map_ne_zero _).2 hn0
  exact hDiv Om F h1 n hn hn1

end FrobeniusTraceConstantExtension
end G
end PadicSections
