import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.SeparatingFunction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount

noncomputable section

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_prin_of_genus_zero_of_deg_zero [IsAlgClosed k] (hF : IsFunField k F) (hg : IsGenus k F 0) {E : HDiv k F}
    (hE : HDiv.deg E = 0) : E ∈ Prin k F := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := CBaseT_base k F hF
  have hDP := principal_degree_zero_of_riemannRoch CBaseT_base PadicSections.K.riemannRoch_by_repartitions k F hF
  have hg' : IsGenus k F ((0 : ℕ) : ℤ) := by simpa using hg
  have h1 := DivisorDegreeSum.finrank_riemannRochSpace_of_lt_deg hF 0 hg' (E := E) (by rw [hE]; norm_num)
  rw [hE] at h1
  have hne : LSp E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨P, hP⟩ := hdiv f h0
  have hle := le_of_InL hu hP (inL_of_mem_LSp₂ hf)
  have h2 : HDiv.deg (P + E) = 0 := by
    rw [DivisorDegreeSum.deg_add, hDP P ⟨f, h0, hP⟩, hE]; simp
  have h3 : P + E = 0 := by
    have hs : ∑ W ∈ (P + E).support, (P + E) W = 0 := by
      have := h2
      unfold HDiv.deg Finsupp.sum at this
      simpa [hdeg] using this
    ext V
    by_contra hV
    have hVm : V ∈ (P + E).support := Finsupp.mem_support_iff.2 hV
    exact hV ((Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hle W)).1 hs V hVm)
  refine ⟨f⁻¹, inv_ne_zero h0, ?_⟩
  have hE' : -P = E := by
    rw [eq_neg_of_add_eq_zero_right h3]
  rw [← hE']
  exact PadicSections.K.HyperellipticPrincipalDivisors.div_inv hP

theorem mem_pow_of_mem_divisibleDivisorUnits_genus_zero [IsAlgClosed k] (hF : IsFunField k F) (hg : IsGenus k F 0) {n : ℕ} (hn : 0 < n)
    (f : Fˣ) (hf : f ∈ divisibleDivisorUnits k F n) : f ∈ twPow F n := by
  have hdeg := principal_degree_zero_of_riemannRoch CBaseT_base PadicSections.K.riemannRoch_by_repartitions k F hF
  have hker := rootDivisorClassHom_ker CBaseT_base hF hdeg hn
  have hmem : (⟨f, hf⟩ : divisibleDivisorUnits k F n) ∈ (rootDivisorClassHom (l := n) (CBaseT_base k F hF).2.1 hdeg hn).ker := by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show rootDivisorClass hdeg hn ⟨f, hf⟩ = 0
    unfold rootDivisorClass
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact mem_prin_of_genus_zero_of_deg_zero hF hg (mem_degreeZero_of_isDivOf_nsmul hdeg hn (f : Fˣ).ne_zero (rootDivisor_spec ⟨f, hf⟩))
  rw [hker, Subgroup.mem_subgroupOf] at hmem
  exact hmem

end G
end PadicSections

end
