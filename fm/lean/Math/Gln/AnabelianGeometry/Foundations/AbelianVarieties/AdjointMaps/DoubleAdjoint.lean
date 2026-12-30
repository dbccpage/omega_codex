import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.DoubleAdjointStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.OnTorsion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.IntegralMatrices

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.WeilPairingAlternating

theorem returnMapEqPowerMultiple_of (hAdE : AdE) (hS2 : ThetaVarieties.S2) (hTlE : ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) (hRk : ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts)
    (hGv : ThetaVarieties.GenericValuesStatement) (hC0 : ThetaVarieties.C0) : ReturnMapEqPowerMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C C' hMd hMd' T₀ Φ d η i hJd T₀' Φ' d' η' i' hJd' hT₀ hT₀'
    AJ AJ' hAJ hAJ' u₁ v₁ v₂ e hu₁ hv₁ hv₂ hM1 hM2 hK1 hK2
  have htor := adjointMaps_on_torsion hAdE hS2 hp hU C C' hMd hMd' T₀ Φ d η i hJd T₀' Φ' d' η' i' hJd'
    hT₀ hT₀' AJ AJ' hAJ hAJ' u₁ v₁ v₂ e hu₁ hv₁ hM1 hM2 hK1 hK2
  have St' := PadicSections.G.Stability₂.St_of_OK hT₀'
  have hw : v₂ - p ^ e • u₁ ∈ ZarhinThetaJacobians.Hom k T₀ T₀' :=
    sub_mem_hom₂ St' hv₂ (nsmul_mem_hom St' hu₁ (p ^ e))
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
  haveI : Fact l.Prime := ⟨hl⟩
  have hlp : l ≠ p := by omega
  obtain ⟨ζ, hζ⟩ := ZarhinThetaJacobians.exists_isCompatibleRootsOfUnity₂ p l K k Ω hp hU hlp
  obtain ⟨ι, Ψ, hTl⟩ := (hTlE p K k Ω hp hU C.g C'.g T₀ T₀' hT₀ hT₀' l ζ hlp hζ).1
  obtain ⟨ι', Ψ', hTl'⟩ := (hTlE p K k Ω hp hU C'.g C.g T₀' T₀ hT₀' hT₀ l ζ hlp hζ).1
  have hCl := (hC0 p K k Ω hp hU).1
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hMd.1 (k0 K k Ω)).1 hCl.2
  obtain ⟨z, -, hiz⟩ := hAJ P
  have hGc := hJG.1 p K k Ω hp hU C.g T₀ hT₀ C Φ d η i hMd hJd P hP z hiz
  have hMx : ZarhinThetaJacobians.Mx ι ι' (v₂ - p ^ e • u₁) 0 := by
    intro x
    rw [Matrix.zero_mulVec, map_zero]
    obtain ⟨j, hj⟩ := (hTl.2.1 (ι x)).1 ⟨x, rfl⟩
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (ι x)
    have hAm : A ∈ T₀.TorsionPreimageSubgroup (l ^ j) := mem_tn_of_nsmul_cl_eq_zero (l ^ j) A (by rw [← hj]; exact congrArg _ hA)
    have hpl : ¬ p ∣ l ^ j := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
    rw [← hA, AddMonoidHom.sub_apply, sub_eq_zero]
    exact htor (l ^ j) hpl A hAm
  exact sub_eq_zero.1 ((hRk p K k Ω hp hU C.g C'.g T₀ T₀' hT₀ hT₀' l ζ _ _ ι ι' Ψ Ψ' 1 _ _ hlp hGc
    hTl hTl').2.1 _ hw hMx)

end PadicSections.G.Mv
