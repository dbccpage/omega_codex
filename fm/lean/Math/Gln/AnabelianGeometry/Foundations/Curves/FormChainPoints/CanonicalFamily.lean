import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.CanonicalDivisorClass
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.CanonicalDivisor
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Data
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

noncomputable section

open Classical

namespace PadicSections.G.CanonicalFamilyReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements PadicSections.G.PDivisionStatements PadicSections.G.CanonicalDivisorPoints

theorem halfCanonicalMultipleDivisorExists_reduction (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hDe : DerivationStatement) (hRs : ResidueStatement) : HalfCanonicalMultipleDivisorExists := by
  intro p k Ω _ _ _ hp hU C hC hg
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP k p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU C hC
  have hK : B.HDiv.deg Δ.K₀ = 2 * (C.g : ℤ) - 2 := (hRs p k k Ω hp hU C hC Δ).2.1
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have hlp : l ≠ p := by omega
  have hPH : PicHyp Ω C.F :=
    ((PadicSections.G.PicardTorsionClosedField.picAll PadicSections.G.PicardCountableClosedField.picAny) Ω C.F p l (C.g : ℤ) inferInstance hp
      inferInstance hl hlp hC.1 hC.2.1).1
  set Z : C.Dv := (C.g : ℤ) • Δ.K₀ - (2 * (C.g : ℤ) - 2) • C.nInf (C.g : ℤ) with hZ
  have hZ0 : Z ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F Z = 0
    rw [hZ, map_sub, map_zsmul, map_zsmul]
    show (C.g : ℤ) • B.HDiv.deg Δ.K₀ - (2 * (C.g : ℤ) - 2) • (C.nInf (C.g : ℤ)).deg = 0
    rw [hK, deg_nInf C hC.1, smul_eq_mul, smul_eq_mul]
    ring
  have hN : 1 ≤ 2 * C.g - 2 := by omega
  obtain ⟨y, hy⟩ := hPH.div (2 * C.g - 2) hN (QuotientAddGroup.mk (⟨Z, hZ0⟩ : B.DegreeZeroDivisors Ω C.F))
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  have hYZ : -((2 * C.g - 2) • (Y : C.Dv)) + Z ∈ B.Prin Ω C.F := by
    have := AddSubgroup.mem_addSubgroupOf.1 hy
    simpa using this
  set c₁ : C.Dv := (Y : C.Dv) + C.nInf (C.g : ℤ) with hc₁
  have hcast : ((2 * C.g - 2 : ℕ) : ℤ) = 2 * (C.g : ℤ) - 2 := by omega
  have hcan₁ : (2 * (C.g : ℤ) - 2) • c₁ - (C.g : ℤ) • Δ.K₀ ∈ B.Prin Ω C.F := by
    have := neg_mem hYZ
    rw [← natCast_zsmul, hcast] at this
    rw [hZ] at this
    rw [hc₁]
    convert this using 1
    rw [smul_add]
    abel
  have hdeg₁ : c₁.deg = (C.g : ℤ) := by
    show B.degHom Ω C.F ((Y : C.Dv) + C.nInf (C.g : ℤ)) = _
    rw [map_add]
    show B.HDiv.deg (Y : C.Dv) + (C.nInf (C.g : ℤ)).deg = _
    have hY0 : B.HDiv.deg (Y : C.Dv) = 0 := Y.2
    rw [hY0, deg_nInf C hC.1, zero_add]
  have hCl := Lemmas₃.cl0_holds p k Ω hU
  obtain ⟨s, hs1, hs2⟩ := hSp0 Ω (k0 k k Ω).toSubfield.toSubring (k0 k k Ω).toSubfield
    (k0 k k Ω).toSubfield.toSubring.subtype hCl.1 (fun a => a.2)
  have hsOv : s.IsSpecializationOver (k0 k k Ω) := fun c hc => hs1 ⟨c, hc⟩
  obtain ⟨u, rd, rp, hRj⟩ := hJR p k k Ω hp hU C hC s hsOv
  have hpt : ∀ V, C.IsRationalPointOver (k0 k k Ω) (rp V) := fun V =>
    (hJ8 p k k Ω hp hU C hC s u rd rp hsOv hRj).2.2 (k0 k k Ω) V hCl hs2
  have hprin := (hJ8L p k k Ω hp hU C hC s u rd rp hsOv hRj).1
  have hK0 : Finsupp.mapDomain rp Δ.K₀ = Δ.K₀ := canonicalDivisorReductionStable_holds p k k Ω hp hU C hC Δ s u rd rp hsOv hRj
  let φ : C.Dv →+ C.Dv := Finsupp.mapDomain.addMonoidHom rp
  refine ⟨φ c₁, fun V hV => ?_, ?_, ⟨Δ, ?_⟩⟩
  · have hV' := Finsupp.mapDomain_support hV
    rw [Finset.mem_image] at hV'
    obtain ⟨V₀, -, rfl⟩ := hV'
    exact hpt V₀
  · show B.HDiv.deg (Finsupp.mapDomain rp c₁) = _
    rw [PadicSections.G.JacobianThetaData.deg_map C hC.1 rp c₁, ← hdeg₁]
  · have := hprin _ hcan₁
    have e : Finsupp.mapDomain rp ((2 * (C.g : ℤ) - 2) • c₁ - (C.g : ℤ) • Δ.K₀) =
        φ ((2 * (C.g : ℤ) - 2) • c₁ - (C.g : ℤ) • Δ.K₀) := rfl
    rw [e, map_sub, map_zsmul, map_zsmul] at this
    have e2 : φ Δ.K₀ = Δ.K₀ := hK0
    rwa [e2] at this

end PadicSections.G.CanonicalFamilyReduction
