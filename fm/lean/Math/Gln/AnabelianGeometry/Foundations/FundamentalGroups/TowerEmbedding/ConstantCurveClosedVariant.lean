import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.IntegrallyClosedFromResidue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ConstantCurveClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem mem_range_algebraMap_of_isIntegral_baseChange (hSet : RankOneOverPlace) (hC : ConstantReductionRankOne) {k L A F : Type} [Field k]
    [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F]
    [Algebra A F] [Algebra L F] (hB : IsBaseChangeFunctionField k L A F) (x : F) (hx : IsIntegral L x) :
    x ∈ Set.range (algebraMap L F) := by
  obtain ⟨hk, hL, hA, hAlg, hagree, hdisj, hgen⟩ := hB
  have : IsAlgClosed k := hk
  obtain ⟨x0, htr, -⟩ := hL.2.1
  set a := algebraMap L A x0 with ha
  have hatr : Transcendental k a :=
    (transcendental_algebraMap_iff (algebraMap L A).injective).2 htr
  have ha0 : a ≠ 0 := fun h => hatr (by rw [h]; exact isAlgebraic_zero)
  let R : Subring A := (Algebra.adjoin k {a}).toSubring
  let xR : R := ⟨a, Algebra.subset_adjoin rfl⟩
  have hI : Ideal.span {xR} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact mul_ne_one_of_transcendental hatr y y.2 (congrArg Subtype.val hy)
  obtain ⟨O, hRO, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {xR}) hI
  have haO : a ∈ O.nonunits := hnon ⟨xR, Ideal.subset_span rfl, rfl⟩
  have hkO : ∀ c : k, algebraMap k A c ∈ O := fun c => hRO (Subalgebra.algebraMap_mem _ c)
  have hOtop : O ≠ ⊤ := by
    rintro rfl; exact inv_not_mem_of_mem_nonunits _ ha0 haO trivial
  let z : HPlace k L := ⟨O.comap (algebraMap L A), fun c => by
      show algebraMap L A (algebraMap k L c) ∈ O
      rw [← IsScalarTower.algebraMap_apply]; exact hkO c, fun h => by
      have h1 : x0⁻¹ ∈ O.comap (algebraMap L A) := h ▸ trivial
      rw [ValuationSubring.mem_comap, map_inv₀] at h1
      exact inv_not_mem_of_mem_nonunits _ ha0 haO h1⟩
  obtain ⟨hOset, -, hsurj⟩ := hSet k L A hk hL hA hAlg O z rfl
  let ψ : k →+* O := (algebraMap k A).codRestrict O.toSubring hkO
  let φ : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp ψ
  have hφs : Function.Surjective φ := by
    intro b
    obtain ⟨c, h, hc⟩ := hsurj b
    exact ⟨c, hc⟩
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hφs⟩
  let _ : Algebra (IsLocalRing.ResidueField O) L := ((algebraMap k L).comp e.symm.toRingHom).toAlgebra
  have hcomp : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k L c := by
    intro c h
    show algebraMap k L (e.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    congr 1
    exact e.symm_apply_eq.2 rfl
  obtain ⟨G, hres, -⟩ := hC k A O hOset hkO hsurj L hcomp hL F hagree hdisj hgen
  exact mem_range_of_isIntegral_of_residue G.A G.res hres x hx

end G
end PadicSections
