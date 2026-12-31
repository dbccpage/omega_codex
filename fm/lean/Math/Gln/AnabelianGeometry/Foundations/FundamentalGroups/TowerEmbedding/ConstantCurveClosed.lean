import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.IntegrallyClosedFromResidue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem inv_not_mem_of_mem_nonunits {A : Type} [Field A] (O : ValuationSubring A) {a : A} (ha : a ≠ 0)
    (h : a ∈ O.nonunits) : a⁻¹ ∉ O := by
  intro hi
  rw [ValuationSubring.mem_nonunits_iff] at h
  have h1 := (O.valuation_le_one_iff a⁻¹).2 hi
  have h2 : O.valuation (a * a⁻¹) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [mul_inv_cancel₀ ha, map_one] at h2
  exact lt_irrefl _ h2

theorem mul_ne_one_of_transcendental {k A : Type} [Field k] [Field A] [Algebra k A] {a : A}
    (ha : Transcendental k a) (y : A) (hy : y ∈ Algebra.adjoin k {a}) : a * y ≠ 1 := by
  intro h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  apply ha
  refine ⟨X * p - 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => q.coeff 0) h0
    simp at this
  · simp only [map_sub, map_mul, aeval_X, map_one]
    rw [sub_eq_zero]; exact h

theorem mem_range_of_isIntegral_baseChange (hSet : RankOneOverPlace) (hC : ConstantCurveGaussReduction) {k L A F : Type} [Field k]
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
  obtain ⟨-, -, hsurj⟩ := hSet k L A hk hL hA hAlg O z rfl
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
  obtain ⟨G, hres, -⟩ := hC k A O hA hOtop hkO hsurj L hcomp hL F hagree hdisj hgen
  exact mem_range_of_isIntegral_of_residue G.A G.res hres x hx

end G
end PadicSections
