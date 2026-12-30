import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ValuationSubringChains

namespace PadicSections
namespace K
namespace ChevalleyPlaceExtension

open Set ValuationSubringChainComposite Polynomial

universe u

def Good {K L : Type u} [Field K] [Field L] [Algebra K L] (A : Subalgebra K L) (φ : A →ₐ[K] K)
    (O : ValuationSubring L) : Prop :=
  ∀ a : A, (a : L) ∈ O ∧ O.valuation ((a : L) - algebraMap K L (φ a)) < 1

theorem good_exists {K L : Type u} [Field K] [Field L] [Algebra K L] (A : Subalgebra K L)
    (φ : A →ₐ[K] K) : ∃ O, Good A φ O := by
  let ψ : A.toSubring →+* K :=
    { toFun := fun x => φ ⟨x.1, x.2⟩
      map_one' := φ.map_one
      map_mul' := fun x y => φ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := φ.map_zero
      map_add' := fun x y => φ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  obtain ⟨B, hB1, hB2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ)
    (RingHom.ker_ne_top ψ)
  refine ⟨B, fun a => ⟨hB1 a.2, ?_⟩⟩
  let x : A.toSubring := ⟨(a : L) - algebraMap K L (φ a), A.sub_mem a.2 (A.algebraMap_mem _)⟩
  have hx : x ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    have e : (⟨x.1, x.2⟩ : A) = a - algebraMap K A (φ a) := Subtype.ext rfl
    show φ ⟨x.1, x.2⟩ = 0
    rw [e, map_sub, AlgHom.commutes]
    simp
  exact (ValuationSubring.mem_nonunits_iff B).1 (hB2 ⟨x, hx, rfl⟩)

theorem chevalleyExtensionOfPlaces_holds : ChevalleyExtensionOfPlaces.{u} := by
  intro K L _ _ _ _ A φ
  classical
  obtain ⟨O0, hO0⟩ := good_exists A φ
  let S : Set (Set L) := {s | ∃ O : ValuationSubring L, (O : Set L) = s ∧ Good A φ O}
  obtain ⟨m, -, hm⟩ := zorn_superset_nonempty S (fun c hcS hc hne => by
    have hS' : ∀ s ∈ c, ∃ O : ValuationSubring L, (O : Set L) = s := fun s hs => by
      obtain ⟨O, h, -⟩ := hcS hs
      exact ⟨O, h⟩
    refine ⟨chainInfValuationSubring c hS' hc, ⟨chainInfValuationSubring c hS' hc, rfl, ?_⟩, fun s hs x hx => ?_⟩
    · intro a
      obtain ⟨y, hy⟩ := hne
      obtain ⟨Oy, hOy, hgy⟩ := hcS hy
      constructor
      · rw [mem_chainInfValuationSubring]
        intro s hs
        obtain ⟨Os, rfl, hgs⟩ := hcS hs
        exact (hgs a).1
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
        have := (hgy a).2
        rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this
        rcases this with h | h
        · exact Or.inl h
        · right
          intro h'
          rw [mem_chainInfValuationSubring] at h'
          have h2 := h' y hy
          rw [← hOy] at h2
          exact h h2
    · exact (mem_chainInfValuationSubring c hS' hc x).1 hx s hs) (O0 : Set L) ⟨O0, rfl, hO0⟩
  obtain ⟨O, hOm, hO⟩ := hm.1
  refine ⟨O, hO, ?_⟩
  intro z hz
  by_contra hnot
  have hK : ∀ c : K, algebraMap K L c ∈ O := fun c => by
    have := (hO (algebraMap K A c)).1
    simpa using this
  let ι0 : K →+* O := (algebraMap K L).codRestrict O hK
  let ι : K →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp ι0
  let _ : Algebra K (IsLocalRing.ResidueField O) := ι.toAlgebra
  set zb := IsLocalRing.residue O ⟨z, hz⟩ with hzb
  have h1 : ∀ c : K, zb ≠ ι c := by
    intro c hc
    apply hnot
    refine ⟨c, ?_⟩
    have h3 : IsLocalRing.residue O (⟨z, hz⟩ - ι0 c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hc
    exact (O.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h3)
  have htr : ¬ IsAlgebraic K zb := by
    intro halg
    have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {zb}) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin K {zb})
    have hmem : zb ∈ IntermediateField.adjoin K {zb} := IntermediateField.mem_adjoin_simple_self K zb
    rw [hb, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact h1 c hc.symm
  let Az : Subalgebra K (IsLocalRing.ResidueField O) := Algebra.adjoin K {zb}
  let zz : Az.toSubring := ⟨zb, Algebra.subset_adjoin rfl⟩
  have hI : (Ideal.span {zz} : Ideal Az.toSubring) ≠ ⊤ := by
    intro htop
    have h1mem : (1 : Az.toSubring) ∈ Ideal.span {zz} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1mem
    have hr' : (r : IsLocalRing.ResidueField O) * zb = 1 := congrArg Subtype.val hr
    have hrA : (r : IsLocalRing.ResidueField O) ∈ Algebra.adjoin K {zb} := r.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hrA
    obtain ⟨p, hp⟩ := hrA
    apply htr
    refine ⟨p * X - 1, ?_, ?_⟩
    · intro h
      have := congrArg (fun q => Polynomial.coeff q 0) h
      simp at this
    · have hp' : aeval zb p = r := hp
      rw [map_sub, map_mul, hp', aeval_X, map_one, hr', sub_self]
  obtain ⟨W, hW1, hW2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {zz}) hI
  have hWK : ∀ c : K, ι c ∈ W := fun c => hW1 (Az.algebraMap_mem c)
  have hzW : zb ∈ W.nonunits := hW2 ⟨zz, Ideal.subset_span rfl, rfl⟩
  have hgood : Good A φ (residueCompositeValuationSubring O W) := by
    intro a
    obtain ⟨ha1, ha2⟩ := hO a
    constructor
    · refine ⟨ha1, ?_⟩
      have h3 : IsLocalRing.residue O (⟨a, ha1⟩ - ι0 (φ a)) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 ha2)
      rw [map_sub, sub_eq_zero] at h3
      rw [h3]
      exact hWK _
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha2 ⊢
      rcases ha2 with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => h ((mem_residueCompositeValuationSubring O W _).1 h').1
  have hsub : ((residueCompositeValuationSubring O W : ValuationSubring L) : Set L) ⊆ m := by
    rw [← hOm]
    intro y hy
    exact ((mem_residueCompositeValuationSubring O W y).1 hy).1
  have hmin := hm.2 ⟨residueCompositeValuationSubring O W, rfl, hgood⟩ hsub
  have hz0 : zb ≠ 0 := by
    have := h1 0
    rwa [map_zero] at this
  obtain ⟨hzi, hzr⟩ := res_inv O hz hz0
  have hzm : z⁻¹ ∈ m := by
    rw [← hOm]
    exact hzi
  obtain ⟨h3, h4⟩ := (mem_residueCompositeValuationSubring O W _).1 (hmin hzm)
  have h5 : zb⁻¹ ∈ W := by
    rw [← hzr]
    exact h4
  rcases (ValuationSubring.mem_nonunits_iff_or W).1 hzW with h | h
  · exact hz0 h
  · exact h h5

end ChevalleyPlaceExtension
end K
end PadicSections
