import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.FinitelyGeneratedSubfield
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.GeometricGroup

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isSeparable_of_pow_pow_eq_self {E : Type} [Field E] (p : ℕ) [CharP E p] (x : HE.Cl E) (n : ℕ)
    (hn : 1 ≤ n) (hx : x ^ (p ^ n) = x) : IsSeparable E x := by
  have hsep := galois_poly_separable (K := E) p (p ^ n) (dvd_pow_self p (by omega))
  apply hsep.of_dvd
  apply minpoly.dvd
  simp [hx]

theorem mem_geometricGroup_of_inf_separableClosure {E : Type} [Field E] (L0 : Subfield (HE.Cl E)) (g : HE.GK E)
    (hg : g ∈ GeometricGroupOfSubfield (L0 ⊓ (separableClosure E (HE.Cl E)).toSubfield)) : g ∈ GeometricGroupOfSubfield L0 := by
  intro w hw
  let Es := separableClosure E (HE.Cl E)
  let q := ringExpChar E
  have hq : ExpChar (HE.Cl E) q := expChar_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective q
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Es q w
  have hy' : ((y : Es) : HE.Cl E) = w ^ q ^ n := hy
  have hmem : w ^ q ^ n ∈ L0 ⊓ Es.toSubfield := by
    refine ⟨L0.pow_mem hw _, ?_⟩
    rw [← hy']
    exact y.2
  have h1 : g (w ^ q ^ n) = w ^ q ^ n := hg _ hmem
  rw [map_pow] at h1
  exact iterateFrobenius_inj (HE.Cl E) q n h1

theorem normalizerStableFieldExists_holds : NormalizerStableFieldExists := by
  intro p ka E _ _ _ hS x hx N hN
  obtain ⟨L0, hL0, hK0, ⟨T, hTf, hT⟩, hgeo0⟩ := geo_holds p ka E hS x hx N hN
  have : CharP ka p := hS.2.2.1
  have : CharP E p := charP_of_injective_algebraMap (algebraMap ka E).injective p
  let Es := separableClosure E (HE.Cl E)
  let L : Subfield (HE.Cl E) := L0 ⊓ Es.toSubfield
  have hkbEs : ClosureConstantField (K := E) p ≤ Es.toSubfield := by
    unfold ClosureConstantField
    rw [Subfield.closure_le]
    intro z hz
    obtain ⟨n, hn, hzn⟩ := hz
    exact isSeparable_of_pow_pow_eq_self p z n hn hzn
  have hkbL : ClosureConstantField (K := E) p ≤ L := le_inf hL0 hkbEs
  have hEL : ∀ a : E, algebraMap E (HE.Cl E) a ∈ L := fun a => ⟨hK0 a, Es.algebraMap_mem a⟩
  have hGeo : ∀ g : HE.GK E, g ∈ GeometricGroupOfSubfield L ↔ g ∈ GeometricGroupOfSubfield L0 := by
    intro g
    constructor
    · exact mem_geometricGroup_of_inf_separableClosure L0 g
    · intro hg w hw
      exact hg w hw.1
  have hfwd : ∀ s : HE.GK E, (∀ h : HE.GK E, h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x) →
      ∀ z : HE.Cl E, z ∈ L → s z ∈ L := by
    intro s hs z hz
    have hsep : s z ∈ Es := (map_mem_separableClosure_iff (s : HE.Cl E →ₐ[E] HE.Cl E)).mpr hz.2
    refine ⟨?_, hsep⟩
    apply mem_of_isSeparable_of_geometricGroup_fixed_via_galois L0 hK0 (s z) hsep
    intro g hg
    have hgH := (hgeo0 g).mpr hg
    have h1 : s⁻¹ * g * s ∈ GeometricSpanWith p N x := (hs _).mpr (by simpa [mul_assoc] using hgH)
    have h2 := (hgeo0 _).mp h1 z hz.1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
    have h3 := congrArg s h2
    rw [show s (s⁻¹ (g (s z))) = g (s z) from s.apply_symm_apply _] at h3
    exact h3
  refine ⟨L, hkbL, hEL, exists_finite_eq_subfield_closure (ClosureConstantField (K := E) p) T hTf L L0 hT inf_le_left hkbL hEL,
    fun g => ((hGeo g).trans (hgeo0 g).symm).symm, ?_⟩
  intro s hs z
  have hs' : ∀ h : HE.GK E, h ∈ GeometricSpanWith p N x ↔ s⁻¹ * h * s⁻¹⁻¹ ∈ GeometricSpanWith p N x := by
    intro h
    rw [inv_inv]
    constructor
    · intro hh
      apply (hs _).mpr
      simpa [mul_assoc] using hh
    · intro hh
      have := (hs _).mp hh
      simpa [mul_assoc] using this
  constructor
  · intro h
    have := hfwd s⁻¹ hs' (s z) h
    rwa [show s⁻¹ (s z) = z from s.symm_apply_apply z] at this
  · exact hfwd s hs z

end G
end PadicSections

end
