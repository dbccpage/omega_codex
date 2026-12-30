import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerEquivariance.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerEquivariance.RationalFunctions

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {p l : ℕ} {D : HE.Datum K} {io : D.Om → HE.Cl K}

theorem closure_aut_inv_apply_apply (t : HE.GK K) (z : HE.Cl K) : t⁻¹ (t z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem closure_aut_apply_inv_apply (t : HE.GK K) (z : HE.Cl K) : t (t⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem galois_apply_mem_constants (d : KummerDatumOverConstants p l D io) (t : HE.GK K) (z : HE.Cl K) (hz : z ∈ d.k) :
    t z ∈ d.k := by
  rw [d.k_eq] at hz ⊢
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [← map_pow, h]⟩

def galoisConstantsEquiv (d : KummerDatumOverConstants p l D io) (t : HE.GK K) : d.k ≃+* d.k where
  toFun z := ⟨t z, galois_apply_mem_constants d t z z.2⟩
  invFun z := ⟨t⁻¹ z, galois_apply_mem_constants d t⁻¹ z z.2⟩
  left_inv z := Subtype.ext (closure_aut_inv_apply_apply t z)
  right_inv z := Subtype.ext (closure_aut_apply_inv_apply t z)
  map_mul' a b := Subtype.ext (map_mul t (a : HE.Cl K) b)
  map_add' a b := Subtype.ext (map_add t (a : HE.Cl K) b)

def galoisBaseConstantsHom (d : KummerDatumOverConstants p l D io) (t : HE.GK K) : d.k0 →+* d.k0 where
  toFun c := ⟨t • (c : D.Om), smul_mem_k0 d t _ c.2⟩
  map_one' := Subtype.ext (smul_one t)
  map_mul' a b := Subtype.ext (smul_mul' t (a : D.Om) b)
  map_zero' := Subtype.ext (smul_zero t)
  map_add' a b := Subtype.ext (smul_add t (a : D.Om) b)

def kummerCompatible (d : KummerDatumOverConstants p l D io) (φ : Multiplicative d.DD →* Multiplicative d.DD)
    (u : D.Om) (y : HE.Cl K) (si : d.k ≃+* d.k) : Prop :=
  y ∉ d.k ∧ ∀ (h : RatFunc d.k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ),
    (x : D.Om) = RatFunc.eval d.k0.subtype u h →
    (y' : HE.Cl K) = RatFunc.eval (d.k.subtype.comp ((si : d.k →+* d.k).comp d.io')) y h →
    φ (d.ka x) = d.br y'

theorem kummerCompatible_iff (d : KummerDatumOverConstants p l D io) (φ : Multiplicative d.DD →* Multiplicative d.DD)
    (u : D.Om) (y : HE.Cl K) (si : d.k ≃+* d.k) :
    (d.toFree (φ.comp d.ka)).HasTwistedCharacterValue u y si ↔ kummerCompatible d φ u y si := Iff.rfl

theorem notMem_k0_of_kummerCompatible (d : KummerDatumOverConstants p l D io) (φ : Multiplicative d.DD →* Multiplicative d.DD)
    (u : D.Om) (y : HE.Cl K) (si : d.k ≃+* d.k)
    (hG : kummerCompatible d φ u y si) (a : d.k0) (hv : u + a ≠ 0) : u ∉ d.k0 := by
  intro hu
  obtain ⟨hyk, hG⟩ := hG
  set c : d.k0 →+* d.k := (si : d.k →+* d.k).comp d.io'
  have hy0 : y + ((c a : d.k) : HE.Cl K) ≠ 0 := by
    intro h0
    apply hyk
    have : y = -((c a : d.k) : HE.Cl K) := eq_neg_of_add_eq_zero_left h0
    rw [this]
    exact d.k.neg_mem (c a).2
  have key := hG (algebraMap (d.k0)[X] (RatFunc d.k0) (X + C a)) (Units.mk0 _ hv) (Units.mk0 _ hy0)
    (by rw [RatFunc.eval_algebraMap]; simp) (by rw [RatFunc.eval_algebraMap]; simp [c])
  have hka : d.ka (Units.mk0 _ hv) = 1 :=
    d.kummerMap_const _ ((d.k0_eq _).mp (d.k0.add_mem hu a.2))
  have hbr : d.br (Units.mk0 _ hy0) = 1 := by
    rw [← key, hka, map_one]
  have hmem := (d.kernelCondition _).mp hbr
  apply hyk
  have : y = (y + ((c a : d.k) : HE.Cl K)) - ((c a : d.k) : HE.Cl K) := by ring
  rw [this]
  exact d.k.sub_mem hmem (c a).2


theorem kummerCompatible_smul (d : KummerDatumOverConstants p l D io) (hio : HE.IsEquivariantConstantEmbedding p D io)
    (φ : Multiplicative d.DD →* Multiplicative d.DD) (hφs : ∀ s x, φ (d.sDD s x) = d.sDD s (φ x))
    (s : HE.GK K) (u : D.Om) (y : HE.Cl K) (si : d.k ≃+* d.k) (hG : kummerCompatible d φ u y si) :
    ∃ si' : d.k ≃+* d.k, kummerCompatible d φ (s • u) (s y) si' := by
  have hu0 : u ∉ d.k0 := by
    by_cases h0 : u = 0
    · exact notMem_k0_of_kummerCompatible d φ u y si hG 1 (by rw [h0]; simp)
    · exact notMem_k0_of_kummerCompatible d φ u y si hG 0 (by simpa using h0)
  obtain ⟨hyk, hG⟩ := hG
  have hsu0 : s • u ∉ d.k0 := fun h => hu0 (by simpa using smul_mem_k0 d s⁻¹ _ h)
  have hsyk : s y ∉ d.k := fun h => hyk (by simpa [closure_aut_inv_apply_apply] using galois_apply_mem_constants d s⁻¹ _ h)
  set sk := galoisConstantsEquiv d s with hsk
  set c : d.k0 →+* d.k := (si : d.k →+* d.k).comp d.io' with hc
  set si' : d.k ≃+* d.k := (sk.symm.trans si).trans sk with hsi'
  set c' : d.k0 →+* d.k := (si' : d.k →+* d.k).comp d.io' with hc'
  refine ⟨si', hsyk, ?_⟩
  intro h x y' hx hy'
  have tr0 : ∀ a : D.Om, a ∉ d.k0 → ∀ Q : (d.k0)[X], Q ≠ 0 → Q.eval₂ d.k0.subtype a ≠ 0 := by
    intro a ha Q hQ
    have := eval_ne_zero_of_notMem_integrally_closed d.k0 d.k0_closed (RingHom.id d.k0) a ha Q hQ
    rwa [RingHom.comp_id] at this
  obtain ⟨Φu, hΦu, hΦu'⟩ := exists_ringHom_eq_ratFunc_eval d.k0.subtype u (tr0 u hu0)
  obtain ⟨Φsu, hΦsu, hΦsu'⟩ := exists_ringHom_eq_ratFunc_eval d.k0.subtype (s • u) (tr0 _ hsu0)
  obtain ⟨Φy, hΦy, hΦy'⟩ := exists_ringHom_eq_ratFunc_eval (d.k.subtype.comp c) y
    (eval_ne_zero_of_notMem_integrally_closed d.k d.k_closed c y hyk)
  obtain ⟨Φsy, hΦsy, hΦsy'⟩ := exists_ringHom_eq_ratFunc_eval (d.k.subtype.comp c') (s y)
    (eval_ne_zero_of_notMem_integrally_closed d.k d.k_closed c' _ hsyk)
  obtain ⟨Ψ, hΨ⟩ := exists_ratFunc_ringHom_extending_map (galoisBaseConstantsHom d s⁻¹)
  set sO : D.Om →+* D.Om := MulSemiringAction.toRingHom (HE.GK K) D.Om s⁻¹ with hsO
  set sC : HE.Cl K →+* HE.Cl K := (s⁻¹ : HE.GK K).toAlgHom.toRingHom with hsC
  have e1 : Φu.comp Ψ = sO.comp Φsu := by
    apply ratFunc_ringHom_ext_polynomial
    intro P
    simp only [RingHom.comp_apply]
    rw [hΨ, hΦu', hΦsu', Polynomial.eval₂_map, Polynomial.hom_eval₂]
    have h1 : sO (s • u) = u := inv_smul_smul s u
    have h2 : d.k0.subtype.comp (galoisBaseConstantsHom d s⁻¹) = sO.comp d.k0.subtype :=
      RingHom.ext fun _ => rfl
    rw [h1, h2]
  have e2 : Φy.comp Ψ = sC.comp Φsy := by
    apply ratFunc_ringHom_ext_polynomial
    intro P
    simp only [RingHom.comp_apply]
    rw [hΨ, hΦy', hΦsy', Polynomial.eval₂_map, Polynomial.hom_eval₂]
    have h1 : sC (s y) = y := closure_aut_inv_apply_apply s y
    have h2 : (d.k.subtype.comp c).comp (galoisBaseConstantsHom d s⁻¹) = sC.comp (d.k.subtype.comp c') := by
      refine RingHom.ext fun z => ?_
      have h3 : sk.symm (d.io' z) = d.io' (galoisBaseConstantsHom d s⁻¹ z) := by
        apply Subtype.ext
        show s⁻¹ ((d.io' z : d.k) : HE.Cl K) = ((d.io' (galoisBaseConstantsHom d s⁻¹ z)) : HE.Cl K)
        rw [d.io'_eq, d.io'_eq]
        exact (hio.2.2.2.2 s⁻¹ z ((d.k0_eq _).mp z.2)).symm
      show ((si (d.io' (galoisBaseConstantsHom d s⁻¹ z)) : d.k) : HE.Cl K) =
        s⁻¹ (((sk (si (sk.symm (d.io' z)))) : d.k) : HE.Cl K)
      rw [h3]
      exact (closure_aut_inv_apply_apply s _).symm
    rw [h1, h2]
  set x₀ : D.Omˣ := Units.map sO.toMonoidHom x with hx₀d
  set y₀ : (HE.Cl K)ˣ := Units.map sC.toMonoidHom y' with hy₀d
  have hx₀ : (x₀ : D.Om) = RatFunc.eval d.k0.subtype u (Ψ h) := by
    rw [← hΦu, ← RingHom.comp_apply, e1, RingHom.comp_apply, hΦsu, ← hx]
    rfl
  have hy₀ : (y₀ : HE.Cl K) = RatFunc.eval (d.k.subtype.comp c) y (Ψ h) := by
    rw [← hΦy, ← RingHom.comp_apply, e2, RingHom.comp_apply, hΦsy, ← hy']
    rfl
  have key := hG (Ψ h) x₀ y₀ hx₀ hy₀
  have hxx : Units.map (MulSemiringAction.toRingHom (HE.GK K) D.Om s).toMonoidHom x₀ = x := by
    ext
    show s • s⁻¹ • (x : D.Om) = x
    exact smul_inv_smul s _
  have hyy : Units.map s.toAlgHom.toRingHom.toMonoidHom y₀ = y' := by
    ext
    exact closure_aut_apply_inv_apply s _
  rw [← hxx, d.kummerMap_equivariant, hφs, key, ← d.compatibility₄, hyy]

theorem kummerCompatible_equivariant : KummerValueEquivariant := by
  intro p l K _ D io hio d φ hφs s u y si hG
  exact kummerCompatible_smul d hio φ hφs s u y si hG

end G
end PadicSections
