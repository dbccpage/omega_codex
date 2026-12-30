import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.TwistIsomorphism
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlPPartTwist
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

theorem orbit_mk {U : Subgroup (FiniteAdelicGL₁₁ D)} (t : FiniteAdelicGL₁₁ D) (u : U) :
    (u • (t : FiniteAdelicGL₁₁ D ⧸ U) : FiniteAdelicGL₁₁ D ⧸ U) = ((u * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := rfl

theorem exists_reps {U : Subgroup (FiniteAdelicGL₁₁ D)} (t : FiniteAdelicGL₁₁ D) (hf : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs ∧ (∀ x ∈ Rs, x * t⁻¹ ∈ U) ∧
      Set.InjOn (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U)) (Rs : Set (FiniteAdelicGL₁₁ D)) ∧
      (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U)) '' (Rs : Set (FiniteAdelicGL₁₁ D)) = MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) := by
  have hm : ∀ q ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), ∃ u ∈ U, ((u * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = q := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, u.2, (orbit_mk t u).symm⟩
  let sel : FiniteAdelicGL₁₁ D ⧸ U → FiniteAdelicGL₁₁ D := fun q => if h : ∃ u ∈ U, ((u * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = q then h.choose else 1
  have hsel : ∀ q ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), sel q ∈ U ∧ ((sel q * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = q := by
    intro q hq
    have h := hm q hq
    simp only [sel, dif_pos h]
    exact h.choose_spec
  have memR : ∀ x, x ∈ hf.toFinset.image (fun q => sel q * t) ↔
      ∃ q ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), sel q * t = x := by
    intro x; simp
  have mkR : ∀ x ∈ hf.toFinset.image (fun q => sel q * t), (x : FiniteAdelicGL₁₁ D ⧸ U) ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) ∧
      sel (x : FiniteAdelicGL₁₁ D ⧸ U) * t = x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := (memR x).1 hx
    rw [(hsel q hq).2]
    exact ⟨hq, rfl⟩
  have hinj : Set.InjOn (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U)) ((hf.toFinset.image (fun q => sel q * t) : Finset (FiniteAdelicGL₁₁ D)) : Set (FiniteAdelicGL₁₁ D)) := by
    intro x hx x' hx' e
    rw [← (mkR x hx).2, ← (mkR x' hx').2]
    simp only at e
    rw [e]
  refine ⟨hf.toFinset.image (fun q => sel q * t), ⟨?_, ?_⟩, ?_, hinj, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := (memR x).1 hx
    exact ⟨sel q, (hsel q hq).1, 1, U.one_mem, by simp⟩
  · rintro y ⟨u, hu, u', hu', rfl⟩
    have hq : ((u * t * u' : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) := by
      rw [QuotientGroup.mk_mul_of_mem _ hu']
      exact ⟨⟨u, hu⟩, orbit_mk t ⟨u, hu⟩⟩
    refine ⟨sel ((u * t * u' : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) * t, ⟨(memR _).2 ⟨_, hq, rfl⟩, ?_⟩, ?_⟩
    · rw [← QuotientGroup.eq, (hsel _ hq).2]
    · rintro x' ⟨hx', e⟩
      have hx0 : sel ((u * t * u' : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) * t ∈ hf.toFinset.image (fun q => sel q * t) :=
        (memR _).2 ⟨_, hq, rfl⟩
      apply hinj hx' hx0
      simp only
      rw [(hsel _ hq).2]
      exact QuotientGroup.eq.2 e
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := (memR x).1 hx
    rw [mul_inv_cancel_right]
    exact (hsel q hq).1
  · ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mkR x hx).1
    · intro hq
      exact ⟨sel q * t, (memR _).2 ⟨q, hq, rfl⟩, (hsel q hq).2⟩

section hk
variable {k : Type} [CommRing k] {M V : Type} [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρM : Representation k U M} {a : FiniteAdelicGL₁₁ D → V →ₗ[k] V} {ψ : M ≃ₗ[k] V}

theorem hecke (hT : TwistIntertwiner D U ρM a ψ) (t : FiniteAdelicGL₁₁ D) (ht : a t = LinearMap.id)
    (hf : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) (T : FuR D U ρM ⟶ FuR D U ρM)
    (hTt : IsDoubleCosetOperatorOnReps D U ρM t LinearMap.id T)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U (rhoOf D a hT.one hT.mul)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U (rhoOf D a hT.one hT.mul)))
    (hφ : IsDoubleCosetHeckeOperator D U (rhoOf D a hT.one hT.mul) t φ) :
    T ≫ (twistRepIso hT).hom = (twistRepIso hT).hom ≫ φ := by
  obtain ⟨Rs, hR, hRt, hinj, himg⟩ := exists_reps t hf
  have hti : ∀ v, a t⁻¹ v = v := fun v => by
    conv_lhs => rw [show v = a t v by rw [ht]; rfl]
    exact hT.inv_l t v
  apply Rep.hom_ext
  ext f g
  show (((twistRepIso hT).hom.hom (T.hom f) : LevelInvariantFunctions₂ D (R := k) (M := V) U) : FiniteAdelicGL₁₁ D → V) g =
    ((φ.hom ((twistRepIso hT).hom.hom f) : LevelInvariantFunctions₂ D (R := k) (M := V) U) : FiniteAdelicGL₁₁ D → V) g
  rw [hφ, ← himg, finsum_mem_image hinj, finsum_mem_coe_finset, twistRepIso_hom_apply]
  have e := hTt Rs hR hRt f g
  change ((T.hom f : Fu D U ρM) : FiniteAdelicGL₁₁ D → M) g = _ at e
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hRt x hx)]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [hu, ← mul_assoc, ((twistRepIso hT).hom.hom f).2 u u.2, twistRepIso_hom_apply, hT.u, ← hT.app]
  show a (g * (x * t⁻¹)) _ = _
  rw [← mul_assoc, hT.app, hti]
end hk
end ArtinGaloisProofs.ControlPPartTwist
