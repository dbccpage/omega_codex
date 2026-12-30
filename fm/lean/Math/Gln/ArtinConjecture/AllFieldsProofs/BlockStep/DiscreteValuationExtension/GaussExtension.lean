import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

theorem exists_gauss (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (σ : Type) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (g : V →+* W) (_ : IsLocalHom g) (x : σ → W),
      Function.Injective g ∧ Function.Injective (MvPolynomial.eval₂Hom (ResidueField.map g) fun s => residue W (x s)) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπp : Prime π := hπ.prime
  have hCπ : Prime (MvPolynomial.C π : MvPolynomial σ V) := (MvPolynomial.prime_C_iff (σ := σ)).mpr hπp
  have hprime : (Ideal.span {(MvPolynomial.C π : MvPolynomial σ V)}).IsPrime :=
    (Ideal.span_singleton_prime hCπ.ne_zero).mpr hCπ
  set P : Ideal (MvPolynomial σ V) := Ideal.span {(MvPolynomial.C π : MvPolynomial σ V)}
  let W := Localization.AtPrime P
  let a : MvPolynomial σ V →+* W := algebraMap (MvPolynomial σ V) W
  have hinj : Function.Injective a :=
    IsLocalization.injective W P.primeCompl_le_nonZeroDivisors
  have ha_unit : ∀ f : MvPolynomial σ V, IsUnit (a f) ↔ ¬ MvPolynomial.C π ∣ f := fun f => by
    rw [← Ideal.mem_span_singleton]
    exact IsLocalization.AtPrime.isUnit_to_map_iff W P f
  have hirr : Irreducible (a (MvPolynomial.C π)) := by
    have hnu : ¬ IsUnit (a (MvPolynomial.C π)) := fun h => (ha_unit _).mp h dvd_rfl
    refine ⟨hnu, fun u v huv => ?_⟩
    obtain ⟨u₁, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl u
    obtain ⟨v₁, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl v
    rw [← IsLocalization.mk'_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at huv
    have h := hinj huv
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [IsLocalization.AtPrime.isUnit_mk'_iff W P u₁ s] at h1
    rw [IsLocalization.AtPrime.isUnit_mk'_iff W P v₁ t] at h2
    obtain ⟨u₂, rfl⟩ := Ideal.mem_span_singleton.mp (not_not.mp h1)
    obtain ⟨v₂, rfl⟩ := Ideal.mem_span_singleton.mp (not_not.mp h2)
    have hmem : ((s * t : P.primeCompl) : MvPolynomial σ V) ∈ P := by
      refine Ideal.mem_span_singleton.mpr ⟨u₂ * v₂, ?_⟩
      refine mul_left_cancel₀ hCπ.ne_zero ?_
      rw [h]
      ring
    exact (s * t).2 hmem
  have hfac : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization W := by
    refine ⟨a (MvPolynomial.C π), hirr, fun {y} hy => ?_⟩
    obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
    have hf : f ≠ 0 := fun h => hy (by rw [h, IsLocalization.mk'_zero])
    obtain ⟨n, f', hf', rfl⟩ := WfDvdMonoid.max_power_factor hf hCπ.irreducible
    have hu : IsUnit (IsLocalization.mk' W f' s) :=
      (IsLocalization.AtPrime.isUnit_mk'_iff W P f' s).mpr
        fun h => hf' (Ideal.mem_span_singleton.mp h)
    refine ⟨n, hu.unit, ?_⟩
    rw [IsUnit.unit_spec, ← map_pow, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
  have : IsDiscreteValuationRing W :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfac
  let g : V →+* W := a.comp MvPolynomial.C
  have hg : IsLocalHom g := ⟨fun v hv => by
    by_contra hvu
    have hmax : v ∈ maximalIdeal V := (mem_maximalIdeal v).mpr hvu
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
    exact (ha_unit _).mp hv (map_dvd MvPolynomial.C hmax)⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, hg, fun s => a (MvPolynomial.X s),
    hinj.comp (MvPolynomial.C_injective σ V), ?_⟩
  have hcomp : (MvPolynomial.eval₂Hom (ResidueField.map g) fun s => residue W (a (MvPolynomial.X s))).comp
      (MvPolynomial.map (residue V)) = (residue W).comp a := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [g]
    · simp
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective (residue V) residue_surjective q
  have h0 : residue W (a f) = 0 := by
    rw [← RingHom.comp_apply, ← hcomp]
    exact hq
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ha_unit, not_not] at h0
  obtain ⟨f', rfl⟩ := h0
  have hπ0 : residue V π = 0 := (residue_eq_zero_iff π).mpr ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  rw [map_mul, MvPolynomial.map_C, hπ0, map_zero, zero_mul]

end ArtinAllFieldsProofs.TraitExistence
