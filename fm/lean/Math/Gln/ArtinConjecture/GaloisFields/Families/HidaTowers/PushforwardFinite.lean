import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.Finiteness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.ValuationRings
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.TowerImageFiniteness
open ArtinSoluble IsLocalRing


theorem wittRing_pComplete (p : ℕ) [hp : Fact p.Prime] : PComplete p (ArtinSoluble.Z.WittSubring p) := by
  have dv : ArtinSoluble.L.Fam.IsClosedDiscreteValuationRing (ArtinSoluble.Z.WittSubring p) (p : ℂ_[p]) := by
    refine ⟨natCast_mem _ p, by exact_mod_cast hp.out.ne_zero, ArtinSoluble.Z.WittSubring.norm_p, fun x hx => ?_, ArtinSoluble.Z.WittSubring.isClosed, fun x hx => ?_⟩
    · simpa using ArtinSoluble.Z.WittSubring.norm_le_of_dvd (p := p) (one_dvd (⟨x, hx⟩ : ArtinSoluble.Z.WittSubring p))
    · by_cases h : (p : ArtinSoluble.Z.WittSubring p) ∣ ⟨x, hx⟩
      · obtain ⟨c, e⟩ := h
        exact ⟨c.1, c.2, .inl (congrArg Subtype.val e)⟩
      · obtain ⟨y, e⟩ := (ArtinSoluble.Z.WittSubring.isUnit h).exists_right_inv
        exact ⟨y.1, y.2, .inr (congrArg Subtype.val e)⟩
  haveI := dv.complete
  exact PComplete.of_mem (maximalIdeal (ArtinSoluble.Z.WittSubring p)) ((mem_maximalIdeal _).2 ArtinSoluble.Z.WittSubring.irreducible.not_isUnit)

theorem finite_of_range {R S C : Type} [CommRing R] [CommRing S] [CommRing C] (Φ : R →+* S) (ρ : C →+* S)
    (hρ : ρ.Finite) (h : ∀ z, ∃ a, Φ a = ρ z) : Φ.Finite := by
  letI := ρ.toAlgebra
  obtain ⟨F, hF⟩ := (show Module.Finite C S from hρ).fg_top
  letI := Φ.toAlgebra
  refine ⟨⟨F, Submodule.eq_top_iff'.2 fun y => ?_⟩⟩
  have hy : y ∈ Submodule.span C (F : Set S) := hF ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := h c
    have : c • x = a • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; exact congrArg (· * x) ha.symm
    rw [this]; exact Submodule.smul_mem _ a hx

theorem push_finite (p : ℕ) [Fact p.Prime] {W' W : Type} [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W']
    [CommGroup W] [TopologicalSpace W] [IsFiniteZpModule p W] (ν : W' →ₜ* W) (hν : ν.toMonoidHom.range.FiniteIndex) :
    (Iwasawa.push (ArtinSoluble.Z.WittSubring p) ν).toRingHom.Finite := by
  let W₀ := ν.toMonoidHom.range
  have hcl : IsClosed (W₀ : Set W) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range ν.continuous).isClosed
  haveI : IsFiniteZpModule p W₀ := IsFiniteZpModule.subgroup W₀ hcl
  let νb : W' →ₜ* W₀ := { toMonoidHom := ν.toMonoidHom.rangeRestrict, continuous_toFun := ν.continuous.subtype_mk _ }
  have hsurj : Function.Surjective νb := MonoidHom.rangeRestrict_surjective _
  let incl : W₀ →ₜ* W := ⟨W₀.subtype, continuous_subtype_val⟩
  have hI := ArtinGalois.IwasawaAlgebraFiniteness.iwasawaFiniteOverFiniteIndex_holds p (ArtinSoluble.Z.WittSubring p) W W₀ hcl hν inferInstance
  haveI := wittRing_pComplete p
  have hP : Function.Surjective (Iwasawa.push (ArtinSoluble.Z.WittSubring p) νb) := Iwasawa.push_surjective (p := p) hsurj
  have hc := RingHom.Finite.comp hI (RingHom.Finite.of_surjective _ hP)
  have e : (Iwasawa.push (ArtinSoluble.Z.WittSubring p) ν).toRingHom =
      (Iwasawa.push (ArtinSoluble.Z.WittSubring p) incl).toRingHom.comp (Iwasawa.push (ArtinSoluble.Z.WittSubring p) νb).toRingHom := by
    ext x
    change _ = Iwasawa.push (ArtinSoluble.Z.WittSubring p) incl (Iwasawa.push (ArtinSoluble.Z.WittSubring p) νb x)
    rw [Iwasawa.push_push]
    rfl
  rw [e]; exact hc

end ArtinGaloisProofs.TowerImageFiniteness
