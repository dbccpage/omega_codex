import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Points
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.IntegralClosure
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.DedekindDomain
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.Localisation
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.KernelMaximal

noncomputable section

namespace PadicSections
namespace G
namespace IntegralPointsResidue

open KummerReductionSourceData

theorem resid_eq_residue {K : Type} [Field K] (v : ValuationSubring K) (z : K) (h : z ∈ v) :
    resid v z = IsLocalRing.residue v ⟨z, h⟩ := by
  unfold resid; rw [dif_pos h]

theorem pointsAsAlgebraHoms_holds (hIC : WittFunctionFieldModel.IC) : ModelConstruction.PointsAsAlgebraHoms := by
  intro p _ k K _ _ _ _ _ hF y Fs th hMD Q _
  obtain ⟨hT, h0, htop, Fb, hmon, hdeg, hev, hu⟩ := hMD
  have hic := hIC p k K hF y Fs th Fb ⟨hT, h0, htop, hmon, hdeg, hev, hu⟩
  set A := Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) with hA
  have : IsDedekindDomain A := DedekindCoordinateRing.isDedekindDomain_adjoin_affine y th Fs hT htop hic
  have : IsFractionRing A K := DedekindCoordinateRing.frac y th Fs htop
  have hAv : ∀ x : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q, ∀ z ∈ A, z ∈ x.1.1 := fun x =>
    AffinePointKernelMaximal.le_v y th Fs Fb hmon hev x.1.1 x.2.1 x.2.2.1
  let phi : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q → (A →ₐ[k] AlgebraicClosure k) := fun x =>
    { toRingHom := x.1.2.comp ((IsLocalRing.residue x.1.1).comp
        { toFun := fun a => ⟨a, hAv x a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl })
      commutes' := fun c => by
        have h1 := x.2.2.2.1 c
        rw [resid_eq_residue x.1.1 _ (x.2.1.2 c)] at h1
        exact h1 }
  have hker : ∀ x, ∀ a : A, a ∈ RingHom.ker (phi x) ↔ x.1.1.valuation (a : K) < 1 := by
    intro x a
    rw [RingHom.mem_ker]
    show x.1.2 (IsLocalRing.residue x.1.1 ⟨a, hAv x a a.2⟩) = 0 ↔ _
    rw [map_eq_zero, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  let F : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q →
      {φ : A →ₐ[k] AlgebraicClosure k // ∀ z, φ z ^ Q = φ z} :=
    fun x => ⟨phi x, fun z => x.2.2.2.2 _⟩
  have hFz : ∀ x z, (F x).1 z = (x : Σ v : ValuationSubring K,
      IsLocalRing.ResidueField v →+* AlgebraicClosure k).2 (resid (x : Σ v : ValuationSubring K,
        IsLocalRing.ResidueField v →+* AlgebraicClosure k).1 (z : K)) := by
    intro x z
    rw [resid_eq_residue x.1.1 _ (hAv x z z.2)]
    rfl
  have inj : Function.Injective F := by
    rintro ⟨⟨v, ι⟩, hx⟩ ⟨⟨v', ι'⟩, hx'⟩ hxx
    have hφ : phi ⟨⟨v, ι⟩, hx⟩ = phi ⟨⟨v', ι'⟩, hx'⟩ := congrArg Subtype.val hxx
    obtain ⟨hM, hne⟩ := AffinePointKernelMaximal.ker_max y th Fs hT (phi ⟨⟨v, ι⟩, hx⟩)
    have e1 : v = LocalizationPointLift.vm A _ hne :=
      LocalizationPointLift.uniq A _ hne v (fun a => hAv ⟨⟨v, ι⟩, hx⟩ a a.2) (fun a => hker _ a)
    have e2 : v' = LocalizationPointLift.vm A _ hne :=
      LocalizationPointLift.uniq A _ hne v' (fun a => hAv ⟨⟨v', ι'⟩, hx'⟩ a a.2) (fun a => by
        rw [hφ]; exact hker _ a)
    obtain rfl : v = v' := e1.trans e2.symm
    have hrep : ∀ w ∈ v, ∃ a s : A, (s : K)⁻¹ ∈ v ∧ (s : K) ≠ 0 ∧ w = (a : K) * (s : K)⁻¹ := by
      intro w hw
      have hw' : w ∈ LocalizationPointLift.vm A _ hne := e1 ▸ hw
      obtain ⟨a, s, hs, hws⟩ := (LocalizationPointLift.mem_localisation_iff A _ hne w).mp hw'
      refine ⟨a, s, ?_, LocalizationPointLift.ne_zero_of_not_mem A _ s hs, hws⟩
      rw [e1]; exact LocalizationPointLift.inv_mem_localisation A _ hne s hs
    have hι : ι = ι' := LocalizationPointLift.iota_ext A v (fun a => hAv ⟨⟨v, ι⟩, hx⟩ a a.2) hrep ι ι' (fun a => by
      have h3 := congrArg (fun f : A →ₐ[k] AlgebraicClosure k => f a) hφ
      exact h3)
    subst hι
    rfl
  have surj : Function.Surjective F := by
    rintro ⟨φ, hφQ⟩
    obtain ⟨hM, hne⟩ := AffinePointKernelMaximal.ker_max y th Fs hT φ
    obtain ⟨ι, hι1, hι2⟩ := LocalizationPointLift.lift_ex A (RingHom.ker φ) hne (φ : A →+* AlgebraicClosure k)
      (fun a => (RingHom.mem_ker).symm)
    have hPl : (LocalizationPointLift.vm A (RingHom.ker φ) hne) ∈ PlacesOverSubfield (K := K) k :=
      ⟨LocalizationPointLift.ne_top A _ hne, fun c => LocalizationPointLift.coe_mem_localisation A _ hne (algebraMap k A c)⟩
    have hunit : ∀ z ∈ A, z⁻¹ ∈ A → z ≠ 0 → (LocalizationPointLift.vm A (RingHom.ker φ) hne).valuation z = 1 := fun z hz hzi hz0 =>
      AffinePointKernelMaximal.val_one (LocalizationPointLift.vm A (RingHom.ker φ) hne) z (LocalizationPointLift.coe_mem_localisation A _ hne ⟨z, hz⟩) (LocalizationPointLift.coe_mem_localisation A _ hne ⟨z⁻¹, hzi⟩) hz0
    have hS : (LocalizationPointLift.vm A (RingHom.ker φ) hne) ∉ NonUnitPlacesOfTranslates k y Fs := by
      rintro ⟨-, h | ⟨a, ha, h⟩⟩
      · exact h (hunit y (AffinePointKernelMaximal.y_mem y th Fs) (AffinePointKernelMaximal.inv_y_mem y th Fs hT) (AffinePointKernelMaximal.y_ne y hT))
      · exact h (hunit _ (Subalgebra.sub_mem _ (AffinePointKernelMaximal.y_mem y th Fs) (Subalgebra.algebraMap_mem _ a))
          (AffinePointKernelMaximal.inv_sub_algebraMap_mem_adjoin y th Fs hT a ha) (AffinePointKernelMaximal.sub_algebraMap_ne_zero_of_transcendental₄ y hT a))
    have hk : ∀ c : k, ι (resid (LocalizationPointLift.vm A (RingHom.ker φ) hne) (algebraMap k K c)) = algebraMap k _ c := by
      intro c
      rw [resid_eq_residue _ (algebraMap k K c) (LocalizationPointLift.coe_mem_localisation A _ hne (algebraMap k A c))]
      exact (hι1 (algebraMap k A c)).trans (φ.commutes c)
    have hQι : ∀ r, ι r ^ Q = ι r := by
      intro r
      obtain ⟨a, s, _, hr⟩ := hι2 r
      rw [hr, div_pow]
      exact congrArg₂ (· / ·) (hφQ a) (hφQ s)
    refine ⟨⟨⟨(LocalizationPointLift.vm A (RingHom.ker φ) hne), ι⟩, hPl, hS, hk, hQι⟩, Subtype.ext (AlgHom.ext fun z => ?_)⟩
    exact hι1 z
  exact ⟨Equiv.ofBijective F ⟨inj, surj⟩, hFz⟩

end IntegralPointsResidue
end G
end PadicSections
