import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.FiniteType

set_option autoImplicit false
open scoped TensorProduct

namespace ArtinGaloisProofs.f6_63red

theorem isField_atMinimal (B : Type) [CommRing B] [IsReduced B] (p : Ideal B) [p.IsPrime]
    (hp : p ∈ minimalPrimes B) : IsField (Localization.AtPrime p) := by
  have hmin : p ∈ (⊥ : Ideal B).minimalPrimes := hp
  have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (A := Localization.AtPrime p) p ⊥ hmin
  rw [Ideal.map_bot, IsLocalization.AtPrime.map_eq_maximalIdeal] at h
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← h]
  exact nilradical_eq_zero _

theorem red_noeth (B S : Type) [CommRing B] [CommRing S] [Algebra B S] [IsNoetherianRing B]
    [IsReduced B] [Algebra.Etale B S] : IsReduced S := by
  refine ⟨fun x hx => ?_⟩
  let J : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B S x)
  have hJ : ∀ p ∈ minimalPrimes B, ¬ (J ≤ p) := by
    intro p hp hle
    haveI := hp.1.1
    letI : Field (Localization.AtPrime p) := (isField_atMinimal B p hp).toField
    have hred : IsReduced (Localization.AtPrime p ⊗[B] S) :=
      Algebra.FormallyUnramified.isReduced_of_field (Localization.AtPrime p) _
    have h0 : (TensorProduct.mk B (Localization.AtPrime p) S 1) x = 0 :=
      hred.eq_zero _ (hx.map (Algebra.TensorProduct.includeRight
        (R := B) (A := Localization.AtPrime p) (B := S)))
    have hloc : IsLocalizedModule p.primeCompl (TensorProduct.mk B (Localization.AtPrime p) S 1) :=
      (isLocalizedModule_iff_isBaseChange p.primeCompl (Localization.AtPrime p) _).mpr
        (TensorProduct.isBaseChange B S (Localization.AtPrime p))
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl _).mp h0
    exact s.2 (hle (by simpa [J, Submonoid.smul_def] using hs))
  have hfin := minimalPrimes.finite_of_isNoetherianRing B
  obtain ⟨r, hrJ, hr⟩ : ∃ r ∈ J, ∀ p ∈ minimalPrimes B, r ∉ p := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun i hi _ _ => (hfin.mem_toFinset.mp hi).1.1)).mp (by
        intro y hy
        obtain ⟨p, hp, hyp⟩ := hcon y hy
        exact Set.mem_biUnion (Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hp)) hyp)
    exact hJ p (hfin.mem_toFinset.mp hp) hle
  have hreg : IsSMulRegular B r := by
    intro a b hab
    have h1 : r * (a - b) = 0 := by
      simp only [smul_eq_mul] at hab
      rw [mul_sub, hab, sub_self]
    have hmem : a - b ∈ sInf (minimalPrimes B) := by
      refine Submodule.mem_sInf.mpr fun p hp => ?_
      have hpr : Ideal.IsPrime p := hp.1.1
      exact (hpr.mem_or_mem (h1 ▸ p.zero_mem : r * (a - b) ∈ p)).resolve_left (hr p hp)
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨n, by simpa using hn⟩)
  have hS : IsSMulRegular S (algebraMap B S r) := hreg.of_flat
  have hrx : r • x = 0 := by simpa [J] using hrJ
  apply hS
  simp only [smul_eq_mul, mul_zero]
  rw [← Algebra.smul_def]
  exact hrx

theorem red_etale (B S : Type) [CommRing B] [CommRing S] [Algebra B S] [IsReduced B]
    [Algebra.Etale B S] : IsReduced S := by
  obtain ⟨B₀, S₀, _, _, hfg, het, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ B S
  haveI : Algebra.FiniteType ℤ B₀ := (Subalgebra.fg_iff_finiteType B₀).mp hfg
  have h1 : IsReduced (S₀ ⊗[B₀] B) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro D hD
    haveI : Algebra.FiniteType B₀ D := (Subalgebra.fg_iff_finiteType D).mp hD
    haveI : Algebra.FiniteType ℤ D := Algebra.FiniteType.trans (S := B₀) inferInstance inferInstance
    haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
    haveI : IsReduced D := isReduced_of_injective D.val Subtype.val_injective
    haveI : IsReduced (D ⊗[B₀] S₀) := red_noeth D (D ⊗[B₀] S₀)
    exact isReduced_of_injective (Algebra.TensorProduct.comm B₀ S₀ D)
      (Algebra.TensorProduct.comm B₀ S₀ D).injective
  let f : S ≃+* S₀ ⊗[B₀] B :=
    e.toRingEquiv.trans (Algebra.TensorProduct.comm B₀ B S₀).toRingEquiv
  exact isReduced_of_injective f f.injective

end ArtinGaloisProofs.f6_63red
