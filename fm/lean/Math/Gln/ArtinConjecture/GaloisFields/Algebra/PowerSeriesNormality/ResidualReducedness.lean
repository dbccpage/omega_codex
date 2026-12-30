import Mathlib
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducednessStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.JointInjectivity

set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.TensorReducedCharP

open MvPowerSeries TensorProduct IsLocalRing

theorem main (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : O →+* W)
    (hf : (maximalIdeal O).map f = maximalIdeal W)
    (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [Algebra (MvPowerSeries (Fin d) O) T]
    [Module.Finite (MvPowerSeries (Fin d) O) T]
    (hker : (maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤
      RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T))
    [Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)]
    (halg : algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) = MvPowerSeries.map f) :
    IsReduced (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) := by
  classical
  have := isLocalHom_of_map f hf
  letI : Algebra (ResidueField O) (ResidueField W) := (ResidueField.map f).toAlgebra
  have hι : ∀ x : O, algebraMap (ResidueField O) (ResidueField W) (residue O x) = residue W (f x) :=
    fun x => ResidueField.map_residue f x
  obtain ⟨p, hchar⟩ := CharP.exists (ResidueField O)
  have hpp : p.Prime := CharP.char_is_prime (ResidueField O) p
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : CharP (ResidueField W) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) (ResidueField W)).injective p
  have hpT : (p : T) = 0 := by
    have h1 : (p : O) ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    have := RingHom.mem_ker.mp (hker (Ideal.mem_map_of_mem MvPowerSeries.C h1))
    rwa [map_natCast, map_natCast] at this
  haveI : CharP T p := (CharP.charP_iff_prime_eq_zero hpp).mpr hpT
  by_cases hR : Subsingleton (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T)
  · exact ⟨fun x _ => Subsingleton.elim x 0⟩
  haveI : Nontrivial (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) :=
    not_subsingleton_iff_nontrivial.mp hR
  haveI : CharP (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) p :=
    (CharP.charP_iff_prime_eq_zero hpp).mpr (by
      rw [← map_natCast (Algebra.TensorProduct.includeRight :
        T →ₐ[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T), hpT,
        map_zero])
  let b := Module.Basis.ofVectorSpace (ResidueField O) (ResidueField W)
  have hfrob : ∀ x : MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T, x ^ p = 0 → x = 0 := by
    intro x hx
    apply joint_inj f hf halg hker hι b x
    intro i
    obtain ⟨c', hc'⟩ := exists_frob_coord p b i
    have := Gam_pow (MvPowerSeries.map (residue W)) (MvPowerSeries.map (residue O))
      (hcomp_of f halg hι) (psi hker) (psi_res hker) p (b.coord i) c' hc' x
    rw [hx, map_zero] at this
    exact (pow_eq_zero_iff hpp.ne_zero).mp this.symm
  have key : ∀ m (y : MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T), y ^ (p ^ m) = 0 → y = 0 := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      exact ih y (hfrob _ (by rw [← pow_mul, ← pow_succ]; exact hy))
  refine ⟨fun x ⟨n, hn⟩ => key n x (pow_eq_zero_of_le (Nat.lt_pow_self hpp.one_lt).le hn)⟩

end ArtinGaloisProofs.TensorReducedCharP

namespace ArtinGalois.FA

theorem charPReducedOfFlat_holds : ArtinGalois.FA.CharPReducedOfFlat := by
  intro _hfl O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ hker
  letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  have := ArtinGaloisProofs.TensorReducedCharP.main O W f hf d T hker rfl
  exact isReduced_of_injective
    (Algebra.TensorProduct.comm (MvPowerSeries (Fin d) O) T (MvPowerSeries (Fin d) W)).toRingHom
    (Algebra.TensorProduct.comm (MvPowerSeries (Fin d) O) T (MvPowerSeries (Fin d) W)).injective

end ArtinGalois.FA
