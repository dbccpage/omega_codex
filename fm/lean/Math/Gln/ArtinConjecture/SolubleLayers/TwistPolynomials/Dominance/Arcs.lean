import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa PowerSeries
variable {p : ℕ} [Fact p.Prime] {A B T ι : Type} [CommRing A] [CommRing B] [CommGroup T] [TopologicalSpace T]

theorem exists_subst [IsFiniteZpModule p T] [PComplete p A] [Finite ι] {g : ι → T} (h : IsFreeFamily p g) (i : A →+* B) (u : ι → B⟦X⟧) (hu : ∀ k, constantCoeff (u k) = 1) :
    ∃ F : Iwasawa A T →+* B⟦X⟧, (∀ a, F (algebraMap A _ a) = C (i a)) ∧ (∀ x, constantCoeff (F x) = i (aug A T x)) ∧ ∀ k, F (of A (g k)) = u k := by
  classical
  let _ := i.toAlgebra
  obtain ⟨N, _, e, -, he⟩ := h.exists_equiv
  have z : ∀ k, MvPowerSeries.constantCoeff (u k - 1) = 0 := fun k => by rw [map_sub, map_one]; exact sub_eq_zero.2 (hu k)
  have s := MvPowerSeries.hasSubst_of_constantCoeff_zero z
  let c := (coords A (ContinuousMulEquiv.refl (Multiplicative (ι → ℤ_[p])))).toAlgHom.comp (push A ((ContinuousMonoidHom.snd N _).comp (e : T →ₜ* _)))
  let F : Iwasawa A T →ₐ[A] B⟦X⟧ := (MvPowerSeries.substAlgHom s).comp c
  have FA : ∀ a, F (algebraMap A _ a) = C (i a) := fun a => (F.commutes a).trans PowerSeries.algebraMap_apply
  refine ⟨F.toRingHom, FA, fun x => ?_, fun k => ?_⟩
  · have : constantCoeff (F (x - algebraMap A _ (aug A T x))) = 0 := by
      simp only [F, AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply]
      exact MvPowerSeries.constantCoeff_subst_eq_zero s z ((constantCoeff_coords _ _).trans ((aug_push _ _).trans (by simp)))
    rwa [map_sub, FA, map_sub, constantCoeff_C, sub_eq_zero] at this
  · have : c (of A (g k)) = 1 + .X k := by
      rw [← coords_of_basis (A := A) (ContinuousMulEquiv.refl (Multiplicative (ι → ℤ_[p]))) k]
      simp only [c, AlgHom.comp_apply, push_of]
      exact congrArg _ (congrArg _ (congrArg Prod.snd (he k)))
    change MvPowerSeries.substAlgHom s (c _) = _
    rw [this, map_add, map_one, MvPowerSeries.substAlgHom_X, add_sub_cancel]

theorem cyc_ne_zero [Nontrivial B] {d : ℕ} (h : d ≠ 0) : (1 - (1 + X) ^ d : B⟦X⟧) ≠ 0 := fun e => by
  have : ((1 - (1 + .X) ^ d : Polynomial B) : B⟦X⟧) = 0 := by simpa using e
  simpa [Polynomial.coeff_one, h, Polynomial.coeff_one_add_X_pow] using congrArg (·.coeff d) (Polynomial.coe_eq_zero_iff.1 this)

theorem cyc_regular (n : IsNilpotent (p : B)) {d : ℕ} (h : d ≠ 0) : 1 - (1 + X) ^ d ∈ nonZeroDivisors B⟦X⟧ := by
  obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (cyc_ne_zero (B := ZMod p) h) X_irreducible
  obtain ⟨v, hv⟩ := PowerSeries.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective u
  have z : map (Int.castRingHom (ZMod p)) (X ^ k - (1 - (1 + X) ^ d) * v) = 0 := by simp [hv, e]
  choose c hc using fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n (X ^ k - (1 - (1 + X) ^ d) * v)) p).1 (congrArg (coeff n) z)
  have e : X ^ k - (1 - (1 + X) ^ d) * v = C (p : ℤ) * .mk c := PowerSeries.ext fun n => by rw [hc, coeff_C_mul, coeff_mk]
  have e := congrArg (map (Int.castRingHom B)) e
  obtain ⟨m, hm⟩ := n.map (C (R := B))
  simp only [map_sub, map_mul, map_pow, map_add, map_one, map_X, map_natCast] at e hm
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (X ^ k) ((p : B⟦X⟧) * map (Int.castRingHom B) (.mk c)) m
  rw [mul_pow, hm, ← e, sub_sub_cancel, zero_mul, sub_zero, mul_assoc] at hq
  exact (mul_mem_nonZeroDivisors.1 (hq ▸ pow_mem (pow_mem (show (X : B⟦X⟧) ∈ nonZeroDivisors _ from MvPowerSeries.X_mem_nonzeroDivisors) k) m)).1

end ArtinSoluble.G.CharacterDominance
