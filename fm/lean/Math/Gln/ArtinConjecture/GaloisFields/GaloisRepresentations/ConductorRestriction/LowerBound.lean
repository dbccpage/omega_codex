import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.CharacterLowerBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.FiniteExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorRestrictionLower
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.condResLow
variable {y z : LocalCorrespondence.LF}

theorem ent_ne (X : GL (Fin 1) ℂ) : X.val 0 0 ≠ 0 := by
  have h : IsUnit (X.val).det := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
  rw [Matrix.det_unique] at h
  exact h.ne_zero

theorem matrix_fin_one_ext₂ {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A 0 0 = B 0 0) : A = B := by
  ext i k; fin_cases i; fin_cases k; exact h

theorem res_one {j : LocalCorrespondence.Ext y z} {V : LocalCorrespondence.WD y 1} {U : LocalCorrespondence.WD z 1} (h : LocalCorrespondence.WD.IsRes j V U) {w' : z.W} {w : y.W}
    (hi : j.Im w' w) : U.ρ w' = V.ρ w := by
  obtain ⟨X, -, h2⟩ := h
  have e := congrFun (congrFun (h2 w' w hi) 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at e
  refine matrix_fin_one_ext₂ (mul_right_cancel₀ (ent_ne X) ?_)
  rw [e, mul_comm]

theorem det_one_eq {V : LocalCorrespondence.WD y 1} {w w0 : y.W} (h : (V.ρ w).det = (V.ρ w0).det) : V.ρ w = V.ρ w0 := by
  rw [Matrix.det_unique, Matrix.det_unique] at h
  exact matrix_fin_one_ext₂ h

end ArtinGaloisProofs.condResLow

open ArtinGaloisProofs.condResLow in
theorem ArtinGalois.InertialTypeConductor.condResLow_holds : ArtinGalois.InertialTypeConductor.CondResLow := by
  unfold ArtinGalois.InertialTypeConductor.CondResLow
  intro a ε r hL y z j
  have hC : LocalCorrespondence.LLC := RegularReciprocity.LocalGlobal₂.locSan.1
  have hS := hC.2.1
  letI := j.f.toAlgebra
  haveI : Module.Finite y.K z.K := fin hC hL j
  have hd : 0 < Module.finrank y.K z.K := Module.finrank_pos
  obtain ⟨Dy⟩ := (hS.1 y).1
  obtain ⟨Dz⟩ := (hS.1 z).1
  obtain ⟨c, N, hcN⟩ := deep_root Dy.unif hd
  refine ⟨N + c + 2, fun χ ϖ e hu ⟨w, hw1, hw2, hw3⟩ χ' hres => ?_⟩
  by_cases he : e ≤ N + c + 2
  · omega
  push Not at he
  set n := e - 1 with hn
  have hnN : N ≤ n := by omega
  have hϖ : ‖(ϖ : y.K)‖ = ‖(Dy.ϖ : y.K)‖ := by rw [unif_norm hu, unif_norm Dy.unif]
  have ht : ‖(a y w : y.K) - 1‖ ≤ ‖(Dy.ϖ : y.K)‖ ^ n := by
    have := hw1; unfold ArtinGalois.EllipticPrimeRank.Congr at this; rwa [norm_pow, hϖ] at this
  obtain ⟨s, hs1, hs2⟩ := hcN n hnN _ ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at hs1
    exact (Units.ne_zero (a y w)) hs1.symm
  have hu0 : j.f s ≠ 0 := (map_ne_zero j.f).2 hs0
  have hf : ‖j.f s - 1‖ ≤ ‖(Dz.ϖ : z.K)‖ ^ (n - c) := by
    rw [← map_one j.f, ← map_sub]; exact transfer j.f j.cont Dy.unif Dz.unif _ hs2
  have hlt : ‖j.f s - 1‖ < 1 :=
    hf.trans_lt (pow_lt_one₀ (norm_nonneg _) (unif_lt Dz.unif) (by omega))
  have hn1 : ‖j.f s‖ = 1 := by
    have e1 : j.f s = (j.f s - 1) + 1 := by ring
    rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne), norm_one]
    exact max_eq_right hlt.le
  obtain ⟨w', hw'⟩ := (hL.1 z).1 (Units.mk0 (j.f s) hu0)
  obtain ⟨w0, hw0, -⟩ := hS.2.1 y z j w'
  have hN := ((hC.2.2.2.2.2.2 a ε r hL).2 y z j).1 w' w0 hw0
  have ha : a y w0 = a y w := by
    apply Units.ext
    rw [hN, hw', Units.val_mk0]
    show Algebra.norm y.K (algebraMap y.K z.K s) = _
    rw [Algebra.norm_algebraMap, hs1]
  have hdeg : LocalCorrespondence.LF.deg w' = 0 := by
    have h1 := (hL.1 z).2.1 w'
    rw [hw', Units.val_mk0, hn1] at h1
    exact zpow_eq (one_lt_q z) (by rw [← h1, zpow_zero])
  obtain ⟨σ, ω, hω, -⟩ := ArtinGaloisProofs.WeilGroupCharacters.gl1Rep a ε r hL y χ
  have hρ : χ.ρ w0 = χ.ρ w := det_one_eq (by rw [hω, hω, ha])
  have hne : χ'.ρ w' ≠ 1 := by rw [res_one hres hw0, hρ]; exact hw3
  have hcg : ArtinGalois.EllipticPrimeRank.Congr z Dz.ϖ (n - c) (a z w' : z.K) := by
    unfold ArtinGalois.EllipticPrimeRank.Congr; rw [hw', Units.val_mk0, norm_pow]; exact hf
  have := succ_le_aW_of_character_ne_one hL hS χ' Dz.unif hcg hdeg hne
  omega
