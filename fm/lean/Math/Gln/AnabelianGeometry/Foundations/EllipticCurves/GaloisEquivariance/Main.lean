import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.ClassesAndPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U4ED
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem inducedByPoint_galois_equivariant (hM1 : M1) (hM3 : M3) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n) (v : PtL a (M.Fb i))
    (x2 x3 : F) (hv : HasAffineCoordinates₂ v (M.red i x2) (M.red i x3)) (hfix : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x2 = x2 ∧ (τ σ).σ x3 = x3)
    (J : CoverHom E S) (hJ : IsInducedByPoint X E i v J) {σ : Au l} (hσ : IsIsometryFixingField k σ) : J ∘ₗ S.V.g σ = E.V.g σ ∘ₗ J := by
  obtain ⟨hρ0, hρ1⟩ := rho_pos_and_lt_one P
  obtain ⟨c, p, δ, hn⟩ := exists_translate_near_lift E1_holds hM1 hM3 L1_holds X E i v
  obtain ⟨c', hn'⟩ := exists_near_galois_conj X E i v x2 x3 hv hfix hσ hn
  obtain ⟨δ1, hδ1, h1⟩ := hJ c p δ hn
  obtain ⟨δ2, hδ2, h2⟩ := hJ c' _ δ hn'
  have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  set δm := max (max (max δ1 δ2) ρ) 0 with hδm
  have hδm0 : 0 ≤ δm := le_max_right _ _
  have hδm1 : δm < 1 := max_lt (max_lt (max_lt hδ1 hδ2) hρ1) one_pos
  have hle1 : δ1 ≤ δm := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle2 : δ2 ≤ δm := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle3 : ρ ≤ δm := le_trans (le_max_right _ _) (le_max_left _ _)
  have hl := (Fact.out : l.Prime)
  have hlK := ck_norm_prime_lt_one E.C
  refine LinearMap.ext fun z => ?_
  show J (S.V.g σ z) = E.V.g σ (J z)
  refine compatibleSeq_eq_of_sub_mem_filtration compatibleSystemsLimit_holds E.C.toCe hl hlK hδm0 hδm1 _ _ fun n => ?_
  obtain ⟨s, hs, hsd⟩ := exists_dv_eq_of_mem_G_one LtL_W1_C_holds oneUnitNormalForm_holds (S.at z n) (z.1 n).2
  have hz0 : S.at z n - S.dv s ∈ S.C.toCe.G ρ := by rw [hsd, sub_self]; exact zero_mem _
  have e1 := h1 z n s hs hz0
  have hside := galois_divisor_class_sub_mem_filtration S hσ z n hs hsd
  have e2 := h2 (S.V.g σ z) n _ (norm_lt_one_of_mem_support_mapDomain hσ.1 hs) hside
  rw [sum_mapDomain_conj_eq_map_sum] at e2
  have e3 := galoisPointMap_mem_nearOriginSubgroup σ hσ.1 (galois_fixes_lift_parameter E hσ) e1
  rw [map_sub] at e3
  have e4 := gamma_at_conj_sub_conj_mem_eb E hσ (J z) n
  have hd : E.γ (E.toSv.at (J (S.V.g σ z)) n) - E.γ (E.toSv.at (E.V.g σ (J z)) n) ∈ NearOriginSubgroup E.la.1 δm := by
    have := sub_mem (sub_mem (nearOriginSubgroup_mono₃ _ hle2 e2) (nearOriginSubgroup_mono₃ _ hle1 e3)) (nearOriginSubgroup_mono₃ _ hle3 e4)
    convert this using 1
    abel
  have hA : E.toSv.at (J (S.V.g σ z)) n ∈ E.C.toCe.G 1 := ((J (S.V.g σ z)).1 n).2
  have hB : E.toSv.at (E.V.g σ (J z)) n ∈ E.C.toCe.G 1 := ((E.V.g σ (J z)).1 n).2
  rw [← classToPoint_sub E.C hGa hA hB] at hd
  exact (classToPoint_mem_nearOriginSubgroup_iff E.C hGa hδm0 hδm1.le (sub_mem hA hB)).1 hd
end U4ED

theorem galois_equivariance_of (hM1 : M1) (hM3 : M3) : RationalPointMapEquivariant := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b a ε E M τ S X i v x2 x3 J hv hfix hJ σ hσ
  exact inducedByPoint_galois_equivariant hM1 hM3 X E i v x2 x3 hv hfix J hJ hσ
end PadicSections.G.LocalCurveModels
