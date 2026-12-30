import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.HolomorphicFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateIdeal

namespace AbsoluteGrothendieck.HolonomyTower.Nice
open AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_coeff_res_onL_eq {CC : Type} [NontriviallyNormedField CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (hβ : ∀ l, ∃ c, β 1 (Pi.single l 1) = io c) (f : padicComplexPowerSeries p h)
    (I : Fin 2 →₀ ℕ) : ∃ c, coeff I (res (onL (m := 1) io β f)) = io c := by
  rw [coeff_res_eq_ite]
  split_ifs with hI
  swap
  · exact ⟨0, by simp⟩
  let S : Subring (PS 1 CC) := (MvPowerSeries.map (σ := Fin 2) io).range.comap resRingHom
  have hY : ∀ l, ((ex (m := 1) fun i => β i (Pi.single l 1)) - 1 : PS 1 CC) ∈ S := by
    intro l
    refine S.sub_mem ?_ S.one_mem
    obtain ⟨c, hc⟩ := hβ l
    refine ⟨ex (m := 1) ![0, c], ?_⟩
    rw [restrictionHom_apply, res_ex_eq]
    ext J
    rw [coeff_map, coeff_expSeries, coeff_expSeries, hc]
    simp [Fin.prod_univ_two]
  unfold onL
  rw [coeff_subst (onL_hs β)]
  refine finsum_induction (fun x => ∃ c, x = io c) ⟨0, by simp⟩ ?_ fun d => ?_
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp⟩
  · obtain ⟨g, hg⟩ : (d.prod fun l e => ((ex (m := 1) fun i => β i (Pi.single l 1)) - 1 : PS 1 CC) ^ e) ∈ S :=
      S.prod_mem fun l _ => S.pow_mem (hY l) _
    have h1 := congrArg (coeff I) hg
    rw [restrictionHom_apply, coeff_res_eq_ite, if_pos hI, coeff_map] at h1
    exact ⟨coeff d f * coeff I g, by rw [← h1, coeff_map, map_mul, smul_eq_mul]⟩

theorem pointsAreTangentData_holds₂ : PointsAreTangentData p := by
  refine ⟨fun M g m G c b w hP => pt_tan M hP, fun M g G c ζ b r hb hP hG => ?_⟩
  have hT := pt_tan (G := G) M hP
  have hO := leafCompatibility_at_point (G := G) M hP
  have hlin : ∀ i a, M.bt G c ![ζ] i a = ∑ l, G.io (GaussFieldAbelConverse.zc p (a l)) * M.bt G c ![ζ] i (Pi.single l 1) :=
    fun i => (hT.2.2 i).2.1
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  have hd : ∀ i, (M.at' G c ![ζ] ![-(b : ℤ)]).d i = (ex fun k => M.bt G c ![ζ] k (M.δ i)) - 1 := leafModule_d_eq_exp_sub_one M hT
  have hX := X_mem_span G.io_norm hlin hr (pointForm_linearIndependent M hP) M.δ M.δ_span
  refine ⟨fun i j => onL_mem G.io_norm hlin hr _ fun s hs => M.T_hol s hs i j,
    fun i => leafRestriction_zA_mem_Hl G.io_norm hlin hr _, fun k i => leafRestriction_zA_mem_Hl G.io_norm hlin hr _,
    fun i j I => exists_coeff_res_onL_eq G.io _ (fun l => ⟨_, pointForm_succ_single M G c ![ζ] 0 l⟩) _ I,
    theta_dK_eq_zero hO, dK_mem_W1 hO, theta_mem_leafCocycles hO, ?_, ?_, fun j k => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨u, -, hu⟩ := hX 1
    have h1 := congrArg resRingHom hu
    simp only [← hd, map_sum, map_mul, restrictionHom_apply, hc, mul_zero, Finset.sum_const_zero] at h1
    have h2 := congrArg (coeff (Finsupp.single (1 : Fin 2) 1)) h1
    rw [coeff_res_eq_ite] at h2
    simp [coeff_X] at h2
  · obtain ⟨u, hu, hu'⟩ := hX 0
    exact ⟨u, hu, by simp only [hd]; exact hu'.symm⟩
  · obtain ⟨u, hu⟩ := M.ρ_uni j k
    refine ⟨fun i => onL G.io (M.bt G c ![ζ]) (zA p (u i)), fun i => leafRestriction_zA_mem_Hl G.io_norm hlin hr _, fun l => ?_⟩
    have h1 := congrArg (fun x => onL G.io (M.bt G c ![ζ]) (zA p x)) (hu l)
    simp only [map_sum, map_mul, onL_sum, onL_mul] at h1
    refine h1.trans ?_
    split_ifs
    · rfl
    · rw [map_zero, onL_zero]

end
end AbsoluteGrothendieck.HolonomyTower.Nice
