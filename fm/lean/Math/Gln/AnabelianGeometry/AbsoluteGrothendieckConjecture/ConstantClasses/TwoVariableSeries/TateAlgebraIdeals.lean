import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.GaussNormSlices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.TateAlgebraModules.IdempotentImageFree

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology Matrix
noncomputable section

section Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r ρ : ℝ}

def finsuppOneEquivNat : (Fin 1 →₀ ℕ) ≃ ℕ where
  toFun n := n 0
  invFun t := Finsupp.single 0 t
  left_inv n := Finsupp.ext fun i => by fin_cases i; simp
  right_inv t := by simp

theorem restr_iff (g : MvPowerSeries (Fin 1) K) :
    MvPowerSeries.IsRestricted (fun _ => ρ) g ↔ PowerSeries.IsRestricted ρ (MvPowerSeries.renameEquiv K finOneEquivUnit g) := by
  rw [PowerSeries.isRestricted_iff]
  have hcomp : (fun t : ℕ => ‖PowerSeries.coeff t (MvPowerSeries.renameEquiv K finOneEquivUnit g)‖ * ρ ^ t) ∘ finsuppOneEquivNat =
      fun n => ‖MvPowerSeries.coeff n g‖ * n.prod (fun _ e => ρ ^ e) := by
    funext n
    simp only [Function.comp_apply, coeff_rename1]
    rw [Finsupp.prod_fintype _ _ (fun i => by simp), Fin.prod_univ_one]
    have : Finsupp.single 0 (finsuppOneEquivNat n) = n := finsuppOneEquivNat.left_inv n
    rw [this]; rfl
  show Tendsto (fun n => ‖MvPowerSeries.coeff n g‖ * n.prod (fun _ e => ρ ^ e)) cofinite (𝓝 0) ↔ _
  rw [← hcomp]
  constructor
  · intro h
    have := h.comp finsuppOneEquivNat.symm.injective.tendsto_cofinite
    refine this.congr fun t => ?_
    simp
  · intro h; exact h.comp finsuppOneEquivNat.injective.tendsto_cofinite

def oneVariableTateAlgebraHom (ρ : ℝ) : polyradiusTateAlgebra K 1 (fun _ => ρ) →+* TT K ρ where
  toFun g := ⟨MvPowerSeries.renameEquiv K finOneEquivUnit g, (restr_iff (g : MvPowerSeries (Fin 1) K)).1 g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem oneVariableTateAlgebraHom_surjective (ρ : ℝ) : Function.Surjective (oneVariableTateAlgebraHom (K := K) ρ) := by
  intro f
  refine ⟨⟨(MvPowerSeries.renameEquiv K finOneEquivUnit).symm f, (restr_iff _).2 ?_⟩, Subtype.ext ?_⟩
  · rw [AlgEquiv.apply_symm_apply]; exact f.2
  · show MvPowerSeries.renameEquiv K finOneEquivUnit ((MvPowerSeries.renameEquiv K finOneEquivUnit).symm f) = f
    rw [AlgEquiv.apply_symm_apply]

theorem TT_pid [CompleteSpace K] {c : K} (hc : c ≠ 0) (h : ‖c‖ = ρ) : IsPrincipalIdealRing (TT K ρ) := by
  have hρ : 0 < ρ := h ▸ norm_pos_iff.mpr hc
  have := AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules.isPrincipalIdealRing_tateAlgebra_of_norm_eq c h hρ
  exact IsPrincipalIdealRing.of_surjective (oneVariableTateAlgebraHom (K := K) ρ) (oneVariableTateAlgebraHom_surjective ρ)

theorem conv_TT (hρ : 0 < ρ) (f : TT K ρ) : Conv ρ (f : PowerSeries K) := by
  have := (mem_TT (f : PowerSeries K)).1 f.2
  rwa [abs_of_pos hρ] at this

theorem g1_one (hρ : 0 < ρ) : g1 ρ (1 : PowerSeries K) = 1 := by
  rw [← (T2_C (K := K) one_pos hρ 1).2, map_one, ← map_one (kC (K := K)), (twoVarTate_planeConst_and_gaussNorm (K := K) one_pos hρ 1).2, norm_one]

theorem TT_unit_g1 (hρ : 0 < ρ) (f : TT K ρ) (h : IsUnit f) :
    g1 ρ (f : PowerSeries K) = ‖PowerSeries.constantCoeff (f : PowerSeries K)‖ := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have hfu : (f : PowerSeries K) * u = 1 := congrArg Subtype.val hu
  have h1 : g1 ρ (f : PowerSeries K) * g1 ρ (u : PowerSeries K) = 1 := by
    rw [← g1_mul hρ (conv_TT hρ f) (conv_TT hρ u), hfu, g1_one hρ]
  have hc : ‖PowerSeries.constantCoeff (f : PowerSeries K)‖ * ‖PowerSeries.constantCoeff (u : PowerSeries K)‖ = 1 := by
    rw [← norm_mul, ← map_mul, hfu, map_one, norm_one]
  have ha : ‖PowerSeries.constantCoeff (f : PowerSeries K)‖ ≤ g1 ρ (f : PowerSeries K) := by
    simpa using g1_le hρ (conv_TT hρ f) 0
  have hb : ‖PowerSeries.constantCoeff (u : PowerSeries K)‖ ≤ g1 ρ (u : PowerSeries K) := by
    simpa using g1_le hρ (conv_TT hρ u) 0
  have hB : 0 < ‖PowerSeries.constantCoeff (u : PowerSeries K)‖ := by
    rcases (norm_nonneg (PowerSeries.constantCoeff (u : PowerSeries K))).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hc; exact absurd hc zero_ne_one
  refine le_antisymm ?_ ha
  have : g1 ρ (f : PowerSeries K) * ‖PowerSeries.constantCoeff (u : PowerSeries K)‖ ≤
      ‖PowerSeries.constantCoeff (f : PowerSeries K)‖ * ‖PowerSeries.constantCoeff (u : PowerSeries K)‖ := by
    rw [hc, ← h1]; exact mul_le_mul_of_nonneg_left hb (g1_nonneg hρ.le _)
  exact le_of_mul_le_mul_right this hB

end Gauss
end
end AbsoluteGrothendieck.ConstantClassPlane
