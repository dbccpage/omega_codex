import Gln.AnabelianGeometry.PadicSection.Index.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.FromDivisibility

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.CurvePlaceCharts Filter Topology

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

theorem relIndex_points_ne_zero (M : GaloisModel Y) {YC : Cv ℂ_[p]} {ι : Y.F →+* YC.F}
    (hι : IsConstExt (PadicAlgCl p) ℂ_[p] ι) {U : AddSubgroup (J YC)}
    (hU : ∀ (u y : YC.F) pl, IsChartAtPlace u y pl → ∀ᶠ a in 𝓝 0, cl (pl a) (pl 0) ∈ U) :
    (U.comap (pull ι)).relIndex M.points ≠ 0 := by
  classical
  have := finiteIndex_of_isOpen_galois_subgroup M.Γ M.isOpen
  have hsemi (γ : M.Γ) : Semi (X := Y) (Y := Y) γ.1.toRingEquiv (M.ρ γ) := M.isModel.2.1 γ
  have hnear {𝓕 : Filter ℕ} {W : ℕ → Place ℂ_[p] YC.F} {Z} (h : Cvg 𝓕 W Z) :
      ∀ᶠ n in 𝓕, cl (W n) Z ∈ U := by
    obtain ⟨u, y, huy⟩ := placeIsSimplePointOfPlaneModel_holds YC Z
    obtain ⟨pl, rfl, hpl⟩ := placeChartsExist_holds YC Z u y huy
    obtain ⟨a, ha, hW⟩ := exists_tendsto_chart_of_cvg hpl h
    filter_upwards [hW, ha.eventually (hU u y pl hpl)] with n h1 h2
    rwa [h1]
  obtain ⟨up, -, hcl, hval, -⟩ := constantFieldExtension_holds Y ℂ_[p] YC ι hι
  obtain ⟨P⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_place (k := PadicAlgCl p) (F := Y.F)
  obtain ⟨u, y, huy⟩ := placeIsSimplePointOfPlaneModel_holds Y P
  let t : Y.F := algebraMap (RatFunc (PadicAlgCl p)) Y.F RatFunc.X
  obtain ⟨Δ, _, hΔ⟩ := exists_finiteIndex_fixes_finset_of_finite_orbit M.ρ (finite_orbit_of_model M.Γ Y M.ρ M.isModel) {t, u, y}
  have hP δ (hδ : δ ∈ Δ) :=
    descent_of_semilinear_fixed (local_ring_at_simple_point Y) huy (hsemi δ) (hΔ δ hδ u (by simp)) (hΔ δ hδ y (by simp))
  let φ : J Y →+ J YC ⧸ U := (QuotientAddGroup.mk' U).comp (pull ι)
  have hfin : (φ '' M.points).Finite := finite_image_of_hyperfilter_eventually_const _ _ fun x hx => by
    choose W hW hperm using fun n => classIsSumOfGenusPoints_holds Y _ P (x n) AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus
    choose Z hZ using fun m => descent_lim (C := ℂ_[p]) (τ := fun γ : M.Γ => γ.1.toRingEquiv) hsemi
      (fun N 𝓤 c hc hT => exists_tendsto_padicComplex_of_natDegree_minpoly_le (M.Γ.index * N) 𝓤 c hc fun n => (hT n).elim fun T hT =>
        (natDegree_minpoly_le_index_mul_card M.Γ (c n) T fun γ hγ => hT.2 ⟨γ, hγ⟩).trans (Nat.mul_le_mul_left _ hT.1))
      ι up hval Δ _ (hyperfilter ℕ) (fun n => W n m)
      (fun n => ⟨W n, fun δ hδ => hperm n _ _ (hsemi δ) (hP δ hδ) (hx n δ) m⟩) t
      (fun δ hδ => hΔ δ hδ t (by simp)) (AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension.adm (X := Y) (X' := YC) hι).2
    refine ⟨QuotientAddGroup.mk (∑ m, cl (Z m) (up P)),
      (eventually_all.2 fun m => hnear (hZ m)).mono fun n hn => QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    rw [hW n, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun m _ => ?_
    rw [hcl, ← cl_add_cl _ (Z m), add_sub_cancel_right]
    exact hn m
  have : Finite (M.points.map φ) := hfin.to_subtype
  rw [← QuotientAddGroup.ker_mk' U, AddMonoidHom.comap_ker, AddSubgroup.relIndex_ker]
  exact (Nat.card_pos (α := M.points.map φ)).ne'

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
