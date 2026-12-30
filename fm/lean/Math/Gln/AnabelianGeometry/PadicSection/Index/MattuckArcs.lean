import Gln.AnabelianGeometry.PadicSection.Index.MattuckDefs
import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.FromDivisibility

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.CurvePlaceCharts Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (pt_up pt_up_over pt_up_inj)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)

namespace Arcs

theorem mem_of_sum_mem {Q R C E : Type} [Fintype Q] [Monoid R] [Field C] [AddCommGroup E]
    [Module C E] {χ : Q → R →* C} (hχ : Function.Injective χ) {v : Q → E} {T : Submodule C E}
    (h : ∀ x, ∑ q, χ q x • v q ∈ T) (q : Q) : v q ∈ T := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff T _).1 fun φ hφ => ?_
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom R C).comp χ hχ)
    (fun q => φ (v q)) (funext fun x => ?_) q
  simpa [mul_comm] using (Submodule.mem_dualAnnihilator φ).1 hφ _ (h x)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y) {YC : Cv ℂ_[p]}
  {ι : Y.F →+* YC.F} (hι : IsConstExt (PadicAlgCl p) ℂ_[p] ι) {Z : Place (PadicAlgCl p) Y.F}
  {u y : Y.F} {pl : ℂ_[p] → Place ℂ_[p] YC.F}

theorem trace_mem_points {H : Subgroup M.Γ} [Fintype (M.Γ ⧸ H)] {x : J Y}
    (hx : ∀ δ ∈ H, aJ (M.ρ δ) x = x) : ∑ q : M.Γ ⧸ H, aJ (M.ρ q.out) x ∈ M.points := fun γ => by
  rw [map_sum]
  refine Fintype.sum_bijective (γ • ·) (MulAction.bijective γ) _ _ fun q => ?_
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul H (γ * q.out)
  rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, hδ, M.galoisAction_divisorClass_mul, M.galoisAction_divisorClass_mul, hx δ δ.2]

theorem exists_field (u y : Y.F) : ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p),
    FiniteDimensional ℚ_[p] E ∧ ∀ δ : M.Γ, δ.1 ∈ E.fixingSubgroup → M.ρ δ u = u ∧ M.ρ δ y = y := by
  obtain ⟨s, hs, hle⟩ := (mem_nhds_subtype _ (1 : M.Γ) _).1 <|
    ((M.isModel.2.2 u).inter (M.isModel.2.2 y)).mem_nhds (x := 1) (by simp)
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) s).1 hs
  exact ⟨E, hE, fun δ hδ => hle (hEs hδ)⟩

open Polynomial in
theorem planeCoordinates_actPlace (h : Gd Z u y) (γ : M.Γ) : Gd (M.actPlace γ Z) (M.ρ γ u) (M.ρ γ y) := by
  let τ : PadicAlgCl p →+* PadicAlgCl p := γ.1
  have hev (P : (PadicAlgCl p)[X][X]) :
      aevalAeval (M.ρ γ u) (M.ρ γ y) (P.map (mapRingHom τ)) = M.ρ γ (aevalAeval u y P) := by
    have : (aevalAeval (R := PadicAlgCl p) (M.ρ γ u) (M.ρ γ y)).toRingHom.comp
        (mapRingHom (mapRingHom τ)) = (M.ρ γ).toRingHom.comp (aevalAeval u y).toRingHom := by
      refine ringHom_ext' (ringHom_ext (fun c => ?_) ?_) ?_ <;> simp [τ, M.map_algebraMap]
    exact RingHom.congr_fun this P
  refine ⟨by simpa using M.val_actPlace γ h.u0, by simpa using M.val_actPlace γ h.y0,
    (_root_.map_ne_zero _).2 h.ne, fun f => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := (M.ρ γ).surjective f
    obtain ⟨P, Q, hQ, hPQ⟩ := h.gen f
    exact ⟨P.map (mapRingHom τ), Q.map (mapRingHom τ), by rwa [hev, _root_.map_ne_zero],
      by rw [hev, hev, ← map_mul, hPQ]⟩
  · obtain ⟨G, hG, hG'⟩ := h.eqn
    refine ⟨G.map (mapRingHom τ), by rw [hev, hG, map_zero], ?_⟩
    have := map_mapRingHom_evalEval τ (derivative G) 0 0
    rw [map_zero] at this
    rwa [derivative_map, this, _root_.map_ne_zero]

theorem tendsto_algebraMap : Tendsto (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_algebraMap_padicAlgCl_padicComplex] using tendsto_norm_zero

theorem exists_val {f : Y.F} {b : ℂ_[p]} (h : Val (pt_up hι Z) (ι f) b) :
    ∃ a, algebraMap (PadicAlgCl p) ℂ_[p] a = b ∧ Val Z f a := by
  have hf : f ∈ Z.1 := by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_ord hι (pt_up_over hι Z), ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord]
    exact mem_place_of_val₈ h
  exact ⟨_, place_val_unique₃ (up_val hι Z f _ (val_vl_of_mem hf)) h, val_vl_of_mem hf⟩

theorem pull_cl (W Z : Place (PadicAlgCl p) Y.F) :
    pull ι (cl W Z) = cl (pt_up hι W) (pt_up hι Z) := by
  have h := (conormProperties_holds _ _ Y YC ι (AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension.adm hι)).1 _ _ _ (rep_cl_single_sub_single W Z)
    (AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension.pull_up hι _)
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ex_up, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
  exact eq_of_rep_of_rep h (rep_cl_single_sub_single _ _)

theorem exists_algebraic_arc (hZ : Gd Z u y) (hpl : IsChartAtPlace (ι u) (ι y) pl) :
    ∃ P : PadicAlgCl p → Place (PadicAlgCl p) Y.F,
      ∀ᶠ a in 𝓝 0, pt_up hι (P a) = pl (algebraMap _ _ a) := by
  refine Eventually.choice (r := fun a W => pt_up hι W = pl (algebraMap (PadicAlgCl p) _ a)) ?_
  filter_upwards [tendsto_algebraMap.eventually hpl.par] with a ha
  by_contra hn
  have hreg := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.not_over_iff_forall_mem hι _).1 fun W hW => hn ⟨W, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_up_eq hι hW).symm⟩
  have hu : u = algebraMap _ _ a := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_phi hι _ hreg).injective <|
    (place_val_unique₃ (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pt_phi_spec hι _ hreg u) ha).trans (AlgHom.commutes _ a).symm
  exact hZ.ne (by rw [hu, place_val_unique₃ (place_val_algebraMap Z a) (hu ▸ hZ.u0), map_zero])

theorem eventually_conjugate (hpl : IsChartAtPlace (ι u) (ι y) pl) {P : PadicAlgCl p → Place (PadicAlgCl p) Y.F}
    (hP : ∀ᶠ a in 𝓝 0, pt_up hι (P a) = pl (algebraMap _ _ a)) {u' y' : Y.F}
    {pl' : ℂ_[p] → Place ℂ_[p] YC.F} (hpl' : IsChartAtPlace (ι u') (ι y') pl') :
    ∀ᶠ a in 𝓝 0, ∀ γ : M.Γ, M.ρ γ u = u' → M.ρ γ y = y' →
      pt_up hι (M.actPlace γ (P a)) = pl' (algebraMap _ _ (γ.1 a)) := by
  obtain ⟨δ, hδ, huniq⟩ := hpl'.unq
  obtain ⟨hreg, d, hd, -⟩ := hpl.reg _ (mem_place_of_val₈ hpl.y0)
  have hy := hd.hasDerivAt.continuousAt.tendsto
  rw [vl_eq_of_val hpl.y0] at hy
  have hsmall : ∀ᶠ a : ℂ_[p] in 𝓝 0, ‖a‖ < δ := tendsto_norm_zero.eventually_lt_const hδ
  filter_upwards [hP, tendsto_algebraMap.eventually
    (hpl.par.and (hreg.and (hsmall.and (hy.eventually hsmall))))] with a ha
  rw [← ha]
  rintro ⟨hu, hy, hua, hya⟩ γ rfl rfl
  obtain ⟨a', ha', hu⟩ := exists_val hι hu
  rw [RingHom.injective _ ha'] at hu
  obtain ⟨b, hb, hy⟩ := exists_val hι (val_vl_of_mem hy)
  exact huniq _ _ _ (up_val hι _ _ _ (M.val_actPlace γ hu)) (up_val hι _ _ _ (M.val_actPlace γ hy))
    (by rwa [norm_algebraMap_padicAlgCl_padicComplex, norm_padicAlgCl_algEquiv, ← norm_algebraMap_padicAlgCl_padicComplex]) (by rwa [norm_algebraMap_padicAlgCl_padicComplex, norm_padicAlgCl_algEquiv, ← norm_algebraMap_padicAlgCl_padicComplex, hb])

theorem eventually_sum_mem (hι : IsConstExt (PadicAlgCl p) ℂ_[p] ι) (hZ : Gd Z u y)
    (hpl : IsChartAtPlace (ι u) (ι y) pl) {H : Subgroup M.Γ} [Fintype (M.Γ ⧸ H)]
    (hH : ∀ δ ∈ H, M.ρ δ u = u ∧ M.ρ δ y = y) {ch : M.Γ → ℂ_[p] → Place ℂ_[p] YC.F}
    (hch : ∀ γ, IsChartAtPlace (ι (M.ρ γ u)) (ι (M.ρ γ y)) (ch γ)) :
    ∀ᶠ a : PadicAlgCl p in 𝓝 0, (∀ δ ∈ H, δ.1 a = a) →
      ∑ q : M.Γ ⧸ H, cl (ch q.out (algebraMap _ _ (q.out.1 a))) (ch q.out 0) ∈
        M.points.map (pull ι) := by
  obtain ⟨P, hP⟩ := exists_algebraic_arc hι hZ hpl
  have hfix : ∀ᶠ a in 𝓝 0, ∀ δ ∈ H, δ.1 a = a → M.actPlace δ (P a) = P a := by
    filter_upwards [hP, eventually_conjugate M hι hpl hP hpl] with a ha h δ hδ hδa
    exact pt_up_inj hι (by rw [h δ (hH δ hδ).1 (hH δ hδ).2, hδa, ha])
  have hconj := eventually_all.2 fun q : M.Γ ⧸ H => eventually_conjugate M hι hpl hP (hch q.out)
  have hact (γ : M.Γ) (V W) : aJ (M.ρ γ) (cl V W) = cl (M.actPlace γ V) (M.actPlace γ W) :=
    placeDifferenceClass_of_semi (M.semi γ) (M.tr_actPlace γ V) (M.tr_actPlace γ W)
  filter_upwards [hfix, hconj] with a hfixa hconja ha
  refine ⟨_, trace_mem_points M (H := H) (x := cl (P a) (P 0)) fun δ hδ => ?_, ?_⟩
  · rw [hact, hfixa δ hδ (ha δ hδ), hfix.self_of_nhds δ hδ (map_zero _)]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hact, pull_cl hι, hconja q _ rfl rfl, hconj.self_of_nhds q _ rfl rfl, map_zero, map_zero]

end Arcs

open Arcs in
theorem tangent_mem_span {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)
    {YC : Cv ℂ_[p]} {ι : Y.F →+* YC.F} (hι : IsConstExt (PadicAlgCl p) ℂ_[p] ι) {g : ℕ}
    {c : (Fin g → ℂ_[p]) → J YC} (hc : IsGroupChart ℂ_[p] c)
    (hsmooth : ∀ (u y : YC.F) pl, IsChartAtPlace u y pl → ∃ v, HasTangent c (fun a => cl (pl a) (pl 0)) v)
    {Z : Place (PadicAlgCl p) Y.F} {u y : Y.F} (hZ : Gd Z u y) {pl : ℂ_[p] → Place ℂ_[p] YC.F}
    (hpl : IsChartAtPlace (ι u) (ι y) pl) {v : Fin g → ℂ_[p]}
    (hv : HasTangent c (fun a => cl (pl a) (pl 0)) v) :
    v ∈ Submodule.span ℂ_[p] (rationalTangents c M.Γ (M.points.map (pull ι))) := by
  obtain ⟨E, _, hE⟩ := exists_field M u y
  let H := E.fixingSubgroup.subgroupOf M.Γ
  have := H.quotient_finite_of_isOpen (E.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  have := Fintype.ofFinite (M.Γ ⧸ H)
  have hcharts (γ : M.Γ) : ∃ ch w, IsChartAtPlace (ι (M.ρ γ u)) (ι (M.ρ γ y)) ch ∧
      HasTangent c (fun a => cl (ch a) (ch 0)) w ∧ (γ ∈ H → w = v) := by
    by_cases hγ : γ ∈ H
    · exact ⟨pl, v, by rwa [(hE γ hγ).1, (hE γ hγ).2], hv, fun _ => rfl⟩
    · obtain ⟨ch, -, hch⟩ := placeChartsExist_holds YC _ _ _ (good_at_place_constantExtension hι _ _ _ (planeCoordinates_actPlace M hZ γ))
      obtain ⟨w, hw⟩ := hsmooth _ _ _ hch
      exact ⟨ch, w, hch, hw, fun h => absurd h hγ⟩
  choose ch w hch hw hwv using hcharts
  let χ (q : M.Γ ⧸ H) : E →* ℂ_[p] :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).comp (q.out.1.toAlgHom.comp E.val).toRingHom
  have hχ (q x) : χ q x = algebraMap (PadicAlgCl p) ℂ_[p] (q.out.1 x) := rfl
  have hinj : Function.Injective χ := fun q q' h => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    exact fun x => q.out.1.symm_apply_eq.2
      ((algebraMap (PadicAlgCl p) ℂ_[p]).injective (DFunLike.congr_fun h x)).symm
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul H 1
  rw [← hwv δ δ.2, ← one_mul δ.1, ← hδ]
  refine mem_of_sum_mem hinj (v := fun q => w q.out) (fun x => Submodule.subset_span ?_) _
  refine ⟨fun t => ∑ q, cl (ch q.out (t * χ q x)) (ch q.out 0), ?_, ?_⟩
  · simpa using (hc.sum Finset.univ fun q : M.Γ ⧸ H =>
      HasChartDeriv.comp_linear (hw q.out) (.toSpanSingleton ℂ_[p] (χ q x))).hasTangent
  · have hx : Tendsto (· * x.1) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 0)).mul_const x.1
    filter_upwards [hx.eventually (eventually_sum_mem M hι hZ hpl (H := H) hE hch)] with t h ht
    have ht' (γ : M.Γ) : γ.1 t = t := ht γ γ.2
    simp only [map_mul, ht'] at h
    exact h fun δ hδ => congrArg (t * ·) (hδ x)

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
