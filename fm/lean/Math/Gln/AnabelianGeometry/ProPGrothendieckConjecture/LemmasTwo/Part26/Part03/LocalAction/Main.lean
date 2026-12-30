import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem modelProfiniteGroup_of_tameGenerator (_ : ProPGrothendieck.HyperbolicCurves.NonabelianMapGeometricIff) (sq : CenterlessWithSurfaceGroupLayers) : ModelProfiniteGroup := by
  rintro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs πk lo E' _ _ _ _ φ π' φc φs φk φπ ⟨W, _, _, _, X, θ, i₀, cvX, ic, is, ik, iθ⟩
  subst φπ
  have hp : p.Prime := Fact.out
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨a, b, sf⟩ := (sq p g Ω P M h p2 gn mc).2 ⊤ p hp
  have : CompactSpace (⊤ : OpenSubgroup P).toSubgroup := isCompact_iff_compactSpace.1 (⊤ : OpenSubgroup P).isClosed.isCompact
  obtain ⟨Y, r, -, rc, rs, rk, -⟩ := proPQuotientCocyclesPass_holds p _ _ a b p2 sf
  let q : P →* Y.Q := r.comp ((MonoidHom.id P).codRestrict _ fun _ => trivial)
  have qc : Continuous q := rc.comp (continuous_id.subtype_mk _)
  have qs : Function.Surjective q := fun y => (rs y).elim fun d o => ⟨d, o⟩
  have kn := T1.M.proPKernel_top_eq_map_maxProPUnramifiedKernel mc
  have qk : q.ker = (MaxProPUnramifiedKernel M ∅ p).map h := by
    rw [← kn, B.ProPQuotientKernel, B.st_lq]
    exact le_antisymm (fun d o => Subgroup.mem_map.2 ⟨⟨d, trivial⟩, rk.le o, rfl⟩) (Subgroup.map_le_iff_le_comap.2 fun e o => rk.ge o)
  have gh : HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) := ⟨mc.1, qc.comp mc.2.1, qs.comp mc.2.2.1, by
    rw [← MonoidHom.comap_ker, qk]
    exact Subgroup.comap_map_eq_self (mc.2.2.2.1.trans_le (sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩))⟩
  obtain ⟨j', jc', ji', pk', je⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.E.exists_injective_quotient_hom_ker_eq_range mc.2.2.1 qc qs jc ji φc φs (gh.2.2.2 ▸ φk) πk
  have lo' : Lo ι (q.comp h) j' π' := lo.imp fun S o γ a b => let ⟨e, c, d⟩ := o γ a b
    ⟨φ e, c, fun u => (d u).imp fun v w => ⟨w.1, by simp only [MonoidHom.comp_apply, je, w.2, map_mul, map_inv]⟩⟩
  have pc' : Continuous π' := (φc.isClosedMap.isQuotientMap φc φs).continuous_iff.2 πc
  have ps' : Function.Surjective π' := .of_comp (g := φ) πs
  have ge := map_eq_one_iff_mem_ge θ π' i₀ iθ
  obtain ⟨x, y, n⟩ := mvN Y.sf
  obtain ⟨x', hx⟩ := is (j' x)
  obtain ⟨y', hy⟩ := is (j' y)
  obtain ⟨Q, _, _, _, _, hX, mcX⟩ := mobius_exists_group_of_complete_curve (p := p) cvX ⟨⟨x', (ge x').1 (hx ▸ pk'.ge ⟨x, rfl⟩)⟩, ⟨y', (ge y').1 (hy ▸ pk'.ge ⟨y, rfl⟩)⟩, fun o => n (ji' (by
    have : i₀ (x' * y' * x'⁻¹ * y'⁻¹) = 1 := ik.ge ⟨_, (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp).le o, rfl⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy] at this
    rw [map_mul, map_mul]
    exact mul_inv_eq_one.1 (by rw [mul_inv_rev, ← mul_assoc]; exact this)))⟩
  obtain ⟨t, ht⟩ := cvX.1
  obtain ⟨J, hJ, rfl, cm⟩ := mod_iso p2 Y mcX ht θ ι gh j' π' i₀ jc' ji' pk' lo' ic is ik iθ
  have : MeasureValuedCocycles.Pf P := {}
  obtain ⟨F, _, _, pf, i, ψ, xt, gm, lk, cp⟩ := exists_model_of_curve_group p2 mcX ht θ ι J hJ mc π' i₀ pc' ps' ic is ik iθ
  obtain ⟨R, hR, -⟩ := mc_base_change_of_constants p2 mcX ht θ ι J hJ mc.1
  have ey : ∀ y, ψ (i y) = φ (j y) := mc.2.2.1.forall.2 fun u => by
    rw [cp u (R u) (hR u), ← je]
    exact (cm u (R u) (hR u)).symm
  refine ⟨F, _, _, pf, i, π'.comp ψ, xt, gm, lk, fun e e' o => ?_⟩
  obtain ⟨d, hd⟩ : ψ e' * (φ e)⁻¹ ∈ j'.range := pk' ▸ (show π' (ψ e' * (φ e)⁻¹) = 1 by
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.2 o.symm)
  obtain ⟨d, rfl⟩ := qs d
  rw [je] at hd
  refine ⟨d, fun y z z' a a' => ?_⟩
  have k : φ (j ((d * z * d⁻¹)⁻¹ * z')) = 1 := by
    have a2 : φ (j z') = ψ e' * φ (j y) * (ψ e')⁻¹ := by
      rw [← ey z', a', map_mul, map_mul, map_inv]
      exact congrArg (fun w => ψ e' * w * (ψ e')⁻¹) (ey y)
    have a1 : φ (j z) = φ e * φ (j y) * (φ e)⁻¹ := by rw [a, map_mul, map_mul, map_inv]
    simp only [map_mul, map_inv, a1, a2, hd]
    group
  obtain ⟨u, m, e⟩ := φk.le k
  rw [kn]
  exact ⟨u, m, ji e⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
