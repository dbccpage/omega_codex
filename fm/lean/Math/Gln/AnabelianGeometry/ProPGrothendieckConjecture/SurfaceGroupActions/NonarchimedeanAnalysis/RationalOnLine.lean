import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AnalyticDeterminant

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem exists_matrix_injective_and_dual_vectors {C n : Type} [Field C] [Fintype n] (S : Set C) (hS : S.Nonempty) (J : C → Submodule C (n → C)) :
    ∃ (r : ℕ) (P : Matrix (Fin r) n C) (v : Fin r → C → n → C), (∃ t ∈ S, ∀ x ∈ J t, P.mulVec x = 0 → x = 0) ∧
      ∀ t ∈ S, (∀ x ∈ J t, P.mulVec x = 0 → x = 0) → ∀ a, v a t ∈ J t ∧ P.mulVec (v a t) = Pi.single a 1 := by
  obtain ⟨t0, h0, hmin⟩ := (measure fun t => Module.finrank C (J t)).wf.has_min S hS
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (Module.finBasis C (J t0)).equivFun.toLinearMap
  have key : ∀ a t, ∃ x, t ∈ S → (∀ x ∈ J t, g x = 0 → x = 0) → x ∈ J t ∧ g x = Pi.single a 1 := by
    intro a t
    by_cases h : t ∈ S ∧ ∀ x ∈ J t, g x = 0 → x = 0
    · have hi : Function.Injective (g.domRestrict (J t)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        exact fun x hx => Subtype.ext (h.2 x x.2 hx)
      have h1 := LinearMap.finrank_le_finrank_of_injective hi
      have h2 : ¬ Module.finrank C (J t) < Module.finrank C (J t0) := hmin t h.1
      obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm h1 (by simpa using h2))).1 hi (Pi.single a 1)
      exact ⟨x, fun _ _ => ⟨x.2, hx⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv using key
  refine ⟨_, LinearMap.toMatrix' g, v, ⟨t0, h0, fun x hx h => ?_⟩, ?_⟩
  · rw [LinearMap.toMatrix'_mulVec] at h
    have := LinearMap.congr_fun hg ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, h, LinearEquiv.coe_coe] at this
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 this.symm)
  · simp only [LinearMap.toMatrix'_mulVec]
    exact fun t ht h a => hv a t ht h

theorem eq_span_range_smul_of_mulVec_eq_single {C n : Type} [Field C] [Fintype n] {r : ℕ} (J : Submodule C (n → C)) (P : Matrix (Fin r) n C) (v : Fin r → n → C) (d : C) (hd : d ≠ 0)
    (h : ∀ x ∈ J, P.mulVec x = 0 → x = 0) (hv : ∀ a, v a ∈ J ∧ P.mulVec (v a) = Pi.single a 1) : J = Submodule.span C (Set.range fun a => d • v a) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have : x - ∑ a, P.mulVec x a • v a = 0 := by
      refine h _ (J.sub_mem hx (J.sum_mem fun a _ => J.smul_mem _ (hv a).1)) ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, (hv _).2]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [sub_eq_zero.1 this]
    refine Submodule.sum_mem _ fun a _ => ?_
    have : P.mulVec x a • v a = (P.mulVec x a / d) • (d • v a) := by rw [smul_smul, div_mul_cancel₀ _ hd]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    exact J.smul_mem _ (hv a).1

theorem rational_on_line_of_gaussNormOnDisc : GaussNormOnDisc → ApproximationGlues → GluingOverCover → DiscDomainNormalFormMaximumPrinciple → ApproximablePairStatement → ApproximableIsRational → MeromorphicOnLineIsRational := by
  intro hgv hglu hcov hmx hid hex p _ C _ _ _ _ _ hp n _ S J c hS hc h1 h2
  replace hgv := hgv p C hp
  replace hglu := hglu p C hp
  replace hcov := hcov p C hp
  replace hmx := hmx p C hp
  replace hid := hid p C hp
  replace hex := hex p C hp
  haveI : ∀ x : C, NeBot (𝓝[≠] x) := by
    letI : NontriviallyNormedField C := ⟨⟨(p : C)⁻¹, by
      rw [norm_inv, hp, inv_inv]; exact_mod_cast (Fact.out : p.Prime).one_lt⟩⟩
    exact fun x => NormedField.nhdsNE_neBot x
  obtain ⟨r, P, v, ⟨t0, ht0, hT0⟩, hv⟩ := exists_matrix_injective_and_dual_vectors S hS.nonempty J
  have main : ∀ (S : Set C) (J : C → Submodule C (n → C)) (v : Fin r → C → n → C) (c : C), Dense S → c ≠ 0 →
      (∀ t ∈ S, (∀ x ∈ J t, P.mulVec x = 0 → x = 0) → ∀ a, v a t ∈ J t ∧ P.mulVec (v a t) = Pi.single a 1) →
      Cov (fun W => IsKernelOfAnalyticMatrix J (W ∩ S)) (closedBall 0 ‖c‖) →
      nowhereOrCofinitelyOn S (fun t => ∀ x ∈ J t, P.mulVec x = 0 → x = 0) (fun (q : Fin r × n) t => v q.1 t q.2) (closedBall 0 ‖c‖) := by
    rintro S J v c hS hc hv ⟨Y, hY, hY'⟩
    refine hcov _ _ (gluesAlongCircles_nowhereOrCofinitelyOn hS _ _ (fun a c F h => (hgv a c h).1 F) hglu) ⟨{(0, c)}, ∅, by simp, by simpa using hc, by ext; simp⟩
      ⟨Y, fun W hW => ⟨(hY W hW).1, ?_⟩, hY'⟩
    exact nowhereOrCofinitelyOn_of_isKernelOfAnalyticMatrix J P _ v (fun a b ha hb => (((hmx W (hY W hW).1).2.2.2 S hS).2 a b ha hb).imp_right And.left)
      (fun a b => hid S W a b hS (hY W hW).1) hv (hY W hW).2
  have g1 := main S J v c hS hc hv h1
  have g2 := nowhereOrCofinitelyOn_compl_ball_of_inv (S := S) (T := fun t => ∀ x ∈ J t, P.mulVec x = 0 → x = 0) (v := fun (q : Fin r × n) t => v q.1 t q.2) hc
    (main _ (fun t => J t⁻¹) (fun a t => v a t⁻¹) c⁻¹ (dense_inv hS) (inv_ne_zero hc) (fun t ht => hv _ ht) h2)
  have g3 := (gluesAlongCircles_nowhereOrCofinitelyOn hS _ _ (fun a c F h => (hgv a c h).1 F) hglu).2.2 _ _ 0 c {0} hc g2 g1 disjoint_compl_left
    (fun t ht => ⟨by simpa using ht.2, by simpa using ht.1⟩)
  rw [Set.inter_eq_right.2 ball_subset_closedBall, Set.compl_union_self] at g3
  obtain ⟨Z, hZ, hZ'⟩ := g3.resolve_left fun h => h t0 ⟨trivial, ht0⟩ hT0
  simp only [Set.univ_inter] at hZ hZ'
  choose s hs hs' using fun q => hex _ _ (hS.sdiff_finset Z) (hZ' q)
  choose k hk using fun q : Fin r × n => Finset.dvd_prod_of_mem (fun q => (s q).denom) (Finset.mem_univ q)
  refine ⟨Z, r, fun a i => (s (a, i)).num * k (a, i), fun t ht => ?_⟩
  have hd : (∏ q, (s q).denom).eval t ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun q _ => hs q t ht
  rw [eq_span_range_smul_of_mulVec_eq_single (J t) P (fun a => v a t) _ hd (hZ t ht) (hv t ht.1 (hZ t ht))]
  congr 2
  ext a i
  have e : v a t i = (s (a, i)).num.eval t / (s (a, i)).denom.eval t := hs' (a, i) t ht
  have e2 := hs (a, i) t ht
  rw [Pi.smul_apply, e, hk (a, i), eval_mul, eval_mul, smul_eq_mul]
  field_simp
end ProPGrothendieck.SurfaceActionLimitTower.A
