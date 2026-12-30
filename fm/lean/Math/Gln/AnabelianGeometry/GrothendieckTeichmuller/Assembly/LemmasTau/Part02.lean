import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem apply_minpoly_of_one {m B K L} [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L)
    {p : ∀ (K : Type) [Field K], (K →+* ℂ) → ℕ → K[X] → Prop} (h : One p) (ι : K →+* ℂ) :
    p K ι s.d (minpoly K s.α) := by
  have hi : IsIntegral K s.α := by
    by_contra hn
    have := s.hd.2.2
    rw [minpoly.eq_zero hn] at this
    simp at this
  exact h K ι s.d _ s.hd.1 (minpoly.monic hi) (minpoly.irreducible hi) s.hd.2.2 s.spl

theorem forget_comp_up {Z I : Type} [TopologicalSpace Z] (τ : C(Z, PlaneConfiguration I)) :
    (fg Function.Embedding.some).comp (PuncturedLineFamily.up τ) = (mk.comp τ).comp (PuncturedLineFamily.pr τ) := by
  ext w; rfl

theorem eq_one_of_gmap_pr_and_up_eq_one (b : Base) {Z I : Type} [TopologicalSpace Z] [Finite I] [Nontrivial I]
    (τ : C(Z, PlaneConfiguration I)) {w : PuncturedLineFamily τ} {g : G (PuncturedLineFamily τ)} (hg : g ∈ P w w) (h1 : profinitePathMap (PuncturedLineFamily.pr τ) g = 1)
    (h2 : profinitePathMap (PuncturedLineFamily.up τ) g = 1) : g = 1 :=
  (b.fp Z I τ w w).injOn hg (P.one w) (by simp [h1, h2])

theorem eq_one_of_gmap_inc_eq_one (b : Base) {I : Type} [Finite I] [Nontrivial I] (a : PlaneConfiguration I) {w : PuncturedLine a}
    {g : G (PuncturedLine a)} (hg : g ∈ P w w) (h : profinitePathMap (inc a) g = 1) : g = 1 :=
  (b.ex I a w w).injOn hg (P.one w) (by simp [h])

theorem deltaClauseSix_holds : deltaClauseSix := by
  intro b th K _ ι d f h1 h2 h3 h4 h5 D y a g hg g1
  obtain ⟨n1, n2, n3, τ, υ, e, -, -, -, e0, e1, e2⟩ := th K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨p, hp, rfl⟩ := hg
  have hp' := mem_Pi.1 hp
  change profinitePathMap a.f0 p = 1 at g1
  rw [e0, profinitePathMap_comp, profinitePathMap_comp] at g1
  have k0 := eq_one_of_gmap_inc_eq_one b _ (P.map _ (P.map _ hp')) g1
  refine ⟨?_, fun g2 => ?_⟩
  · change profinitePathMap _ (profinitePathMap a.f1 p) = 1
    rw [e1, profinitePathMap_comp, ← profinitePathMap_comp (fg _), forget_comp_up, profinitePathMap_comp, k0, map_one]
  · have g2' : profinitePathMap a.f1 p = 1 := g2
    rw [e1, profinitePathMap_comp] at g2'
    have k1 := eq_one_of_gmap_pr_and_up_eq_one b τ (P.map _ hp') k0 g2'
    refine ⟨?_, g2, mem_Pi.2 (P.map _ hp'), ?_⟩
    · change profinitePathMap a.f0 p = 1
      rw [e0, profinitePathMap_comp, profinitePathMap_comp, k0, map_one]
    · change profinitePathMap _ (profinitePathMap a.f2 p) = 1
      rw [profinitePathMap_comp] at k1
      rw [e2, profinitePathMap_comp, ← profinitePathMap_comp (fg _), forget_comp_up, profinitePathMap_comp, k1, map_one]

theorem lXF_holds : lXF := by
  intro b xh th K _ ι d f h1 h2 h3 h4 h5 D y a I _ g φ hl hr p hp h0
  obtain ⟨n1, n2, n3, τ, υ, e, t1, t2, t3, e0, e1, e2⟩ := th K ι d f h1 h2 h3 h4 h5 D y a
  have hp' := mem_Pi.1 hp
  have g0 : profinitePathMap a.f0 p = 1 := congrArg Prod.fst h0
  have g1 : profinitePathMap a.f1 p = 1 := congrArg (fun x => x.2.1) h0
  have g2 : profinitePathMap a.f2 p = 1 := congrArg (fun x => x.2.2) h0
  rw [e0, profinitePathMap_comp, profinitePathMap_comp] at g0
  rw [e1, profinitePathMap_comp] at g1
  rw [e2, profinitePathMap_comp] at g2
  have k0 := eq_one_of_gmap_inc_eq_one b _ (P.map _ (P.map _ hp')) g0
  have k1 := eq_one_of_gmap_pr_and_up_eq_one b τ (P.map _ hp') k0 g1
  rw [profinitePathMap_comp] at k1
  have k2 := eq_one_of_gmap_pr_and_up_eq_one b υ (P.map _ hp') k1 g2
  let v : PuncturedLineFamily υ → I → ℂ := fun w i =>
    ι (g i).1 * w.1.2 + ι (g i).2.1 * w.1.1.1.2 + (g i).2.2.eval₂ ι w.1.1.1.1.1
  have hv : ∀ w, Function.Injective (v w) := by
    intro w i j hij
    by_contra hne
    refine xh K ι d f h1 h2 h3 h4 h5 D (g i - g j) w.1.1.1.1.1 w.1.1.1.2 w.1.2
      ((natDegree_sub_le _ _).trans (max_le (hl.1 i) (hl.1 j))) (hl.2 i j hne) ?_ ?_ ?_ ?_
    · rintro ⟨x, hx, e⟩; exact w.1.1.1.1.2 ⟨⟨x, hx⟩, e⟩
    · intro _ _ h hh e; exact w.1.1.2 ⟨⟨h, hh⟩, by rw [t1, e]⟩
    · intro _ l hl e; exact w.2 ⟨⟨l, hl⟩, by rw [t2, e]⟩
    · simp only [v] at hij
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub]
      linear_combination hij
  have cv : Continuous v := continuous_pi fun i => by
    refine Continuous.add (by fun_prop) (((g i).2.2.continuous_eval₂ ι).comp (by fun_prop))
  have : φ = (mk.comp ⟨fun w => ⟨v w, hv w⟩, cv.subtype_mk _⟩).comp e := by
    ext z
    obtain ⟨c, hc, ec⟩ := hr z
    rw [ec]
    refine congrArg mk (Subtype.ext ?_)
    rw [hc]; funext i
    simp only [v, ContinuousMap.coe_mk, (t3 z).1, (t3 z).2.1, (t3 z).2.2, fv]
    ring
  rw [this, profinitePathMap_comp, k2, map_one]

theorem deltaClauseSeven_holds : deltaClauseSeven := by
  intro hs xf x1 m B K L _ _ _ s D y a a' ty
  obtain ⟨u, v⟩ := x1 m B K L s D y a a' ty
  obtain ⟨l0, l1, l2⟩ := apply_minpoly_of_one s hs s.i D
  have k : ∀ p p', IsPartnerForAllForms s D p p' → ee s.E (a.Φ p) = a'.Φ p' := fun p p' h =>
    Prod.ext (h _ _ _ _ l0 a.rep.1 a'.rep.1) (Prod.ext (h _ _ _ _ l1 a.rep.2.1 a'.rep.2.1)
      (h _ _ _ _ l2 a.rep.2.2 a'.rep.2.2))
  refine ⟨Set.Subset.antisymm ?_ ?_, fun I _ g φ φ' hl hr hr' p hp p' hp' e => ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨p', hp', h⟩ := u p hp
    exact ⟨p', hp', (k p p' h).symm⟩
  · rintro _ ⟨p', hp', rfl⟩
    obtain ⟨p, hp, h⟩ := v p' hp'
    exact ⟨_, ⟨p, hp, rfl⟩, k p p' h⟩
  · obtain ⟨q, hq, h⟩ := u p hp
    have := apply_minpoly_of_one s xf s.σ D y a' I g φ' hl hr' (q⁻¹ * p') (mul_mem (inv_mem hq) hp')
      (by rw [map_mul, map_inv, ← e, k p q h, inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [h I g φ φ' hl hr hr', this]

end PadicSections.GrothendieckTeichmullerTheory.X
