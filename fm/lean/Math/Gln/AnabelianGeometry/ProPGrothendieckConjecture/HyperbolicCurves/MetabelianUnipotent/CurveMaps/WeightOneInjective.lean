import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.BigOrKernelPreserving
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.RankOfFamily

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem eq_zero_of_weightOne_of_form_eq_zero {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {c} (w : A.HasWeight₂ ⊤ 1 c) (z : A.bz 1 c = 0) : c = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := weightsZeroAndOne_holds p X Y.odd _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, hb⟩ := exists_eq_sum_mul_of_wv Y.odd ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1 (fun i => (he i).1) (fun i => (hl i).1) un w
  have s := (cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ .univ (fun i => (hl i).1.1) b).2
  rw [show ∑ i, b i • l i = c from funext fun u => by simpa using (hb u trivial).symm, z] at s
  have := coefficient_eq_zero_of_values_sum_eq_zero Y.odd A li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) b fun V => by simpa [(hl _).2] using (congrFun s V).symm
  exact funext fun u => by simp [hb u trivial, this]
theorem weightOne_sub_of_isInjectiveLinearOnHoms {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {u} (q : IsInjectiveLinearOnHoms A A u) {l} (w : A.HasWeight₂ ⊤ 1 l) : A.HasWeight₂ ⊤ 1 (u l - l) := by
  have z0 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) (⊤ : Subgroup Q) 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  have u0 : u 0 = 0 := by simpa using (q.1 0 z0).2.2 1 0 z0
  have a := (q.1 l w.1).1
  refine ⟨⟨a.1, a.2.1.sub w.1.2.1, rfl, fun v m v' m' => ⟨by simp, ?_⟩⟩, nearOne_mono (nearOne_and q.2 w.2) fun s ⟨k, k'⟩ κ g v m => ?_⟩
  · simp only [Pi.sub_apply, (a.2.2.2 v m v' m').2, (w.1.2.2.2 v m v' m').2]; ring
  obtain ⟨k1, k2⟩ := k κ κ g g l w.1
  have := (q.1 (X.res s • l) ⟨continuousOn_const, (galoisExtendCompletion_continuous _).comp_continuousOn w.1.2.1, rfl, fun v m v' m' => ⟨by simp, by
    simp only [Pi.smul_apply, (w.1.2.2.2 v m v' m').2, Pi.one_apply, one_mul]
    exact map_add (galoisExtendCompletion _) _ _⟩⟩).2.2 (zC p (X.χ s) ^ 1) 0 z0
  rw [add_zero, u0, add_zero, k2, ← show l ∘ κ = zC p (X.χ s) ^ 1 • X.res s • l from funext fun v => k' κ g v trivial, k1] at this
  rw [Pi.sub_apply, Pi.sub_apply, k' κ g v m, show u l (κ v) = _ * _ from congrFun this v, ← mul_sub]
  exact congrArg _ (map_sub (galoisExtendCompletion _) _ _).symm
theorem u1c_of (kt : NonhyperellipticGenusSixCondition) (bd : NonscalarActionConsequence) (rz : TwistedCanonicalSystemsSameRatios) (t7 : T7) (t8 : T8) (t9 : T9) : U1c := by
  rintro p _ Y S₀ O h x hs ch X A tg nc rfl nh h6 u uq ub nb hz l zl
  by_contra ne
  obtain ⟨i, hi⟩ : ∃ i ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    by_contra! n
    refine nb ⟨∅, Set.finite_empty, fun s _ κ ⟨g, μ, g', t⟩ ψ d => ⟨1, fun c z => ⟨0, fun v m => ?_⟩⟩⟩
    obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ g g'
    rw [show ψ.1 = 1 from funext fun v => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 h x hs).2.2.1 _ _ _ _ z zl (funext fun i => n i ψ d)).1 trivial] at z
    simp [t.2 c z v m]
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  have r3 : 3 ≤ r := by
    have := Fintype.card_le_of_surjective (Sum.elim e ![i, i.swap]) fun j => by
      by_cases a : j = i
      · exact ⟨.inr 0, a.symm⟩
      by_cases b : j = i.swap
      · exact ⟨.inr 1, b.symm⟩
      obtain ⟨k, hk⟩ := (en.2 j).2 ⟨a, b⟩
      exact ⟨.inl k, hk⟩
    simp at this
    omega
  obtain ⟨S, fS, tu⟩ := t7 p Y S₀ _ h x hs ch X A tg nc rfl u r i e en uq ub
  obtain ⟨δ, -, ⟨ψ, d1, d2⟩, d3⟩ := bd p Y S₀ _ h x hs ch X A tg nc rfl Y S₀ A u tg nc nh h6 uq nb r i e S en fS hi
  obtain ⟨ζ, ξ, ζ', ξ', n, t1, t2, e1, e2, b1, b2, b3, b4, l1, l2⟩ := t8 p Y S₀ _ h x hs ch X A tg nc rfl u r i e S en uq tu (fun l w => sub_eq_zero.1 (eq_zero_of_weightOne_of_form_eq_zero tg (weightOne_sub_of_isInjectiveLinearOnHoms uq w) (hz l w.1))) ⟨l, zl, ne⟩ _
    (bigImageGeneric_holds p Y S₀ _ h x hs ch r i e (A.GaloisInducedAutomorphisms S) ψ ⟨(d3 ψ d1 d2).1, hasMaximalConjugationSpan_of_subset (Set.image_mono fun κ o => by exact ⟨o.1.imp fun s k => ⟨k.1, k.2.1⟩, o.2⟩) (d3 ψ d1 d2).2⟩)
  have T := t9 p Y S₀ _ h x hs ch X A tg nc rfl (kt p Y S₀ _ h x hs ch X A tg nc rfl nh h6) r i e S
  have tr : ∀ a b : CharacterSpace₂ p (⊤ : Subgroup Y.Q), b.1 = a.1⁻¹ → Tr a → Tr b := fun a b e t => t.imp fun m o v k => by rw [e, Pi.inv_apply, inv_pow, o v k, inv_one]
  exact n (rz p Y S₀ _ h x hs ch X A tg nc rfl nh h6 ζ ξ _ ⟨t1, _, trivial, b1.1⟩ ⟨t2, _, trivial, b2.1⟩ (fun _ _ => .rfl) (T ζ ξ en r3 fS t1 t2 b1 b2 l1)
    (e1 ▸ e2 ▸ T ζ' ξ' en r3 fS (tr _ _ e1 t1) (tr _ _ e2 t2) b3 b4 l2))
end ProPGrothendieck.HyperbolicCurves
