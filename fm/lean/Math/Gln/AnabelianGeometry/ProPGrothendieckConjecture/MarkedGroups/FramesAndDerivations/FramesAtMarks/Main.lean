import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.FrameForEachMark
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.AnnihilatingPolynomial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
attribute [local instance 100] LieRing.ofAssociativeRing
open Polynomial in
theorem symbolCalculus_of (l1 : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.L1) (ca : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.CappedFrameExists) (si : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.SymbolsDifferByInnerDerivations) : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.SymbolCalculus := by
  intro p _ X M hg
  obtain ⟨A, L, ψ, r, h, S, ⟨⟨-, sψ⟩, -⟩, hS, sq, sd⟩ := exists_frame_for_each_mark ca M hg
  obtain ⟨nn, ⟨e₁, he₁⟩, sp, hm, -⟩ := l1 p A _ L
  obtain ⟨e, rfl⟩ := Finsupp.mapDomain_surjective sψ e₁
  obtain ⟨a, ha⟩ := exists_end_ev_eq_commutator e
  have he : ∀ c (f : (syA L.e ψ _ (h c)).F), IsKilledByIteratedDifferences (X := syA L.e ψ _ (h c)) ⊤ 2 f → f 1 = 0 → eu (X := syA L.e ψ _ (h c)) e f = f := fun c f b o =>
    have b' : IsKilledByIteratedDifferences (X := A) ⊤ 2 f := ⟨b.1, b.2⟩
    (framesAtMarks_euA L.e ψ _ (h c) e f b').trans (he₁ f b' o)
  have hb : ∀ c w k f, IsKilledByIteratedDifferences (X := syA L.e ψ _ (h c)) ⊤ k f → ev ((S c).T (a w)) f = ev ((S c).T w) (eu (X := syA L.e ψ _ (h c)) e f) - eu (X := syA L.e ψ _ (h c)) e (ev ((S c).T w) f) := fun c w k f b => by
    have := (S c).ad (ha w) b
    rwa [(hS c).1, show Finsupp.mapDomain (MonoidHom.id X.E) e = e from Finsupp.mapDomain_id] at this
  have up : ∀ m, (· 0) '' M.SymbolsOfDegree m = L.D m := fun m => Set.ext fun δ => (Iff.trans ⟨fun ⟨s, ⟨w, b⟩, o⟩ => o ▸ ⟨⟨w, ((sq _ _ _).1 b 0).1⟩, ((sq _ _ _).1 b 0).2⟩, fun ⟨⟨w, b⟩, d⟩ => by
    have n : (∏ k ∈ Finset.range m, (Polynomial.X - C (k : ℚ_[p]))).eval (m : ℚ_[p]) ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.2 fun k u => by simpa [sub_eq_zero] using (Finset.mem_range.1 u).ne'
    have k := symbol_inv_eval_smul_aeval _ a (he 0) (hb 0) b d n
    choose s s1 s2 using fun c => exists_sy_and_hs unipotent_an_holds unipotent_k0_holds _ m (Submodule.smul_mem _ (eval (m : ℚ_[p]) (∏ k ∈ Finset.range m, (Polynomial.X - C (k : ℚ_[p]))))⁻¹ (aeval_prod_X_sub_C_mem_wordsOfOrderAtLeast _ a (he c) (hb c) w m) 1)
    exact ⟨Fin.cons δ fun c => s c.succ, ⟨_, (sq _ _ _).2 (Fin.cases ⟨k, d⟩ fun c => ⟨by rw [map_smul]; exact s1 c.succ, (s2 c.succ).2⟩)⟩, rfl⟩⟩ (sd m δ).symm)
  have bk : ∀ {m m' s s' w w' v}, M.CappedLeadingTerms w m s → M.CappedLeadingTerms w' m' s' → (∀ f, HasGeometricDecay f → ev v f = ev w' (ev w f) - ev w (ev w' f)) → M.CappedLeadingTerms v (m + m') (br s s') := fun {m m' δ δ' w w' v} b b' o => (sq _ _ _).2 fun c => by
    obtain ⟨s, d⟩ := (sq _ _ _).1 b c
    obtain ⟨s', d'⟩ := (sq _ _ _).1 b' c
    refine ⟨Sy_iff_ev_eq_rightDifferenceAction.2 fun f u i => ?_, fun i => sub_mem (dw_mem_freeAlgebraHomogeneousPart (X := syA L.e ψ _ (h c)) d (d' i)) (add_comm m' m ▸ dw_mem_freeAlgebraHomogeneousPart (X := syA L.e ψ _ (h c)) d' (d i))⟩
    obtain ⟨a, b⟩ := word_lowers_level_and_dual_derivation unipotent_an_holds s d (k := m' + 1) u
    obtain ⟨a', b'⟩ := word_lowers_level_and_dual_derivation unipotent_an_holds s' d' (k := m + 1) (unipotent_mono u le_rfl (by omega))
    rw [(S c).br o u, Pi.sub_apply, Sy_iff_ev_eq_rightDifferenceAction.1 s' _ a, Sy_iff_ev_eq_rightDifferenceAction.1 s _ a', b _ (d' i), b' _ (d i), br, map_sub]
    rfl
  refine ⟨⟨fun B b => ?_, fun m => ⟨⟨0, (sq _ _ _).2 fun c => ⟨Sy_iff_ev_eq_rightDifferenceAction.2 fun f _ i => by simp [eval_eq_wordEvalLinearMap], fun _ => zero_mem _⟩⟩, fun σ ⟨w, b⟩ => ⟨fun σ' ⟨w', b'⟩ x => ⟨w + x • w', (sq _ _ _).2 fun c => ?_⟩,
    fun m' σ' ⟨w', b'⟩ => let ⟨v, o⟩ := k0_b5 unipotent_an_holds w' w; ⟨v, bk b b' o⟩, hm m _ ((up m).le ⟨σ, ⟨w, b⟩, rfl⟩), fun c => ⟨(si p X M).2 m σ ⟨w, b⟩ c, fun i => ⟨(b c i).1, ?_⟩⟩⟩⟩⟩,
    by simpa only [up] using nn, ?_, fun i => ?_⟩
  · obtain ⟨s, o, z⟩ := (up 0).ge (sp B b)
    convert o with c i
    obtain ⟨u, n, y⟩ := (si p X M).2 0 s o c
    rw [GeneratorSpanPower, pow_zero] at n
    obtain ⟨u, rfl⟩ := Submodule.mem_one.1 n
    rw [y, show s 0 = _ from z, LieRing.of_associative_ring_bracket, Algebra.commutes, sub_self, add_zero]
  · obtain ⟨s, d⟩ := (sq _ _ _).1 b c
    obtain ⟨s', d'⟩ := (sq _ _ _).1 b' c
    refine ⟨Sy_iff_ev_eq_rightDifferenceAction.2 fun f u i => ?_, fun i => add_mem (d i) (Submodule.smul_mem _ x (d' i))⟩
    rw [map_add, map_smul, k0_ev_add, Pi.add_apply, Pi.smul_apply, Sy_iff_ev_eq_rightDifferenceAction.1 s f u, Sy_iff_ev_eq_rightDifferenceAction.1 s' f u]
    simp
  · obtain ⟨s, d⟩ := (sq _ _ _).1 b c
    obtain ⟨δ, u, v, y⟩ := unipotent_gc_holds p _ m _ ⟨⟨_, s⟩, d⟩
    exact sub_eq_zero.1 (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds p _ m _ (fun i => sub_mem (d i) (u.2 i)) v) ▸ y i
  · rintro _ ⟨m, m', -, σ, ⟨w, b⟩, σ', ⟨w', b'⟩, rfl⟩
    obtain ⟨v, o⟩ := k0_b5 unipotent_an_holds w' w
    exact ⟨_, v, ⟨_, _, o⟩, bk b b' o⟩
  · obtain ⟨P, n, z⟩ := exists_polynomial_ev_aeval_eq_zero ha (i + 2)
    have : ∀ᶠ m : ℕ in atTop, ¬P.IsRoot m := Nat.cofinite_eq_atTop ▸ Nat.cast_injective.tendsto_cofinite.eventually (eventually_cofinite_not_isRoot n)
    refine this.mono fun m o s ⟨w, b⟩ => ⟨_, Sy_iff_ev_eq_rightDifferenceAction.2 fun f u j => ?_, (sq _ _ _).2 fun c => ⟨symbol_inv_eval_smul_aeval _ a (he c) (hb c) ((sq _ _ _).1 b c).1 (fun i => (b c i).1) o, fun i => (b c i).1⟩⟩
    rw [eval_eq_wordEvalLinearMap, map_smul, ← eval_eq_wordEvalLinearMap, z w f u]
    simp
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
