import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements

open NumberField Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
variable {K : Type} [Field K] [NumberField K] {f : Form K} {S : Finset (Pl K)} {a : Sys K}

theorem rep (hf : Par f S a) : ∃ (g : Form K) (L : (K →+* ℂ) → Multiset ℂ), g.n = f.n ∧ HasIsobaricInfinitesimalCharacter₂ a L ∧ (∀ v x, Sat v f.φ x → Sat v g.φ x) ∧
    ∀ τ, HasInfinitesimalCharacter τ g.φ (L τ) ∧ ∀ l, HasInfinitesimalCharacter τ f.φ l → l = L τ := by
  obtain ⟨g, n, -, s, i⟩ := s_ExactTransfers_St_rep K f
  obtain ⟨L, h, e⟩ := (exact_transfers_aux_one K).2.2.2.1 g a (S.eventually_cofinite_notMem.mono fun v hv => s v _ (hf v hv))
  exact ⟨g, L, n, h, s, fun τ => ⟨(i τ).1.elim fun l x => e τ l x ▸ x, fun l x => e τ l ((i τ).2 l x)⟩⟩

theorem forms (api : LocalRootRules K) (w : CompletedRiemannHypothesisSystems K) : CompletedRiemannHypothesisForms K := fun f S a hf => by
  have y : ∀ v x, Sat v f.φ x → (⟨1, fun _ => f, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters v x := fun v x h => ⟨fun _ => x, fun _ => h, by simp⟩
  obtain ⟨wa, sat⟩ := api.sat _ a ⟨fun _ => rfl, S.eventually_cofinite_notMem.mono fun v hv => y v _ (hf v hv)⟩
  obtain ⟨g, L, n, hL, -, i⟩ := rep hf
  have c : ∀ τ, (L τ).card = f.n := fun τ => (Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (i τ).1).trans n
  obtain ⟨T, W⟩ := w a L wa hL
  have d : ∀ v, (lr a v).card ≤ f.n := fun v => by
    obtain ⟨Y, ⟨-, h⟩, r⟩ := api.full a wa
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨u, hu, b, hb, e⟩ := (S.eventually_cofinite_notMem.and h).exists
    refine (r v).1.trans_eq ?_
    rw [← (hf u hu).1, e]
    simp [RealIsobaricSum.rank, Multiset.card_sum, (hb _).1]
  obtain ⟨H, u, m, dH, pf, eu, hm, -⟩ := G.std hf
  have C : Completes f.n S T fun s => H s / G.pol (Multiset.replicate m u) s := by
    obtain ⟨b, μ, N, ε, Λ, M, h3, h4, h5, h6, h7, h8, h9⟩ := W
    refine ⟨lr a, μ, N, ε, Λ, fun v _ => ⟨d v, b v⟩, ?_, h3, h4, h5, h6, h7, h8, fun s hs => ?_⟩
    · have := congrArg Multiset.card M
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_sum, c, Finset.sum_const, Finset.card_univ, smul_eq_mul, Embeddings.card K ℂ] at this
      omega
    have p : HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr a v) (qs v.1 s))⁻¹) (H s / G.pol (Multiset.replicate m u) s) := by
      convert eu s hs using 4 with v; exact sat _ _ (y _ _ (hf _ v.2))
    have e := (h9 s (by linarith)).unique ((S.hasProd fun v => (eulerFactorPolynomial (lr a v) (qs v s))⁻¹).mul_compl p)
    have n1 := G.prod_eulerFactor_ne_zero (S := S) (fun v _ => b v) (s := s) (by linarith)
    rw [Multiset.prod_map_mul] at e ⊢
    rw [div_eq_iff (mul_ne_zero (G.pow_ne h4 _) (mul_ne_zero (G.imaginaryAxisPolynomial_ne_zero T (by linarith)) (G.pol_ne T (by linarith)))), Finset.prod_inv_distrib] at e
    rw [loc, mul_left_comm, e, mul_assoc, mul_inv_cancel_left₀ n1, mul_comm]
  obtain rfl := G.Completes.poles C dH (fun s hs => pf.2.2 s hs.ge) fun _ _ => rfl
  exact ⟨L, _, hL, fun τ => ⟨c τ, (i τ).2⟩, W, fun v => ⟨d v, fun x h => sat v x (y v x h)⟩,
    hm.imp (fun h => by simp [h]) fun h => ⟨u, by simp [h.1], h.2⟩, _, eu, C⟩

theorem s_ends : St_ends := fun K _ _ api w => by
  refine ⟨forms api w, fun pr f g S a b A B hf hg hA hB => ?_, fun ex s f m r S u h => ?_⟩
  · obtain ⟨f', A', -, hA', sf, i⟩ := rep hf
    obtain ⟨g', B', -, hB', sg, j⟩ := rep hg
    obtain rfl := (exact_transfers_aux_one K).1 _ _ _ _ hA hA' .rfl
    obtain rfl := (exact_transfers_aux_one K).1 _ _ _ _ hB hB' .rfl
    obtain ⟨Y, -, un, s, l⟩ := pr f' g'
    have e : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (ten (a v) (b v)) := S.eventually_cofinite_notMem.mono fun v hv => s v _ _ (sf v _ (hf v hv)) (sg v _ (hg v hv))
    obtain ⟨wa, sat⟩ := api.sat Y _ ⟨un, e⟩
    exact ⟨w _ _ wa ⟨Y, e, fun τ => l τ _ _ (i τ).1 (j τ).1⟩, fun v x y hx hy => sat v _ (s v x y (sf v x hx) (sg v y hy))⟩
  · obtain ⟨Y, -, un, l⟩ := (ex s f fun i => S.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv i⟩).2 m r
    have e := S.eventually_cofinite_notMem.mono fun v hv => l v _ (h v hv)
    obtain ⟨wa, sat⟩ := api.sat Y _ ⟨un, e⟩
    obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y _ e
    exact ⟨(w _ L wa hL).elim fun T W => ⟨L, T, hL, W⟩, fun v U x => sat v _ (l v U x)⟩

end GeneralLinearForms.Link.Y
