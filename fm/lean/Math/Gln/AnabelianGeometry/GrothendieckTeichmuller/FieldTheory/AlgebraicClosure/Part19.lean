import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem tw_symm {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : ℂ ≃+* ℂ}
    {t : X ≃ X'} {A : Set C(X, ℂ)} {A' : Set C(X', ℂ)} (h : CarriesFunctionsAlong τ t A A') :
    CarriesFunctionsAlong τ.symm t.symm A' A := by
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ := h.2 f' hf'
    exact ⟨f, hf, fun x => by rw [eq_comm, RingEquiv.symm_apply_eq, ← e]; simp⟩
  · obtain ⟨f', hf', e⟩ := h.1 f hf
    exact ⟨f', hf', fun x => by rw [eq_comm, RingEquiv.symm_apply_eq, ← e]; simp⟩

private theorem twist_back (h2 : R2) {X X' Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y'] {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {O O'} (h : ConjugateVarietyPair τ t O O') (p' : C(Y', X'))
    (hp : IsFiniteCovering p') : ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, X)) (ψ : Y ≃ Y'),
      CjC τ t O O' p p' ψ := by
  obtain ⟨Y, _, p, ψ, c⟩ := h2 X' Y' X τ.symm t.symm O' O p' ⟨h.r, h.l, tw_symm h.tw⟩ hp
  refine ⟨Y, _, p, ψ.symm, c.r, c.l, fun y => ?_, tw_symm c.tw⟩
  have := c.projComm (ψ.symm y)
  rw [Equiv.apply_symm_apply] at this
  rw [this, Equiv.apply_symm_apply]

private def pr (S : Set ℂ) (g : ℂ[X][X]) :
    C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}, Lf S) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

private theorem to_roots (c1 : C1) (c2 : C2) {S S' : Set ℂ} {Y : Type} [TopologicalSpace Y]
    (p : C(Y, Lf S)) (hp : IsFiniteCovering p) (i : C(Lf S', Lf S)) (hi : ∀ z, (i z).1 = z.1) (f : C(Y, ℂ))
    (g : ℂ[X][X]) (hf : ∀ y, g.evalEval (p y).1 (f y) = 0) {x : Lf S'} {k : G (Lf S')}
    (hk : k ∈ P x x) {r s : Y} (hr : p r = i x) (hs : p s = i x) (m : MovesInCover p (profinitePathMap i k) r s)
    (a b : {w : Lf S' × ℂ // g.evalEval w.1.1 w.2 = 0}) (ha : a.1 = (x, f r))
    (hb : b.1 = (x, f s)) : MovesInCover (pr S' g) k a b := by
  let q : C({w : Lf S' × Y // i w.1 = p w.2}, Lf S') :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let n : C({w : Lf S' × Y // i w.1 = p w.2}, Y) :=
    ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  let l : C({w : Lf S' × Y // i w.1 = p w.2}, {w : Lf S' × ℂ // g.evalEval w.1.1 w.2 = 0}) :=
    ⟨fun w => ⟨(w.1.1, f w.1.2), by
        have := hf w.1.2
        rwa [← w.2, hi] at this⟩,
      continuous_induced_rng.2 (q.continuous.prodMk (f.continuous.comp n.continuous))⟩
  have hq := (c2 _ _ _ p i hp q fun _ => rfl).1
  obtain ⟨w, ⟨hw, η, hη, e⟩, -⟩ := c1 _ _ q hq ⟨(x, r), hr.symm⟩ x k hk
  have hw' : w.1.1 = x := hw
  have e1 : p.comp n = i.comp q := ContinuousMap.ext fun w => w.2.symm
  have m2 : MovesInCover p (profinitePathMap i k) r w.1.2 :=
    ⟨profinitePathMap n η, P.map n hη, by rw [← profinitePathMap_comp, e1, profinitePathMap_comp, e]⟩
  have hws : w.1.2 = s :=
    (c1 _ _ p hp r (i x) (profinitePathMap i k) (by rw [hr]; exact P.map i hk)).unique
      ⟨by rw [← w.2, hw'], m2⟩ ⟨hs, m⟩
  have ea : a = l ⟨(x, r), hr.symm⟩ := Subtype.ext ha
  have eb : b = l w := Subtype.ext (by rw [hb, ← hw', ← hws]; rfl)
  have e2 : (pr S' g).comp l = q := rfl
  exact ⟨profinitePathMap l η, by rw [ea, eb]; exact P.map l hη, by rw [← profinitePathMap_comp, e2, e]⟩

private theorem forget {K I : Type} [Field K] (ι : K →+* ℂ) (S : I ↪ K) (jj : Fin 2 ↪ I)
    (h0 : S (jj 0) = 0) (h1 : S (jj 1) = 1) : ∃ i : C(PuncturedLine (cf ι S), PuncturedLine a01), (∀ z, (i z).1 = z.1) ∧
      (fg jj.optionMap).comp (inc (cf ι S)) = (inc a01).comp i := by
  have e : ∀ k, (cf ι S).1 (jj k) = a01.1 k := by
    intro k
    fin_cases k
    · simp [cf, a01, h0]
    · simp [cf, a01, h1]
  refine ⟨⟨fun z => ⟨z.1, fun ⟨k, hk⟩ => z.2 ⟨jj k, (e k).trans hk⟩⟩,
    continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, ContinuousMap.ext fun z => ?_⟩
  change mk (forgetConfiguration jj.optionMap (lineToConf _ z)) = mk (lineToConf a01 _)
  congr 1
  refine Subtype.ext (funext fun o => ?_)
  cases o with
  | none => rfl
  | some k => exact e k

private theorem inc_pt {K I : Type} [Field K] (ι : K →+* ℂ) (S : I ↪ K) (u : K)
    (x : PuncturedLine (cf ι S)) (hx : x.1 = ι u) : ∃ a : Option I ↪ K, inc (cf ι S) x = pt ι a := by
  have e : ι ∘ (fun o : Option I => o.elim u S) = fun o : Option I => o.elim x.1 (cf ι S).1 := by
    funext o
    cases o with
    | none => exact hx.symm
    | some k => rfl
  have hi : Function.Injective (fun o : Option I => o.elim u S) :=
    Function.Injective.of_comp (f := ι) (by rw [e]; exact elim_inj _ x)
  refine ⟨⟨_, hi⟩, ?_⟩
  change mk (lineToConf _ x) = mk _
  congr 1
  exact Subtype.ext e.symm

private theorem profinitePathMap_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (h : IsHomeomorph f) : Function.Injective (profinitePathMap f) := by
  let k : C(Y, X) := ⟨(h.homeomorph f).symm, (h.homeomorph f).symm.continuous⟩
  have e : k.comp f = ContinuousMap.id X :=
    ContinuousMap.ext fun x => (h.homeomorph f).symm_apply_apply x
  refine Function.LeftInverse.injective (g := profinitePathMap k) fun g => ?_
  rw [← profinitePathMap_comp, e, gmap_id_apply]

private theorem map_ev {K : Type} [Field K] (ι : K →+* ℂ) (g : K[X][X]) (z : ℂ) :
    (g.map (mapRingHom ι)).map (evalRingHom z) = g.map (eval₂RingHom ι z) := by
  rw [Polynomial.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  simp [eval_map]

private theorem root_mem {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (g : K[X][X])
    (hg : g.Monic) (u : K) (y : ℂ) (h : (g.map (mapRingHom ι)).evalEval (ι u) y = 0) :
    ∃ r, y = ι r := by
  rw [← map_evalRingHom_eval, map_ev] at h
  have e : g.map (eval₂RingHom ι (ι u)) = (g.map (evalRingHom u)).map ι := by
    rw [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun a => ?_
    simp
  rw [e] at h
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits (g.map (evalRingHom u))).mem_range_of_isRoot
    (hg.map _).ne_zero h
  exact ⟨r, hr.symm⟩

private theorem norm_poly (hn : GaloisAlgebraFact7) {S : Set ℂ} (hS : S.Finite) {Y : Type} [TopologicalSpace Y]
    (p : C(Y, Lf S)) (hp : IsFiniteCovering p) (f : C(Y, ℂ)) (hf : f ∈ PolynomialIntegralFunctions kk p) :
    ∃ q : ℂ[X][X], q.Monic ∧ BivariateSubfieldCondition kk q ∧ (∀ y, q.evalEval (p y).1 (f y) = 0) ∧
      ∀ x : Lf S, (q.map (evalRingHom x.1)).Separable ↔ Set.InjOn f (p ⁻¹' {x}) := by
  obtain ⟨q, hq, hc, h⟩ := hn S Y p hS hp kk (Or.inr rfl) f hf Set.univ isClopen_univ
  have h' := fun x => h x (hp.2 x).toFinset (fun r => by simp)
  refine ⟨q, hq, hc, fun y => ?_, fun x => ?_⟩
  · rw [← map_evalRingHom_eval, h', eval_prod]
    exact Finset.prod_eq_zero (i := y) (by simp) (by simp)
  · rw [h', separable_prod_X_sub_C_iff']
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun H a ha b hb => H a ha b hb, fun H a ha b hb e => H ha hb e⟩

theorem lTR1_holds : lTR1 := by
  intro pul c1 c2 c3 nl fill hm r2 l1 rtc nrm rng desc _ j σ B E τ t F pre tr hτ el Γ _ _ _ _ ρ
  have hS : (Set.range a01.1).Finite := el.1
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  obtain ⟨Y', _, p', e, hp', he, hρ⟩ := c3 _ Γ ρ (nl _ hS).1
  obtain ⟨Y, _, p, ψ, cc⟩ := twist_back r2 ((l1 τ).2.1 _ _ t F el).1 p' hp'
  have hk : Set.range a01.1 ⊆ kk := by
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact kk.zero_mem
    · exact kk.one_mem
  obtain ⟨b⟩ := (nl _ hS).2.nonempty
  obtain ⟨f, hf, hfi⟩ := desc _ Y p hS cc.l hk b
  obtain ⟨f', -, hff⟩ := cc.tw.1 f ((rng _ Y p hS cc.l kk).2.2.2 hf)
  obtain ⟨q, hq, hc, hz, hsep⟩ := norm_poly nrm hS p cc.l f hf
  obtain ⟨q0, hq0, rfl, hs0⟩ := pul j q hq hc
  obtain ⟨I, _, S, ⟨i0, h0⟩, ⟨i1, h1⟩, sj, sσ, T⟩ := tr q0 hq0 (hs0 _ ((hsep b).2 hfi))
  have hz' : ∀ y, (q0.map (mapRingHom σ)).evalEval (p' y).1 (f' y) = 0 := by
    intro y
    obtain ⟨y, rfl⟩ := ψ.surjective y
    have e1 : σ = (τ : ℂ →+* ℂ).comp j := RingHom.ext fun c => (hτ c).symm
    have := map_mapRingHom_evalEval (τ : ℂ →+* ℂ) (q0.map (mapRingHom j)) (p y).1 (f y)
    rw [hz, map_zero, Polynomial.map_map, mapRingHom_comp, ← e1] at this
    rw [hff, cc.projComm, el.2.1]
    exact this
  have hne : i0 ≠ i1 := fun h => by rw [h, h1] at h0; exact one_ne_zero h0
  let jj : Fin 2 ↪ I := ⟨![i0, i1], by
    intro a b h; fin_cases a <;> fin_cases b
    exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]⟩
  obtain ⟨i, hi, ei⟩ := forget j S jj h0 h1
  obtain ⟨i', hi', ei'⟩ := forget σ S jj h0 h1
  obtain ⟨u, hu⟩ := (Set.finite_range S).exists_notMem
  let x1 : PuncturedLine (cf j S) := ⟨j u, fun ⟨k, h⟩ => hu ⟨k, j.injective h⟩⟩
  let x1' : PuncturedLine (cf σ S) := ⟨σ u, fun ⟨k, h⟩ => hu ⟨k, σ.injective h⟩⟩
  have hx : (i x1).1 = j u := hi x1
  have htx : t (i x1) = i' x1' := Subtype.ext (by rw [el.2.1, hx, hτ, hi'])
  refine ⟨u, i x1, hx, fun g hg g' hgg => ?_⟩
  obtain ⟨g1, hg1, rfl⟩ := (fill _ _ i (Set.finite_range _) hi x1 x1).1 hg
  have inj : Set.InjOn f (p ⁻¹' {i x1}) := (hsep _).1 (by rw [map_ev, hx]; exact sj x1)
  obtain ⟨r, hr⟩ := ψ.surjective (e (i' x1', 1))
  have ovr : ∀ y, p y = i x1 ↔ p' (ψ y) = i' x1' := fun y => by
    rw [cc.projComm, ← htx, t.apply_eq_iff_eq]
  have pr' : p' (ψ r) = i' x1' := by rw [hr, he]
  have hpr := (ovr r).2 pr'
  obtain ⟨s, ⟨hps, m⟩, -⟩ := c1 _ _ p cc.l r (i x1) _ (by rw [hpr]; exact hg)
  have mF := (el.2.2 _ _ _ hg).2 Y Y' p p' ψ cc r s hpr hps m
  have rt : ∀ y, p y = i x1 → (q0.map (mapRingHom j)).evalEval (j u) (f y) = 0 := fun y h => by
    rw [← hx, ← h]; exact hz y
  have rt' : ∀ y, p' y = i' x1' → (q0.map (mapRingHom σ)).evalEval x1'.1 (f' y) = 0 :=
    fun y h => by rw [← hi', ← h]; exact hz' y
  obtain ⟨r0, hr0⟩ := root_mem j q0 hq0 u _ (rt r hpr)
  obtain ⟨s0, hs0⟩ := root_mem j q0 hq0 u _ (rt s hps)
  obtain ⟨n, hn, en⟩ := to_roots c1 c2 p cc.l i hi f _ hz hg1 hpr hps m
    ⟨(x1, f r), rt r hpr⟩ ⟨(x1, f s), rt s hps⟩ rfl rfl
  obtain ⟨n', hn', en'⟩ := T u u r0 s0 _ _ ⟨(x1', f' (ψ r)), rt' _ pr'⟩
    ⟨(x1', f' (ψ s)), rt' _ ((ovr s).1 hps)⟩ rfl hr0 rfl hs0
    rfl ((hff r).trans (by rw [hr0, hτ])) rfl ((hff s).trans (by rw [hs0, hτ])) n hn
  have e1 : rp j S q0 = (inc _).comp (pr _ _) := rfl
  have e2 : rp σ S q0 = (inc _).comp (pr _ _) := rfl
  rw [e1, e2, profinitePathMap_comp, profinitePathMap_comp, en] at en'
  have hg1' : profinitePathMap (pr _ _) n' ∈ P x1' x1' := P.map (pr _ _) hn'
  obtain ⟨a, ha⟩ := inc_pt j S u x1 rfl
  have forgetAux := pre.forgetAux _ _ jj.optionMap a a _ (by rw [← ha]; exact P.map (inc _) hg1)
  rw [en', ← profinitePathMap_comp, ei', profinitePathMap_comp, ← profinitePathMap_comp _ _ g1, ei, profinitePathMap_comp, hgg] at forgetAux
  have eg := profinitePathMap_injective _ hm forgetAux
  obtain ⟨s', ⟨hs', m'⟩, -⟩ := c1 _ _ p' hp' (ψ r) (i' x1') _ (by rw [pr']; exact P.map i' hg1')
  have m2 := to_roots c1 c2 p' hp' i' hi' f' _ hz' hg1' pr' hs' m'
    ⟨(x1', f' (ψ r)), rt' _ pr'⟩ ⟨(x1', f' s'), rt' _ hs'⟩ rfl rfl
  have cov := rtc _ _ (Set.finite_range (cf σ S).1) (hq0.map (mapRingHom σ))
    (fun z h => by rw [map_ev]; exact sσ ⟨z, h⟩) (pr _ _) fun _ => rfl
  have u1 := (c1 _ _ _ cov ⟨(x1', f' (ψ r)), rt' _ pr'⟩ x1' _ hg1').unique ⟨rfl, m2⟩
    ⟨rfl, n', hn', rfl⟩
  have u2 : f' s' = f' (ψ s) := congrArg (fun w => w.1.2) u1
  obtain ⟨s2, rfl⟩ := ψ.surjective s'
  rw [hff, hff] at u2
  have u3 : s2 = s := inj ((ovr s2).2 hs') hps (τ.injective u2)
  obtain ⟨⟨y, c⟩, hc⟩ := e.surjective (ψ s)
  rw [u3, eg, hr, ← hc] at m'
  rw [hr, ← hc] at mF
  simpa using (hρ _ _ _ _ _ m').symm.trans (hρ _ _ _ _ _ mF)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
