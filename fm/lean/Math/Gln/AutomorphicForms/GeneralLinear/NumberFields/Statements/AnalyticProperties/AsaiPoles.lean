import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AnalyticProperties.FunctionalEquations

open NumberField Filter Complex RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.Link.G GeneralLinearForms.Twisted.Pol
open GeneralLinearForms.WhittakerExponentBound (ind)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Analytic
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem sat_free (L : LocalRootRules K) (π : CuspidalRep K) : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) := by
  have f := s_form K
  have e := (Level.mem f π).2.1.mono fun v h => FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) h
  have has : Has ⟨1, fun _ => π.form, 0⟩ (FunctorialLifts₂.sat π.form) := ⟨fun _ => rfl, e.mono fun v h => ⟨fun _ => FunctorialLifts₂.sat π.form v, fun _ => h, by simp⟩⟩
  refine e.mono fun v s => ?_
  rwa [(Factor.core f).roots, (L.sat _ _ has).2 v (FunctorialLifts₂.sat π.form v) ⟨fun _ => _, fun _ => s, by simp⟩]

theorem add_eq {σ : Gal(E/K)} (h2 : Module.finrank K E = 2) (hσ : σ ≠ 1) {π : CuspidalRep E} {Q Q' : Isobaric K} (h : IsAsai 1 π Q) (h' : IsAsai (-1) π Q') :
    ∀ᶠ v in cofinite, (Q + Q').roots v = ind E (fun w => ten (π.roots w) (π.roots (Hk.gal σ w))) v := by
  have := (s_SolubleTowerLemmas_St_q2 K E h2).1
  have G := separating_hecke_characters_galois_statement K E
  obtain ⟨T, hT⟩ := number_field_places_unramified_statement K E
  filter_upwards [T.eventually_cofinite_notMem, Extension.up (K := K) (h.and h')] with v hv s
  obtain ⟨W, rfl⟩ := (numberFieldPlaces_aux_holds K E).2.1 v
  obtain ⟨-, φ, hφ, -⟩ := G.frob W (hT W hv)
  have qg := quadratic_splitting_by_frobenius K E h2 W φ (hT W hv) hφ
  rw [Sum.roots_add, Pi.add_apply]
  by_cases e : φ = 1
  · obtain ⟨w, w', ne, a, d, d'⟩ := qg.1 e
    have u := (a w).2 (.inl rfl)
    have u' := (a w').2 (.inr rfl)
    have mv : ∀ x : Pl E, x.under (𝓞 K) = W.under (𝓞 K) → x.asIdeal.inertiaDeg (𝓞 K) = 1 → Hk.gal σ x ≠ x := fun x hx d z =>
      hσ ((G.split x (G.frob x (hT x (hx ▸ hv))).1).1 d (z.trans (G.one x).symm))
    have g := ((a _).1 ((G.under σ w).1.trans u)).resolve_left (mv w u d)
    have g' := ((a _).1 ((G.under σ w').1.trans u')).resolve_right (mv w' u' d')
    rw [ind, show {x : Pl E | x.under (𝓞 K) = W.under (𝓞 K)} = {w, w'} from Set.ext a, finsum_mem_pair ne, d, d', g, g', roots_one, roots_one,
      ← (s w u).2.1.1 w' ne.symm (u'.trans u.symm), ← (s w' u').2.2.1 w ne (u.trans u'.symm), u, u']
  · obtain ⟨w, a, d⟩ := qg.2 e
    have u := (a w).2 rfl
    rw [ind, show {x : Pl E | x.under (𝓞 K) = W.under (𝓞 K)} = {w} from Set.ext a, finsum_mem_singleton, d, (a _).1 ((G.under σ w).1.trans u), ← inert, ← u,
      (s w u).2.1.2 d, (s w u).2.2.2 d]
    rfl

theorem asai (k : GoodField₂.GoodFieldProperties K) (wh : CompletedRiemannHypothesisSystems K) (L : LocalRootRules E) (c : Gal(E/K)) (π : CuspidalRep E) (Q Q' : Isobaric K) (T : Multiset ℝ) (h2 : Module.finrank K E = 2) (hc : c ≠ 1)
    (h : IsAsai 1 π Q) (h' : IsAsai (-1) π Q') (hT : ∀ u, T.count u = Q.isobaricPoleOrder u + Q'.isobaricPoleOrder u) :
    (T = 0 ∨ ∃ u, T = {u} ∧ DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) u) ∧ (DualTwist π.roots (fun w => π.roots (below (c : E →+* E) w)) 0 → T = {0}) := by
  simp only [show ∀ w, below (c : E →+* E) w = Hk.gal c⁻¹ w from below_eq c]
  have := (s_SolubleTowerLemmas_St_q2 K E h2).1
  obtain ⟨T', w⟩ := wh _ _ (k.sum.has (Q + Q')).2.1 (k.sum.has _).2.2
  obtain rfl : T = T' := Multiset.ext.2 fun u => (hT u).trans ((k.sum.pole _ _ _ _ .rfl w u).trans (Multiset.countP_add ..)).symm
  have a := add_eq h2 (inv_ne_one.2 hc) h h'
  set δ := π.roots
  have b : ∀ᶠ w in cofinite, Sat w π.form.φ (δ w) ∧ ((∀ᶠ w in cofinite, δ (Hk.gal c⁻¹ w) = cj δ w) → δ (Hk.gal c⁻¹ w) = cj δ w) :=
    (sat_free L π).and (eventually_imp_distrib_left.2 id)
  obtain ⟨S₁, o⟩ := (numberFieldPlaces_aux_holds K E).1 ((eventually_cofinite.1 a).toFinset ∪ (eventually_cofinite.1 b).toFinset.image (·.under (𝓞 K)))
  have b1 := fun w (hw : w ∉ S₁) => not_not.1 fun z => hw ((o w).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((eventually_cofinite.1 b).mem_toFinset.2 z))))
  have cu : satakeSystemTheory.Cusp S₁ δ := ⟨π.form, fun w hw => (b1 w hw).1⟩
  obtain ⟨H, u, m, ⟨hm, dH, eu⟩, ⟨p1, p2⟩, nz⟩ := s_PairGroupings_St_pf0 _ s_RankinSelbergIntegrals_St_ok0 E S₁ _ _ cu
    (every_place_aux_one K E c⁻¹ S₁ S₁ δ (fun w hw z => hw ((o w).2 (((separating_hecke_characters_galois_statement K E).under c⁻¹ w).1 ▸ (o _).1 z))) cu)
  rw [← poles w (T' := Multiset.replicate m u) dH (fun s hs => nz s hs.ge) fun s hs => by
    have := s_WhittakerExponentBound_St_cL K E _ S₁ (fun w => ten (δ w) (δ (Hk.gal c⁻¹ w))) (fun _ => 1) s (H s / (s - 1 - u * I) ^ m) o (by simpa [GammaMultiplicativity.LR, characterBaseChange] using eu s hs)
    simp only [GammaMultiplicativity.LR, one_mul] at this
    convert this using 4 with v
    · rw [lr_eq k]
      exact not_not.1 fun z => v.2 (Finset.mem_union_left _ ((eventually_cofinite.1 a).mem_toFinset.2 z))
    · rw [G.pol, Multiset.map_replicate, Multiset.prod_replicate]]
  refine ⟨(Nat.le_one_iff_eq_zero_or_eq_one.1 hm).imp (fun e => by simp [e]) fun e => ⟨u, by simp [e], S₁.eventually_cofinite_notMem.mono fun w hw => ?_⟩, fun e => ?_⟩
  · simpa only [cj, Multiset.map_map, Function.comp_def, Sum.qs_neg_mul_I_eq_wave_log] using p1 e w hw
  · obtain ⟨rfl, rfl⟩ := p2 fun w hw => (b1 w hw).2 (by simpa [DualTwist, expImaginaryMul₂, cj] using e)
    rfl

end GeneralLinearForms.MainStatements₂.Analytic
