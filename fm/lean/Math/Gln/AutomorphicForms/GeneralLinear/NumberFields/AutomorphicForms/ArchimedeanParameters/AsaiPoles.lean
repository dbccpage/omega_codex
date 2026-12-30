import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.AsaiPolesStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.SumsOverRationals

open NumberField Filter Complex RamanujanSelberg
open Polynomial (nthRoots)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.Link.G
open GeneralLinearForms.WhittakerExponentBound (ind)

def St_poles : Prop := ∀ M, AsaiModelHypotheses M → AsaiPoles

namespace Pol
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem below_eq (c : Gal(E/K)) (w : Pl E) : below (c : E →+* E) w = Hk.gal c⁻¹ w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (Ideal.mem_inv_pointwise_smul_iff (a := c) (S := w.asIdeal) (x := x)).symm)

theorem roots_one (a : Multiset ℂ) : a.bind (nthRoots 1) = a := by
  rw [Multiset.bind_congr (g := fun z => {z}) fun z _ => by simp [nthRoots], Multiset.bind_singleton, Multiset.map_id']

theorem roots_sq (z : ℂ) : nthRoots 2 (z * z) = {z} + {-z} := by
  rw [nthRoots, show (Polynomial.X : Polynomial ℂ) ^ 2 - Polynomial.C (z * z) = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (-z)) by simp; ring,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

theorem ten_self_eq_map_sq_add_pairs (a : Multiset ℂ) : ten a a = a.map (fun z => z * z) + (pairs a + pairs a) := by
  induction a using Multiset.induction_on with
  | empty => rfl
  | cons z a ih =>
    have p : pairs (z ::ₘ a) = pairs a + a.map (z * ·) := by simp [pairs, Multiset.powersetCard_cons, Multiset.powersetCard_one]
    rw [ten] at ih
    simp only [p, ten, Multiset.cons_bind, Multiset.map_cons, Multiset.bind_cons, ih, mul_comm _ z]
    simp only [← Multiset.singleton_add]
    abel

theorem inert (a : Multiset ℂ) : (a.map (1 * ·) + (pairs a).bind (nthRoots 2)) + (a.map (-1 * ·) + (pairs a).bind (nthRoots 2)) = (ten a a).bind (nthRoots 2) := by
  simp only [ten_self_eq_map_sq_add_pairs, Multiset.add_bind, Multiset.bind_map, roots_sq, Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton a fun z => z, one_mul, neg_mul]
  abel

theorem add_eq (api : LocalRootRules K) {c σ : Gal(E/K)} (h2 : Module.finrank K E = 2) (hσ : σ ≠ 1) {R : Family} {f : RealIsobaricSum E} {δ Y γ Y' γ'} (h : IsAsai R c 1 f δ Y γ) (h' : IsAsai R c (-1) f δ Y' γ') :
    ∀ᶠ v in cofinite, (∀ w : Pl E, w.under (𝓞 K) = v → f.HasIsobaricSatakeParameters w (δ w)) → lr γ v + lr γ' v = ind E (fun w => ten (δ w) (δ (Hk.gal σ w))) v := by
  have := (s_SolubleTowerLemmas_St_q2 K E h2).1
  have G := separating_hecke_characters_galois_statement K E
  obtain ⟨T, hT⟩ := number_field_places_unramified_statement K E
  refine T.eventually_cofinite_notMem.mono fun v hv s => ?_
  obtain ⟨W, rfl⟩ := (numberFieldPlaces_aux_holds K E).2.1 v
  obtain ⟨-, φ, hφ, -⟩ := G.frob W (hT W hv)
  have qg := quadratic_splitting_by_frobenius K E h2 W φ (hT W hv) hφ
  have l := (api.sat Y γ h.1).2
  have l' := (api.sat Y' γ' h'.1).2
  by_cases e : φ = 1
  · obtain ⟨w, w', ne, a, d, d'⟩ := qg.1 e
    have u := (a w).2 (.inl rfl)
    have u' := (a w').2 (.inr rfl)
    have mv : ∀ x : Pl E, x.under (𝓞 K) = W.under (𝓞 K) → x.asIdeal.inertiaDeg (𝓞 K) = 1 → Hk.gal σ x ≠ x := fun x hx d z =>
      hσ ((G.split x (G.frob x (hT x (hx ▸ hv))).1).1 d (z.trans (G.one x).symm))
    have g := ((a _).1 ((G.under σ w).1.trans u)).resolve_left (mv w u d)
    have g' := ((a _).1 ((G.under σ w').1.trans u')).resolve_right (mv w' u' d')
    rw [ind, show {x : Pl E | x.under (𝓞 K) = W.under (𝓞 K)} = {w, w'} from Set.ext a, finsum_mem_pair ne, d, d', g, g', roots_one, roots_one,
      ← l _ _ ((h.2.2.1 w _ (s w u)).1 w' _ ne.symm (u'.trans u.symm) (s w' u')), ← l' _ _ ((h'.2.2.1 w' _ (s w' u')).1 w _ ne (u.trans u'.symm) (s w u)), u, u']
  · obtain ⟨w, a, d⟩ := qg.2 e
    have u := (a w).2 rfl
    rw [ind, show {x : Pl E | x.under (𝓞 K) = W.under (𝓞 K)} = {w} from Set.ext a, finsum_mem_singleton, d, (a _).1 ((G.under σ w).1.trans u), ← inert,
      ← l _ _ ((h.2.2.1 w _ (s w u)).2.1 d), ← l' _ _ ((h'.2.2.1 w _ (s w u)).2.1 d), u]

theorem poles {γ : Sys K} {l T T'} (W : Whole γ l T) {S : Finset (Pl K)} {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (h0 : ∀ s : ℂ, s.re = 1 → H s ≠ 0)
    (p : IsEuler S (fun v => eulerFactorPolynomial (lr γ v)) fun s => H s / pol T' s) : T' = T := by
  obtain ⟨b, μ, N, ε, Λ, -, h3, h4, -, h6, -, h8, h9⟩ := W
  refine poles_on_re_eq_one_unique (h6.mul (loc_diff S (lr γ) μ)).differentiableOn (((pow_diff h4).mul (differentiable_imaginaryAxisPolynomial T)).differentiableOn.mul hH)
    (fun s hs => mul_ne_zero (fun z => by linarith [h8 s z]) (mul_ne_zero (prod_eulerFactor_ne_zero (fun v _ => b v) (by linarith)) (Proofs₂.SelbergMembership_one.invGammaProd_ne_zero_of_re_pos μ h3 s (by linarith))))
    (fun s hs => mul_ne_zero (mul_ne_zero (pow_ne h4 _) (imaginaryAxisPolynomial_ne_zero T (by linarith))) (h0 s hs)) _ _ fun s hs => ?_
  have e := (h9 s (by linarith)).unique ((S.hasProd fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹).mul_compl (p s hs))
  have n1 := prod_eulerFactor_ne_zero (S := S) (fun v _ => b v) (s := s) (by linarith)
  have n2 := pol_ne T' (s := s) (by linarith)
  rw [Multiset.prod_map_mul, div_eq_iff (mul_ne_zero (pow_ne h4 _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T (by linarith)))), Finset.prod_inv_distrib] at e
  simp only [Pi.mul_apply]
  rw [loc, mul_left_comm (Λ s), e]
  field_simp

theorem main (api : ∀ (K : Type) [Field K] [NumberField K], LocalRootRules K) : AsaiPoles := by
  intro K E _ _ _ _ _ c h2 hc R f S δ Y γ Y' γ' l l' T T' hf hδ h h' W W'
  simp only [below_eq]
  have := (s_SolubleTowerLemmas_St_q2 K E h2).1
  have wa := ((api K).sat Y γ h.1).1
  have wa' := ((api K).sat Y' γ' h'.1).1
  have w : Whole (γ + γ') (l + l') (T + T') := by
    simpa using Link.Y.Whole.sum (api K) Finset.univ (γ := ![γ, γ']) (l := ![l, l']) (T := ![T, T']) (Fin.forall_fin_two.2 ⟨wa, wa'⟩) (Fin.forall_fin_two.2 ⟨W, W'⟩)
  have a := add_eq (api K) h2 (inv_ne_one.2 hc) h h'
  have b : ∀ᶠ w in cofinite, (w ∉ S ∧ f.HasIsobaricSatakeParameters w (δ w)) ∧ ((∀ᶠ w in cofinite, δ (Hk.gal c⁻¹ w) = cj δ w) → δ (Hk.gal c⁻¹ w) = cj δ w) :=
    (S.eventually_cofinite_notMem.and hf.2).and (eventually_imp_distrib_left.2 id)
  obtain ⟨S₁, o⟩ := (numberFieldPlaces_aux_holds K E).1 ((eventually_cofinite.1 a).toFinset ∪ (eventually_cofinite.1 b).toFinset.image (·.under (𝓞 K)))
  have b1 := fun w (hw : w ∉ S₁) => not_not.1 fun z => hw ((o w).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((eventually_cofinite.1 b).mem_toFinset.2 z))))
  have cu := (hδ.mono fun w hw => not_not.1 fun z => (b1 w z).1.1 hw).1
  obtain ⟨H, u, m, ⟨hm, dH, eu⟩, ⟨p1, p2⟩, nz⟩ := s_PairGroupings_St_pf0 _ s_RankinSelbergIntegrals_St_ok0 E S₁ _ _ cu
    (every_place_aux_one K E c⁻¹ S₁ S₁ δ (fun w hw z => hw ((o w).2 (((separating_hecke_characters_galois_statement K E).under c⁻¹ w).1 ▸ (o _).1 z))) cu)
  rw [← poles w (T' := Multiset.replicate m u) dH (fun s hs => nz s hs.ge) fun s hs => by
    have := s_WhittakerExponentBound_St_cL K E _ S₁ (fun w => ten (δ w) (δ (Hk.gal c⁻¹ w))) (fun _ => 1) s (H s / (s - 1 - u * I) ^ m) o (by simpa [GammaMultiplicativity.LR, characterBaseChange] using eu s hs)
    simp only [GammaMultiplicativity.LR, one_mul] at this
    convert this using 4 with v
    · rw [(api K).add.2 _ _ wa wa']
      exact (not_not.1 fun z => v.2 (Finset.mem_union_left _ ((eventually_cofinite.1 a).mem_toFinset.2 z))) fun w hw => (b1 w fun z => v.2 (hw ▸ (o w).1 z)).1.2
    · rw [G.pol, Multiset.map_replicate, Multiset.prod_replicate]]
  refine ⟨(Nat.le_one_iff_eq_zero_or_eq_one.1 hm).imp (fun e => by simp [e]) fun e => ⟨u, by simp [e], S₁.eventually_cofinite_notMem.mono (p1 e)⟩, fun e => ?_⟩
  obtain ⟨rfl, rfl⟩ := p2 fun w hw => (b1 w hw).2 e
  rfl

end Pol

theorem s_poles : St_poles := fun _ h => Pol.main fun K _ _ => (h.rules K).1

end GeneralLinearForms.Twisted

theorem GeneralLinearForms.Link.joinPoles_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : Twisted.JoinPoles := fun hI Q F hK hC hB t =>
  (Local.s_model Local.s_usual Local.s_mean t fun K _ _ => have a := joinAll_of H hI Q F hK hC hB K; ⟨(a.2 t).1.1, (a.1 (t ℚ K).1 (t ℚ K).2).2⟩).elim fun M =>
    Twisted.s_poles M (Twisted.liftingCondition M)
