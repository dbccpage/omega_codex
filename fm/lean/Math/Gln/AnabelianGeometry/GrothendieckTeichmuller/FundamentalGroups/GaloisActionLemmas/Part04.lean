import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

private theorem evalEval_map_mapRingHom_eval {K : Type} [Field K] (ρ : K →+* ℂ) (φ : K[X][X]) (w : K[X]) (z : ℂ) :
    (φ.map (mapRingHom ρ)).evalEval z (w.eval₂ ρ z) = (φ.eval w).eval₂ ρ z := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, evalEval_add, eval_add, eval₂_add, hp, hq]
  | monomial n a => simp [evalEval, eval_map, eval₂_pow]

private theorem evalEval_map_mapRingHom_apply_left {K : Type} [Field K] (ρ : K →+* ℂ) (φ : K[X][X]) (u : K) (p : ℂ) :
    (φ.map (mapRingHom ρ)).evalEval (ρ u) p = (φ.map (evalRingHom u)).eval₂ ρ p := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, evalEval_add, eval₂_add, hp, hq]
  | monomial n a => simp [evalEval]

private theorem continuous_evalEval_complex (ψ : ℂ[X][X]) : Continuous fun q : ℂ × ℂ => ψ.evalEval q.1 q.2 := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add]; exact hp.add hq
  | monomial n a =>
    have : (fun q : ℂ × ℂ => (monomial n a).evalEval q.1 q.2) = fun q => a.eval q.1 * q.2 ^ n := by
      funext q; simp [evalEval]
    rw [this]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

private theorem rep_unique₃ {Z J : Type} [TopologicalSpace Z] {l l' : C(Z, M J)} {h : Z → J → ℂ}
    (H : Rep l h) (H' : Rep l' h) : l = l' := by
  ext z
  obtain ⟨a, ha, e⟩ := H z
  obtain ⟨b, hb, e'⟩ := H' z
  rw [e, e', Subtype.ext (ha.trans hb.symm)]

private theorem injective_option_elim_eval_of_col (hR : RootsDescendAlongEmbedding) {K : Type} [Field K] (ρ : K →+* ℂ) {I T : Type} [Finite I]
    (S : I ↪ K) (τ : T → K[X]) (w : K[X]) (hw : Col S (fun o : Option T => o.elim w τ))
    (z : PuncturedLine (cf ρ S)) : Function.Injective fun o : Option T => (o.elim w τ).eval₂ ρ z.1 := by
  obtain ⟨l, hl⟩ := (hR K ρ I _ S _).1 hw
  obtain ⟨a, ha, -⟩ := hl z
  have := a.2
  rw [ha] at this
  exact this

private theorem exists_section_puncturedLineFamily_rep (hR : RootsDescendAlongEmbedding) {K : Type} [Field K] (ρ : K →+* ℂ) {I T : Type} [Finite I]
    (S : I ↪ K) (τ : T → K[X]) (w : K[X]) (hw : Col S (fun o : Option T => o.elim w τ))
    (t : C(PuncturedLine (cf ρ S), PlaneConfiguration T)) (ht : ∀ z k, (t z).1 k = (τ k).eval₂ ρ z.1) :
    ∃ s : C(PuncturedLine (cf ρ S), PuncturedLineFamily t), (∀ z, (s z).1 = (z, w.eval₂ ρ z.1)) ∧
      Rep ((PuncturedLineFamily.up t).comp s) (fun z o => (o.elim w τ : K[X]).eval₂ ρ z.1) := by
  refine ⟨⟨fun z => ⟨(z, w.eval₂ ρ z.1), fun ⟨k, hk⟩ => ?_⟩, Continuous.subtype_mk
    (continuous_id.prodMk ((w.continuous_eval₂ ρ).comp continuous_subtype_val)) _⟩,
    fun _ => rfl, fun z => ⟨_, funext fun o => ?_, rfl⟩⟩
  · have : some k = none := injective_option_elim_eval_of_col hR ρ S τ w hw z ((ht z k).symm.trans hk)
    cases this
  · cases o with
    | none => rfl
    | some k => exact ht z k

private theorem exists_puncturedLineFamily_rep_evalEval (hR : RootsDescendAlongEmbedding) {K : Type} [Field K] (ρ : K →+* ℂ) {I T J : Type} [Finite I]
    (S : I ↪ K) (τ : T → K[X]) (w : K[X]) (φ : J → K[X][X])
    (hw : Col S (fun o : Option T => o.elim w τ))
    (hφ : ∀ z p : ℂ, z ∉ Set.range (ρ ∘ S) → (∀ t, p ≠ (τ t).eval₂ ρ z) →
      Function.Injective fun j => ((φ j).map (mapRingHom ρ)).evalEval z p) :
    ∃ t : C(PuncturedLine (cf ρ S), PlaneConfiguration T), (∀ z k, (t z).1 k = (τ k).eval₂ ρ z.1) ∧
      ∃ Φ : C(PuncturedLineFamily t, M J), Rep Φ (fun q j => ((φ j).map (mapRingHom ρ)).evalEval q.1.1.1 q.1.2) := by
  refine ⟨⟨fun z => ⟨fun k => (τ k).eval₂ ρ z.1, fun a b h =>
      Option.some_injective _ (injective_option_elim_eval_of_col hR ρ S τ w hw z h)⟩, Continuous.subtype_mk
      (continuous_pi fun k => ((τ k).continuous_eval₂ ρ).comp continuous_subtype_val) _⟩,
    fun _ _ => rfl, mk.comp ⟨fun q => ⟨_, hφ q.1.1.1 q.1.2 q.1.1.2 fun k h => q.2 ⟨k, h.symm⟩⟩,
      Continuous.subtype_mk (continuous_pi fun j => ?_) _⟩, fun q => ⟨_, rfl, rfl⟩⟩
  exact (continuous_evalEval_complex _).comp ((continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val))

private theorem apply_gmap_eq_of_apply_gmap_inc_eq {K : Type} [Field K] {ι σ : K →+* ℂ} {E : Fam} {T J : Type} {F : T ↪ K}
    {h : J → K[X]} (H : IsEquivariantTuple ι σ E F h) {a a' : PlaneConfiguration T} (ha : a = cf ι F) (ha' : a' = cf σ F)
    (l : C(PuncturedLine a, M J)) (l' : C(PuncturedLine a', M J))
    (hl : Rep l (fun z j => (h j).eval₂ ι z.1)) (hl' : Rep l' (fun z j => (h j).eval₂ σ z.1))
    (u v : K) (x y : PuncturedLine a) (x' y' : PuncturedLine a') :
    x.1 = ι u → y.1 = ι v → x'.1 = σ u → y'.1 = σ v → ∀ p ∈ P x y, ∀ p' ∈ P x' y',
    E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' → E J (profinitePathMap l p) = profinitePathMap l' p' := by
  subst ha ha'
  exact H l l' hl hl' u v x y x' y'

private theorem exists_apply_gmap_inc_eq (hB : Base) (hP : PartnersExist) {B : Fam} {K : Type} [Field K] {ι σ : K →+* ℂ}
    {E : Fam} (hE : Pre ι σ E B) {T : Type} [Finite T] [Nontrivial T] {F : T ↪ K}
    {a a' : PlaneConfiguration T} (ha : a = cf ι F) (ha' : a' = cf σ F) (u v : K) (x y : PuncturedLine a) (x' y' : PuncturedLine a')
    (h1 : x.1 = ι u) (h2 : y.1 = ι v) (h3 : x'.1 = σ u) (h4 : y'.1 = σ v) :
    ∀ p ∈ P x y, ∃ p' ∈ P x' y', E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' := by
  subst ha ha'
  intro p hp
  exact ((hP hB B K ι σ E hE T F x y x' y' ⟨u, h1, h3⟩ ⟨v, h2, h4⟩).1 p hp).exists

private theorem exists_eval_embedding {K : Type} [Field K] {ι σ : K →+* ℂ} {I T : Type} {S : I ↪ K} {τ : T → K[X]}
    {t : C(PuncturedLine (cf ι S), PlaneConfiguration T)} (ht : ∀ z k, (t z).1 k = (τ k).eval₂ ι z.1)
    {t' : C(PuncturedLine (cf σ S), PlaneConfiguration T)} (ht' : ∀ z k, (t' z).1 k = (τ k).eval₂ σ z.1)
    {u : K} {x : PuncturedLine (cf ι S)} {x' : PuncturedLine (cf σ S)} (hx : x.1 = ι u) (hx' : x'.1 = σ u) :
    u ∉ Set.range S ∧ ∃ F : T ↪ K, (∀ k, F k = (τ k).eval u) ∧ t x = cf ι F ∧ t' x' = cf σ F := by
  have e : ∀ k, (t x).1 k = ι ((τ k).eval u) := fun k => by rw [ht, hx, eval₂_at_apply]
  have e' : ∀ k, (t' x').1 k = σ ((τ k).eval u) := fun k => by rw [ht', hx', eval₂_at_apply]
  refine ⟨?_, ⟨fun k => (τ k).eval u, fun a b h => (t x).2 ?_⟩, fun _ => rfl,
    Subtype.ext (funext e), Subtype.ext (funext e')⟩
  · rintro ⟨i, rfl⟩
    exact x.2 ⟨i, hx.symm⟩
  · rw [e, e]; exact congrArg ι h

private theorem exists_fib_eq_section {K : Type} [Field K] {ρ : K →+* ℂ} {I T : Type} {S : I ↪ K} {w : K[X]}
    {t : C(PuncturedLine (cf ρ S), PlaneConfiguration T)} {s : C(PuncturedLine (cf ρ S), PuncturedLineFamily t)}
    (hs : ∀ z, (s z).1 = (z, w.eval₂ ρ z.1)) {u : K} {x : PuncturedLine (cf ρ S)} (hx : x.1 = ρ u) :
    ∃ c : PuncturedLine (t x), PuncturedLineFamily.fib t x c = s x ∧ c.1 = ρ (w.eval u) := by
  have := (s x).2
  rw [hs] at this
  exact ⟨⟨_, this⟩, Subtype.ext (hs x).symm, by simp only [hx, eval₂_at_apply]⟩

private theorem rep_comp_section {K : Type} [Field K] {ρ : K →+* ℂ} {I T J : Type} {S : I ↪ K} {w : K[X]}
    {φ : J → K[X][X]} {t : C(PuncturedLine (cf ρ S), PlaneConfiguration T)} {s : C(PuncturedLine (cf ρ S), PuncturedLineFamily t)}
    (hs : ∀ z, (s z).1 = (z, w.eval₂ ρ z.1)) {Φ : C(PuncturedLineFamily t, M J)}
    (hΦ : Rep Φ (fun q j => ((φ j).map (mapRingHom ρ)).evalEval q.1.1.1 q.1.2)) :
    Rep (Φ.comp s) (fun z j => ((φ j).eval w).eval₂ ρ z.1) := by
  intro z
  obtain ⟨a, ha, e⟩ := hΦ (s z)
  refine ⟨a, ha.trans (funext fun j => ?_), e⟩
  simp only [hs, evalEval_map_mapRingHom_eval]

private theorem rep_comp_fib {K : Type} [Field K] {ρ : K →+* ℂ} {I T J : Type} {S : I ↪ K}
    {φ : J → K[X][X]} {t : C(PuncturedLine (cf ρ S), PlaneConfiguration T)} {Φ : C(PuncturedLineFamily t, M J)}
    (hΦ : Rep Φ (fun q j => ((φ j).map (mapRingHom ρ)).evalEval q.1.1.1 q.1.2))
    {u : K} {x : PuncturedLine (cf ρ S)} (hx : x.1 = ρ u) :
    Rep (Φ.comp (PuncturedLineFamily.fib t x)) (fun z j => ((φ j).map (evalRingHom u)).eval₂ ρ z.1) := by
  intro z
  obtain ⟨a, ha, e⟩ := hΦ (PuncturedLineFamily.fib t x z)
  refine ⟨a, ha.trans (funext fun j => ?_), e⟩
  change evalEval x.1 z.1 _ = _
  rw [hx, evalEval_map_mapRingHom_apply_left]

private theorem profinitePathMap_up_fib {Z T : Type} [TopologicalSpace Z] (t : C(Z, PlaneConfiguration T)) (z : Z)
    (b : G (PuncturedLine (t z))) : profinitePathMap (PuncturedLineFamily.up t) (profinitePathMap (PuncturedLineFamily.fib t z) b) = profinitePathMap (inc (t z)) b := by
  rw [← profinitePathMap_comp]; rfl

theorem fundamentalGroupAction_fourth_holds : SectionsFromFibres := by
  intro hB hR hP hS B K _ ι σ E hE I T J _ _ _ _ _ S τ w κ φ hw hκ hφ Qw Qκ Qφ Qf
    l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' hpp
  obtain ⟨t, ht, Φ, hΦ⟩ := exists_puncturedLineFamily_rep_evalEval hR ι S τ w φ hw (hφ ι (Or.inl rfl))
  obtain ⟨t', ht', Φ', hΦ'⟩ := exists_puncturedLineFamily_rep_evalEval hR σ S τ w φ hw (hφ σ (Or.inr rfl))
  obtain ⟨sw, hsw, rw1⟩ := exists_section_puncturedLineFamily_rep hR ι S τ w hw t ht
  obtain ⟨sk, hsk, rk1⟩ := exists_section_puncturedLineFamily_rep hR ι S τ κ hκ t ht
  obtain ⟨sw', hsw', rw2⟩ := exists_section_puncturedLineFamily_rep hR σ S τ w hw t' ht'
  obtain ⟨sk', hsk', rk2⟩ := exists_section_puncturedLineFamily_rep hR σ S τ κ hκ t' ht'
  obtain rfl := rep_unique₃ hl (rep_comp_section hsw hΦ)
  obtain rfl := rep_unique₃ hl' (rep_comp_section hsw' hΦ')
  obtain ⟨hu, F, hF, eF, eF'⟩ := exists_eval_embedding ht ht' hx hx'
  obtain ⟨hv, H, hH, eH, eH'⟩ := exists_eval_embedding ht ht' hy hy'
  obtain ⟨a1, fa1, va1⟩ := exists_fib_eq_section hsk hx
  obtain ⟨a2, fa2, va2⟩ := exists_fib_eq_section hsw hx
  obtain ⟨b1, fb1, vb1⟩ := exists_fib_eq_section hsk hy
  obtain ⟨b2, fb2, vb2⟩ := exists_fib_eq_section hsw hy
  obtain ⟨a1', fa1', va1'⟩ := exists_fib_eq_section hsk' hx'
  obtain ⟨a2', fa2', va2'⟩ := exists_fib_eq_section hsw' hx'
  obtain ⟨b1', fb1', vb1'⟩ := exists_fib_eq_section hsk' hy'
  obtain ⟨b2', fb2', vb2'⟩ := exists_fib_eq_section hsw' hy'
  have := (hB.cn T).2.2 (t x)
  have hβ := cls_mem (PathConnectedSpace.somePath a1 a2)
  generalize cls (PathConnectedSpace.somePath a1 a2) = β at hβ
  obtain ⟨β', hβ', eβ⟩ := exists_apply_gmap_inc_eq hB hP hE eF eF' _ _ a1 a2 a1' a2' va1 va2 va1' va2' β hβ
  obtain ⟨γ, hγ, eγ⟩ := hS hB _ T t sk sw (fun z => congrArg Prod.fst (hsk z))
    (fun z => congrArg Prod.fst (hsw z)) x y a1 a2 b1 b2 fa1 fa2 fb1 fb2 p hp β hβ
  obtain ⟨γ', hγ', eγ'⟩ := hS hB _ T t' sk' sw' (fun z => congrArg Prod.fst (hsk' z))
    (fun z => congrArg Prod.fst (hsw' z)) x' y' a1' a2' b1' b2' fa1' fa2' fb1' fb2' p' hp' β' hβ'
  have e1 := Qw _ _ rw1 rw2 u v x y x' y' hx hy hx' hy' p hp p' hp' hpp
  have e2 := Qκ _ _ rk1 rk2 u v x y x' y' hx hy hx' hy' p hp p' hp' hpp
  have e3 := Qφ _ _ (rep_comp_section hsk hΦ) (rep_comp_section hsk' hΦ') u v x y x' y' hx hy hx' hy' p hp p' hp' hpp
  rw [profinitePathMap_comp, profinitePathMap_comp] at e1 e2 e3
  have eg : E _ (profinitePathMap (inc _) γ) = profinitePathMap (inc _) γ' := by
    have c1 := congrArg (fun g => E _ (profinitePathMap (PuncturedLineFamily.up t) g)) eγ
    have c2 := congrArg (profinitePathMap (PuncturedLineFamily.up t')) eγ'
    simp only [map_mul, profinitePathMap_up_fib] at c1 c2
    rw [e1, e2, eβ, c2] at c1
    exact (mul_right_cancel c1).symm
  have e4 := apply_gmap_eq_of_apply_gmap_inc_eq (Qf u F hu hF) eF eF' _ _ (rep_comp_fib hΦ hx) (rep_comp_fib hΦ' hx') _ _
    a1 a2 a1' a2' va1 va2 va1' va2' β hβ β' hβ' eβ
  have e5 := apply_gmap_eq_of_apply_gmap_inc_eq (Qf v H hv hH) eH eH' _ _ (rep_comp_fib hΦ hy) (rep_comp_fib hΦ' hy') _ _
    b1 b2 b1' b2' vb1 vb2 vb1' vb2' γ hγ γ' hγ' eg
  rw [profinitePathMap_comp, profinitePathMap_comp] at e4 e5 ⊢
  have c1 := congrArg (fun g => E _ (profinitePathMap Φ g)) eγ
  have c2 := congrArg (profinitePathMap Φ') eγ'
  simp only [map_mul] at c1 c2
  rw [e3, e4, e5, ← c2] at c1
  exact mul_right_cancel c1

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
