import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part07

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

theorem exists_S {K : Type} [Field K] [IsAlgClosed K] (N : K[X]) (hN : N ≠ 0) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K), (∃ i, S i = 0) ∧ (∃ i, S i = 1) ∧
      ∀ (ρ : K →+* ℂ) (x : PuncturedLine (cf ρ S)), N.eval₂ ρ x.1 ≠ 0 := by
  classical
  let s : Finset K := insert 0 (insert 1 N.roots.toFinset)
  refine ⟨s, inferInstance, ⟨⟨0, by simp [s]⟩, ⟨1, by simp [s]⟩, by simp⟩, .subtype _, ⟨⟨0, by simp [s]⟩, rfl⟩,
    ⟨⟨1, by simp [s]⟩, rfl⟩, fun ρ x h => x.2 ?_⟩
  have : x.1 ∈ (N.map ρ).roots := (mem_roots (Polynomial.map_ne_zero hN)).2 (by rwa [IsRoot, eval_map])
  rw [(IsAlgClosed.splits N).roots_map] at this
  obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 this
  exact ⟨⟨r, by simp only [s, Finset.mem_insert, Multiset.mem_toFinset]; exact .inr (.inr hr)⟩, e⟩

theorem endomorphismParameterChoice_holds : EndomorphismParameterChoice := by
  classical
  intro Bs kit b1 b2 b3 f1 _ B K _ _ ι σ E pre hQ g hm hs
  have : CharZero K := ι.charZero
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
  · obtain rfl := hm.natDegree_eq_zero.1 h0
    obtain ⟨I, fi, -, S, a0, a1, -⟩ := exists_S (1 : K[X]) one_ne_zero
    refine ⟨I, fi, S, a0, a1, fun z => by simpa using separable_one, fun z => by simpa using separable_one,
      fun u v r s x => absurd x.2 (by simp)⟩
  obtain ⟨T, _, _, A, D, Z, z, Δ, h⟩ := b2 b1 K g hm hs h0
  have D0 : D ≠ 0 := fun e => by simpa [e] using h.pos
  have A0 : ∀ t, A - C (Z t) * D ≠ 0 := fun t e => by
    obtain ⟨U, V, e'⟩ := h.cop
    have : D ∣ C Δ := ⟨U * C (Z t) + V, by rw [← e', sub_eq_zero.1 e]; ring⟩
    have := natDegree_le_of_dvd this (C_ne_zero.2 h.ne)
    rw [natDegree_C] at this
    exact absurd h.pos (by omega)
  have P0 : D * ∏ t, (A - C (Z t) * D) ≠ 0 := mul_ne_zero D0 (Finset.prod_ne_zero_iff.2 fun t _ => A0 t)
  obtain ⟨c, hc⟩ : ∃ c : K, (D * ∏ t, (A - C (Z t) * D)).eval (C c) ≠ 0 := by
    by_contra! n
    exact P0 (eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun c : K => (C c : K[X]))
      C_injective n))
  let e : Option T → K[X] := fun o => o.elim z Z
  obtain ⟨I, fi, nt, S, a0, a1, hS⟩ := exists_S (Δ * (D * ∏ t, (A - C (Z t) * D)).eval (C c) *
      ∏ p ∈ (Finset.univ : Finset (Option T)).offDiag, (e p.1 - e p.2))
    (mul_ne_zero (mul_ne_zero h.ne hc) (Finset.prod_ne_zero_iff.2 fun p hp =>
      sub_ne_zero.2 (h.inj.ne (Finset.mem_offDiag.1 hp).2.2)))
  have ok : ∀ (ρ : K →+* ℂ) (x : PuncturedLine (cf ρ S)), Δ.eval₂ ρ x.1 ≠ 0 ∧ (D.eval (C c)).eval₂ ρ x.1 ≠ 0 ∧
      (∀ t, (A.eval (C c) - Z t * D.eval (C c)).eval₂ ρ x.1 ≠ 0) ∧
      Function.Injective fun o : Option T => (o.elim z Z : K[X]).eval₂ ρ x.1 := by
    intro ρ x
    have := hS ρ x
    simp only [← coe_eval₂RingHom, eval_mul, eval_prod, eval_sub, eval_C, map_mul, map_prod, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff] at this
    refine ⟨this.1.1, this.1.2.1, fun t => this.1.2.2 t (Finset.mem_univ _), fun o o' k => ?_⟩
    by_contra n
    exact this.2 (o, o') (by simp [n]) (by rw [map_sub]; exact sub_eq_zero.2 k)
  have sep : ∀ (ρ : K →+* ℂ) (x : PuncturedLine (cf ρ S)), (sp ρ x.1 g).Separable := fun ρ x =>
    (b3 K T g A D Z z Δ h _ (ok ρ x).1).1
  obtain ⟨s1⟩ := side_ex Bs kit.sq b3 ι S c h (ok ι)
  obtain ⟨s2⟩ := side_ex Bs kit.sq b3 σ S c h (ok σ)
  have F : ∀ (u : K) (x : PuncturedLine (cf ι S)) (x' : PuncturedLine (cf σ S)), x.1 = ι u → x'.1 = σ u →
      ∀ (a b : RationalMapCover (s1.τ x) (sp ι x.1 A) (sp ι x.1 D)) (a' b' : RationalMapCover (s2.τ x') (sp σ x'.1 A) (sp σ x'.1 D)) (r s : K),
      a.1.2 = ι r → a'.1.2 = σ r → b.1.2 = ι s → b'.1.2 = σ s → (P a b).Nonempty ∧ ∀ p ∈ P a b, ∃ p' ∈ P a' b',
        E _ (profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) p) = profinitePathMap ((inc _).comp (RationalMapCover.pr _ _ _)) p' := by
    intro u x x' hx hx'
    have v1 : ∀ t, (s1.τ x).1 t = ι ((Z t).eval u) := fun t => by rw [s1.hτ, hx, eval₂_at_apply]
    let Zu : T ↪ K := ⟨fun t => (Z t).eval u, fun t t' k => (s1.τ x).2 (by rw [v1, v1]; exact congrArg ι k)⟩
    have e1 : s1.τ x = cf ι Zu := Subtype.ext (funext v1)
    have e2 : s2.τ x' = cf σ Zu := Subtype.ext (funext fun t => by rw [s2.hτ, hx', eval₂_at_apply]; rfl)
    have co := (b3 K T g A D Z z Δ h (eval₂RingHom ι x.1) (ok ι x).1).2.1
    change IsCoprime (sp ι x.1 A) (sp ι x.1 D) at co
    rw [hx, specialize_eq_map_evalRingHom, specialize_eq_map_evalRingHom, isCoprime_map] at co
    rw [e1, e2, hx, hx', specialize_eq_map_evalRingHom, specialize_eq_map_evalRingHom, specialize_eq_map_evalRingHom, specialize_eq_map_evalRingHom]
    exact f1 Bs kit B K ι σ E pre hQ T Zu _ _ co
  refine ⟨I, fi, S, a0, a1, sep ι, sep σ, fun u v r s x y x' y' c1 c2 c3 c4 c5 c6 c7 c8 p hp => ?_⟩
  have hq := P.map (rq ι S g) hp
  obtain ⟨q', ⟨hq', eq'⟩, -⟩ := (kit.pa Bs B K ι σ E pre I S x.1.1 y.1.1 x'.1.1 y'.1.1 ⟨u, c1, c5⟩ ⟨v, c3, c7⟩).1 _ hq
  have lift : ∃ y2 p', rq σ S g y2 = y'.1.1 ∧ p' ∈ P x' y2 ∧ profinitePathMap (rq σ S g) p' = q' := by
    let R : PuncturedLine (cf σ S) → ℂ[X] := fun w => sp σ w.1 g
    let π : C({w : PuncturedLine (cf σ S) × ℂ // (R w.1).eval w.2 = 0}, PuncturedLine (cf σ S)) :=
      ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
    let k : C({w : PuncturedLine (cf σ S) × ℂ // (R w.1).eval w.2 = 0}, PlaneCurveOverLine σ S g) :=
      ⟨fun w => ⟨w.1, (evalEval_map_eq_eval_specialize _ _ _ _).trans w.2⟩, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := root_lift Bs (n := g.natDegree) R
      (fun k => (continuous_coeff_specialize σ g k).comp continuous_subtype_val) (fun w => ⟨hm.natDegree_map _, sep σ w⟩) π
      (fun _ => rfl) ⟨x'.1, (evalEval_map_eq_eval_specialize _ _ _ _).symm.trans x'.2⟩ y'.1.1 q' hq'
    exact ⟨k t.1, profinitePathMap k t.2, t1, P.map k t2, by rw [← profinitePathMap_comp, ← t3]; rfl⟩
  obtain ⟨⟨⟨zb, t⟩, ht⟩, p', rfl : zb = y'.1.1, hp', rfl⟩ := lift
  obtain ⟨⟨b, hb⟩, Fb⟩ := F u x.1.1 x'.1.1 c1 c5 _ _ _ _ c r (s1.h0 _) (s2.h0 _) ((s1.h1 x).1.trans c2)
    ((s2.h1 x').1.trans c6)
  obtain ⟨b', hb', eb⟩ := Fb b hb
  obtain ⟨d, hd, ed⟩ := (s1.key x y p hp b hb).1
  obtain ⟨d', hd', ed'⟩ := (F v y.1.1 y'.1.1 c3 c7 _ _ _ _ c s (s1.h0 _) (s2.h0 _) ((s1.h1 y).1.trans c4)
    ((s2.h1 y').1.trans c8)).2 d hd
  have QQ : ∀ (f : Option T → K[X]) l l', Rep l (fun x o => (f o).eval₂ ι x.1) → Rep l' (fun x o => (f o).eval₂ σ x.1) →
      E _ (profinitePathMap l (profinitePathMap (rq ι S g) p)) = profinitePathMap l' (profinitePathMap (rq σ S g) p') := fun f l l' r1 r2 =>
    hQ (Finset.univ.sup fun o => (f o).natDegree) I _ S f
      (fun o => Finset.le_sup (f := fun o => (f o).natDegree) (Finset.mem_univ o)) l l' r1 r2 u v _ _ _ _
      c1 c3 c5 c7 _ hq _ hq' eq'
  have e3 := congrArg (E _) ed
  rw [map_mul, map_mul, eb, ed', QQ _ _ _ s1.hU s2.hU, QQ _ _ _ s1.hU' s2.hU'] at e3
  have e4 := (s2.key x' _ p' hp' b' hb').2 (s2.p1 y')
    (Subtype.ext ((s2.h1 y').2.trans (s2.h1 ⟨(y'.1.1, t), ht⟩).2.symm)) d' hd' e3
  obtain rfl : y'.1.2 = t := (s2.h1 y').1.symm.trans e4
  exact ⟨p', hp', (congrArg (E _) (profinitePathMap_comp _ (rq ι S g) p)).trans (eq'.trans (profinitePathMap_comp _ (rq σ S g) p').symm)⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
