import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open Polynomial

section
variable {K : Type} [Field K] {I J : Type}

private theorem eq_of_rep_of_rep₃ {X : Type} [TopologicalSpace X] {l l2 : C(X, M J)} {f : X → J → ℂ}
    (hl : Rep l f) (hl2 : Rep l2 f) : l = l2 := by
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨a, ha, hx⟩ := hl x
  obtain ⟨b, hb, hx2⟩ := hl2 x
  rw [hx, hx2, Subtype.ext (ha.trans hb.symm)]

private theorem map_notMem_range_cf_iff {ρ : K →+* ℂ} {S : I ↪ K} {u : K} :
    ρ u ∉ Set.range (cf ρ S).1 ↔ u ∉ Set.range S :=
  not_congr ⟨fun ⟨i, hi⟩ => ⟨i, ρ.injective hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg ρ hi⟩⟩

private theorem exists_inc_eq_pt {ρ : K →+* ℂ} {S : I ↪ K} (x : PuncturedLine (cf ρ S)) {u : K} (hu : x.1 = ρ u) :
    ∃ b : Option I ↪ K, inc (cf ρ S) x = pt ρ b := by
  have hb : ∀ o : Option I, (lineToConf (cf ρ S) x).1 o = ρ (o.elim u S) := by
    rintro (_ | i)
    · exact hu
    · rfl
  exact ⟨⟨fun o => o.elim u S, fun a b hab => (lineToConf (cf ρ S) x).2
    (by rw [hb, hb]; exact congrArg ρ hab)⟩, congrArg mk (Subtype.ext (funext hb))⟩

private theorem exists_poly_tuple_eval_eq_pt {ρ : K →+* ℂ} {S : I ↪ K} {h : J → K[X]} {L : C(PuncturedLine (cf ρ S), M J)}
    (hL : Rep L (fun z j => (h j).eval₂ ρ z.1)) (x : PuncturedLine (cf ρ S)) {u : K} (hx : x.1 = ρ u) :
    (Function.Injective fun j => (h j).eval u) ∧
      ∀ b : J ↪ K, (∀ j, b j = (h j).eval u) → L x = pt ρ b := by
  obtain ⟨a, ha, hLx⟩ := hL x
  have hb : ∀ j, a.1 j = ρ ((h j).eval u) := by
    intro j
    rw [ha]
    show (h j).eval₂ ρ x.1 = _
    rw [hx, eval₂_hom]
  refine ⟨fun j k hjk => a.2 (by rw [hb, hb]; exact congrArg ρ hjk), fun b e => ?_⟩
  rw [hLx]
  exact congrArg mk (Subtype.ext (funext fun j => (hb j).trans (congrArg ρ (e j).symm)))

private theorem eval_eq_coeff_one_mul_add_of_natDegree_le_one (ρ : K →+* ℂ) {f : K[X]} (hf : f.natDegree ≤ 1) (z : ℂ) :
    f.eval₂ ρ z = ρ (f.coeff 1) * z + ρ (f.coeff 0) := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hf]
  simp

private def PuncturedLineInclusion₂ (ρ : K →+* ℂ) (S : I ↪ K) {I0 : Type} (j : I0 ↪ I) :
    C(PuncturedLine (cf ρ S), PuncturedLine (cf ρ (j.trans S))) := fill j (cf ρ S)

private theorem puncturedLineInclusion₂_inc (ρ : K →+* ℂ) (S : I ↪ K) {I0 : Type} (j : I0 ↪ I) :
    (inc (cf ρ (j.trans S))).comp (PuncturedLineInclusion₂ ρ S j) =
      (fg (Function.Embedding.optionMap j)).comp (inc (cf ρ S)) := by
  refine ContinuousMap.ext fun z => ?_
  show mk _ = mk (forgetConfiguration _ (lineToConf _ z))
  exact congrArg mk (Subtype.ext (funext fun o => by cases o <;> rfl))

private theorem twoGeneralForms_equivariant_on_paths (hb : Base) (pa : EquivariantTuples.PartnersExist) (zc : LinearTupleLabelCondition) {B : Fam} {ι σ : K →+* ℂ} {E : Fam}
    (hP : Pre ι σ E B) (hT : IsLinearOnLoops ι σ E) [Finite I] [Finite J] [Nontrivial I] (S : I ↪ K)
    (g : Fin 2 ⊕ J → K[X]) (hg : ∀ j, (g j).natDegree ≤ 1)
    (ht : ∀ n j, ∃ t : K, ∀ p q : Fin 2 ⊕ J, p ≠ q →
      ((g p).eval t = (g q).eval t ↔ ({p, q} : Set (Fin 2 ⊕ J)) = {.inr j, .inl n})) :
    IsEquivariantTuple ι σ E S g := by
  intro L L' hL hL' u v x y x' y' hx hy hx' hy' p hp p' hp' hE
  have tx : AreTwoPlacesOfElement ι σ x x' := ⟨u, hx, hx'⟩
  have ty : AreTwoPlacesOfElement ι σ y y' := ⟨v, hy, hy'⟩
  let bu : Fin 2 ⊕ J ↪ K := ⟨_, (exists_poly_tuple_eval_eq_pt hL x hx).1⟩
  let bv : Fin 2 ⊕ J ↪ K := ⟨_, (exists_poly_tuple_eval_eq_pt hL y hy).1⟩
  have hm : E _ (profinitePathMap L p) ∈ P (L' x') (L' y') := by
    rw [(exists_poly_tuple_eval_eq_pt hL' x' hx').2 bu fun _ => rfl, (exists_poly_tuple_eval_eq_pt hL' y' hy').2 bv fun _ => rfl]
    refine (hP.bij _ bu bv).mapsTo ?_
    rw [← (exists_poly_tuple_eval_eq_pt hL x hx).2 bu fun _ => rfl, ← (exists_poly_tuple_eval_eq_pt hL y hy).2 bv fun _ => rfl]
    exact P.map L hp
  have hz : (profinitePathMap L' p')⁻¹ * E _ (profinitePathMap L p) = 1 := by
    refine zc I J (cf σ S) L' (fun j => σ ((g j).coeff 1)) (fun j => σ ((g j).coeff 0)) x' ?_ ?_ _
      (mem_Pi.2 (P.mul (P.inv (P.map L' hp')) hm)) ?_
    · intro z
      obtain ⟨a, ha, e⟩ := hL' z
      exact ⟨a, ha.trans (funext fun j => eval_eq_coeff_one_mul_add_of_natDegree_le_one σ (hg j) _), e⟩
    · intro n j
      obtain ⟨t, h⟩ := ht n j
      refine ⟨σ t, fun p q hpq => ?_⟩
      rw [← h p q hpq, ← eval_eq_coeff_one_mul_add_of_natDegree_le_one σ (hg p), ← eval_eq_coeff_one_mul_add_of_natDegree_le_one σ (hg q), eval₂_hom, eval₂_hom]
      exact σ.injective.eq_iff
    · intro r' hr'
      have hr' := mem_Pi.1 hr'
      obtain ⟨r, hr, e⟩ := (pa hb B K ι σ E hP I S x x x' x' tx tx).2 r' hr'
      have e1 := hT I _ S g hg L L' hL hL' x x' tx r hr r' hr' e
      have e2 := hT I _ S g hg L L' hL hL' y y' ty (p * r * p⁻¹) (P.mul (P.mul hp hr) (P.inv hp))
        (p' * r' * p'⁻¹) (P.mul (P.mul hp' hr') (P.inv hp'))
        (by simp only [map_mul, map_inv, hE, e])
      simp only [map_mul, map_inv, e1] at e2
      generalize E _ (profinitePathMap L p) = a at e2 ⊢
      generalize profinitePathMap L' p' = b at e2 ⊢
      generalize profinitePathMap L' r' = c at e2 ⊢
      show b⁻¹ * a * c = c * (b⁻¹ * a)
      calc b⁻¹ * a * c = b⁻¹ * (a * c * a⁻¹) * a := by group
        _ = c * (b⁻¹ * a) := by rw [e2]; group
  exact (inv_mul_eq_one.1 hz).symm
end

theorem linear_on_paths_of_linear_on_loops : lPQ := by
  intro hb rp pa gn zc B K _ ι σ E hP hT I J _ _ _ S h hh l l' hl hl' u v x y x' y' hx hy hx' hy'
    p hp p' hp' hE
  haveI : CharZero K := ι.charZero
  obtain ⟨I', _, S', i, k, rfl, hu, hv, hk, hcol, ht⟩ := gn K I J S h u v hh
    ((rp K ι I J S h).2 ⟨l, hl⟩) (map_notMem_range_cf_iff.1 (hx ▸ x.2)) (map_notMem_range_cf_iff.1 (hy ▸ y.2))
  haveI : Nontrivial I' := i.injective.nontrivial
  have hq := twoGeneralForms_equivariant_on_paths hb pa zc hP hT S' (Sum.elim k h) (by rintro (n | j); exacts [hk n, hh j]) ht
  obtain ⟨L, hL⟩ := (rp K ι I' _ S' _).1 hcol
  obtain ⟨L', hL'⟩ := (rp K σ I' _ S' _).1 hcol
  have hc : ∀ {ρ : K →+* ℂ} {L : C(PuncturedLine (cf ρ S'), M (Fin 2 ⊕ J))}
      {l : C(PuncturedLine (cf ρ (i.trans S')), M J)},
      Rep L (fun z j => (Sum.elim k h j).eval₂ ρ z.1) → Rep l (fun z j => (h j).eval₂ ρ z.1) →
      l.comp (PuncturedLineInclusion₂ ρ S' i) = (fg Function.Embedding.inr).comp L := by
    intro ρ L l hL hl
    refine eq_of_rep_of_rep₃ (f := fun z j => (h j).eval₂ ρ z.1) (fun z => hl (PuncturedLineInclusion₂ ρ S' i z)) fun z => ?_
    obtain ⟨a, ha, hz⟩ := hL z
    refine ⟨forgetConfiguration Function.Embedding.inr a, ?_, ?_⟩
    · show (fun j => a.1 (Sum.inr j)) = _
      rw [ha]; rfl
    · rw [ContinuousMap.comp_apply, hz]; rfl
  let a : PuncturedLine (cf ι S') := ⟨ι u, map_notMem_range_cf_iff.2 hu⟩
  let b : PuncturedLine (cf ι S') := ⟨ι v, map_notMem_range_cf_iff.2 hv⟩
  let a' : PuncturedLine (cf σ S') := ⟨σ u, map_notMem_range_cf_iff.2 hu⟩
  let b' : PuncturedLine (cf σ S') := ⟨σ v, map_notMem_range_cf_iff.2 hv⟩
  obtain rfl : x = PuncturedLineInclusion₂ ι S' i a := Subtype.ext hx
  obtain rfl : y = PuncturedLineInclusion₂ ι S' i b := Subtype.ext hy
  obtain rfl : x' = PuncturedLineInclusion₂ σ S' i a' := Subtype.ext hx'
  obtain rfl : y' = PuncturedLineInclusion₂ σ S' i b' := Subtype.ext hy'
  obtain ⟨q, hq0, e⟩ := (hb.fi I' I i (cf ι S') a b).1 hp
  obtain rfl : p = profinitePathMap (PuncturedLineInclusion₂ ι S' i) q := e.symm
  obtain ⟨q', ⟨hq', eq'⟩, -⟩ :=
    (pa hb B K ι σ E hP I' S' a b a' b' ⟨u, rfl, rfl⟩ ⟨v, rfl, rfl⟩).1 q hq0
  have e1 : E _ (profinitePathMap (inc _) (profinitePathMap (PuncturedLineInclusion₂ ι S' i) q)) =
      profinitePathMap (inc _) (profinitePathMap (PuncturedLineInclusion₂ σ S' i) q') := by
    obtain ⟨c, hc⟩ := exists_inc_eq_pt a (u := u) rfl
    obtain ⟨d, hd⟩ := exists_inc_eq_pt b (u := v) rfl
    have hm := P.map (inc (cf ι S')) hq0
    rw [hc, hd] at hm
    rw [← profinitePathMap_comp, ← profinitePathMap_comp, puncturedLineInclusion₂_inc, puncturedLineInclusion₂_inc, profinitePathMap_comp, profinitePathMap_comp, ← eq']
    exact (hP.forgetAux (Option I') (Option I) _ c d _ hm).symm
  obtain rfl : p' = profinitePathMap (PuncturedLineInclusion₂ σ S' i) q' :=
    ((pa hb B K ι σ E hP I _ _ _ _ _ ⟨u, hx, hx'⟩ ⟨v, hy, hy'⟩).1 _ hp).unique ⟨hp', hE⟩
      ⟨P.map _ hq', e1⟩
  have hm := P.map L hq0
  rw [(exists_poly_tuple_eval_eq_pt hL a (u := u) rfl).2 ⟨_, (exists_poly_tuple_eval_eq_pt hL a (u := u) rfl).1⟩ fun _ => rfl,
    (exists_poly_tuple_eval_eq_pt hL b (u := v) rfl).2 ⟨_, (exists_poly_tuple_eval_eq_pt hL b (u := v) rfl).1⟩ fun _ => rfl] at hm
  rw [← profinitePathMap_comp, ← profinitePathMap_comp, hc hL hl, hc hL' hl', profinitePathMap_comp, profinitePathMap_comp,
    ← hq L L' hL hL' u v a b a' b' rfl rfl rfl rfl q hq0 q' hq' eq']
  exact (hP.forgetAux _ J _ _ _ _ hm).symm

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
