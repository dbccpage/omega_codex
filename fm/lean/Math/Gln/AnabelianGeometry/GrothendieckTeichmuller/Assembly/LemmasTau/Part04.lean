import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem generationImplication_holds : generationImplication := by
  intro push sec c Z J _ u ⟨ho, hZ, hu, hr⟩ e b l s w x hb hx he hl hs hw g hg
  let Z' : Set ℂ := Z ∪ {t | ¬ b t}
  have nz : ∀ t : {t : ℂ // t ∉ Z'}, t.1 ∉ Z := fun t h => t.2 (Or.inl h)
  have nb : ∀ t : {t : ℂ // t ∉ Z'}, b t.1 := fun t => not_not.1 fun h => t.2 (Or.inr h)
  let τ : C({t : ℂ // t ∉ Z'}, PlaneConfiguration J) := ⟨fun t => ⟨fun j => u j t.1, (hr _ (nz t)).1⟩,
    (continuous_pi fun j => (hu j).comp_continuous continuous_subtype_val nz).subtype_mk _⟩
  have key : ∀ (t : {t : ℂ // t ∉ Z'}) p, c (t.1, p) ↔ p ∉ Set.range (τ t).1 := fun t p =>
    ((hr _ (nz t)).2 p).trans ⟨fun h ⟨j, k⟩ => h j k.symm, fun h j k => h ⟨j, k.symm⟩⟩
  let i : C(PuncturedLineFamily τ, Subtype c) := ⟨fun y => ⟨(y.1.1.1, y.1.2), (key _ _).2 y.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have ie : Topology.IsEmbedding i := by
    refine Topology.IsEmbedding.of_comp i.continuous continuous_subtype_val ?_
    exact (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).comp
      Topology.IsEmbedding.subtypeVal
  have ir : Set.range i = {z | z.1.1 ∉ Z'} := by
    ext z
    exact ⟨by rintro ⟨y, rfl⟩; exact y.1.1.2, fun h => ⟨⟨(⟨z.1.1, h⟩, z.1.2), (key _ _).1 z.2⟩, rfl⟩⟩
  let k : C({t : ℂ // t ∉ Z'}, Subtype b) := ⟨fun t => ⟨t.1, nb t⟩, continuous_subtype_val.subtype_mk _⟩
  have sk : ∀ t, (s (k t)).1 = (t.1, (s (k t)).1.2) := fun t => Prod.ext (hs _) rfl
  let σ : C({t : ℂ // t ∉ Z'}, PuncturedLineFamily τ) := ⟨fun t => ⟨(t, (s (k t)).1.2), (key _ _).1 (sk t ▸ (s (k t)).2)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have iσ : i.comp σ = s.comp k := by ext1 t; exact Subtype.ext (sk t).symm
  let x0 : {t : ℂ // t ∉ Z'} := ⟨x.1, fun h => h.elim hx fun h => h x.2⟩
  have ex : i (σ x0) = s x := congrArg (fun F : C(_, _) => F x0) iσ
  let j : C(PuncturedLine (τ x0), Subtype e) := ⟨fun p => ⟨p.1, he _ ((key x0 _).2 p.2)⟩,
    continuous_subtype_val.subtype_mk _⟩
  have il : i.comp (PuncturedLineFamily.fib τ x0) = l.comp j := by ext1 p; exact Subtype.ext (hl (j p)).symm
  have hw2 : (s x).1.2 = w.1 := by rw [← hw, hl]
  obtain ⟨q, hq, rfl⟩ := push c Z' ho (hZ.union hb) _ i ie ir (σ x0) (σ x0) (ex ▸ hg)
  obtain ⟨α, hα, eq⟩ := sec _ J τ σ (fun _ => rfl) x0 ⟨_, (σ x0).2⟩ rfl q hq
  have jw : j ⟨_, (σ x0).2⟩ = w := Subtype.ext hw2
  refine ⟨profinitePathMap j α, jw ▸ P.map j hα, profinitePathMap k (profinitePathMap (PuncturedLineFamily.pr τ) q), P.map k (P.map (PuncturedLineFamily.pr τ) hq), ?_⟩
  rw [← profinitePathMap_comp l, ← profinitePathMap_comp s, ← il, ← iσ, profinitePathMap_comp, profinitePathMap_comp, ← map_mul, ← eq]

theorem Al_profinitePathMap_of_inc_eq {m B K L} [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L)
    (D : ClosedPlaneData K s.d (minpoly K s.α)) {I : Type} [Finite I] [Nontrivial I] (S : I ↪ K)
    (l : C(PuncturedLine (cf s.i S), FormSurface s.i D.SurfaceFormSet)) (l' : C(PuncturedLine (cf s.σ S), FormSurface s.σ D.SurfaceFormSet)) (F : SurfaceForm₂ K → K[X])
    (hF : ∀ g : SurfaceForm₂ K, g.2.2.natDegree ≤ s.d → (F g).natDegree ≤ s.d)
    (h : ∀ g z, fv s.i g (l z).1 = (F g).eval₂ s.i z.1)
    (h' : ∀ g z, fv s.σ g (l' z).1 = (F g).eval₂ s.σ z.1) {x x'} (t : AreTwoPlacesOfElement s.i s.σ x x')
    {p p'} (hp : p ∈ P x x) (hp' : p' ∈ P x' x')
    (e : s.E _ (profinitePathMap (inc _) p) = profinitePathMap (inc _) p') : IsPartnerForAllForms s D (profinitePathMap l p) (profinitePathMap l' p') := by
  intro J _ g φ φ' hl hr hr'
  obtain ⟨u, u1, u2⟩ := t
  rw [← profinitePathMap_comp, ← profinitePathMap_comp]
  refine s.qd I J S (fun j => F (g j)) (fun j => hF _ (hl.1 j)) _ _ (fun z => ?_) (fun z => ?_)
    u u x x x' x' u1 u1 u2 u2 p hp p' hp' e
  · obtain ⟨c, hc, ec⟩ := hr (l z); exact ⟨c, hc.trans (funext fun j => h _ _), ec⟩
  · obtain ⟨c, hc, ec⟩ := hr' (l' z); exact ⟨c, hc.trans (funext fun j => h' _ _), ec⟩

theorem assemblyFirstImplication_holds : assemblyFirstImplication := by
  intro b pa xl m B K L _ _ _ s D y a a' ty
  obtain ⟨f1, f2, n1, n2, l, k, w, x, hl, hk, lw, kx, gen⟩ := apply_minpoly_of_one s xl s.i D y a ty
  obtain ⟨-, -, -, -, l', k', w', x', hl', hk', lw', kx', gen'⟩ := apply_minpoly_of_one s xl s.σ D y a' ty
  have tw : AreTwoPlacesOfElement s.i s.σ w w' := ⟨y.2, congrArg Prod.snd ((hl w).symm.trans (lw ▸ a.hb)),
    congrArg Prod.snd ((hl' w').symm.trans (lw' ▸ a'.hb))⟩
  have tx : AreTwoPlacesOfElement s.i s.σ x x' := ⟨y.1, congrArg Prod.fst ((hk x).symm.trans (kx ▸ a.hb)),
    congrArg Prod.fst ((hk' x').symm.trans (kx' ▸ a'.hb))⟩
  have hd := s.hd.1
  have A1 := @Al_profinitePathMap_of_inc_eq m B K L _ _ _ s D _ f1 n1 _ l l'
    (fun g => C (g.1 * y.1 + g.2.1) * X + C (g.2.2.eval y.1))
    (fun g _ => natDegree_linear_le.trans hd)
    (fun g z => by
      rw [hl, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_add, map_mul, fv, eval₂_hom])
    (fun g z => by
      rw [hl', eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_add, map_mul, fv, eval₂_hom]) w w' tw
  have A2 := @Al_profinitePathMap_of_inc_eq m B K L _ _ _ s D _ f2 n2 _ k k'
    (fun g => (C (g.1 * y.2) * X + C (g.2.1 * y.2)) + g.2.2)
    (fun g hg => (natDegree_add_le _ _).trans (max_le (natDegree_linear_le.trans hd) hg))
    (fun g z => by rw [hk]; simp only [fv, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_mul]; ring)
    (fun g z => by rw [hk']; simp only [fv, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, map_mul]; ring) x x' tx
  have mul : ∀ {p p' q q'}, IsPartnerForAllForms s D p p' → IsPartnerForAllForms s D q q' → IsPartnerForAllForms s D (p * q) (p' * q') :=
    fun h1 h2 J _ g φ φ' a1 a2 a3 => by
      rw [map_mul, map_mul, map_mul, h1 J g φ φ' a1 a2 a3, h2 J g φ φ' a1 a2 a3]
  have P1 := pa b B K s.i s.σ s.E s.pre _ _ w w w' w' tw tw
  have P2 := pa b B K s.i s.σ s.E s.pre _ _ x x x' x' tx tx
  constructor
  · intro p hp
    obtain ⟨α, hα, β, hβ, rfl⟩ := gen p hp
    obtain ⟨α', ⟨hα', ea⟩, -⟩ := P1.1 α hα
    obtain ⟨β', ⟨hβ', eb⟩, -⟩ := P2.1 β hβ
    exact ⟨_, mem_Pi.2 (P.mul (lw' ▸ P.map l' hα') (kx' ▸ P.map k' hβ')),
      mul (A1 hα hα' ea) (A2 hβ hβ' eb)⟩
  · intro p hp
    obtain ⟨α', hα', β', hβ', rfl⟩ := gen' p hp
    obtain ⟨α, hα, ea⟩ := P1.2 α' hα'
    obtain ⟨β, hβ, eb⟩ := P2.2 β' hβ'
    exact ⟨_, mem_Pi.2 (P.mul (lw ▸ P.map l hα) (kx ▸ P.map k hβ)),
      mul (A1 hα hα' ea) (A2 hβ hβ' eb)⟩

end PadicSections.GrothendieckTeichmullerTheory.X
