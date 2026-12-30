import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs

namespace RamanujanBound.Variety.Map
open CategoryTheory Function Limits

variable {k : Type} [Field k] {W X Y W' X' Y' : Variety k} {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y}

theorem Cartesian.flip (c : Cartesian f g f' g') : Cartesian g f g' f' where
  comm := c.comm.symm
  ring := c.ring.flip
  deg_inj a b := c.deg_inj b a
  deg_exact h := (c.deg_exact h.symm).imp fun _ => .symm
  deg_surj d := let ⟨a, b, e⟩ := c.deg_surj d; ⟨b, a, (add_comm ..).trans e⟩
  irr_le := (mul_comm ..).trans_le c.irr_le

theorem map_irr_le (f : Map Y X) (e : Map W Y) : Y.irr.map e.ring ≤ (X.irr.map (f.comp e).ring).radical :=
  (Ideal.map_mono f.irr_le).trans ((Ideal.map_radical_le _).trans (by rw [Ideal.map_map]; rfl))

theorem Cartesian.paste_iff {e : Map W Y} {e' : Map W' Y'} {g'' : Map W' W} (c : Cartesian f g f' g') (w : e.comp g'' = g'.comp e') :
    Cartesian (f.comp e) g (f'.comp e') g'' ↔ Cartesian e g' e' g'' := by
  have r := c.ring.paste_horiz_iff (h₁₂ := CommRingCat.ofHom e.ring) (v₁₃ := CommRingCat.ofHom g''.ring) (h₂₂ := CommRingCat.ofHom e'.ring)
    congr(CommRingCat.ofHom ($w).ring)
  have p (a) : g'.deg (f.deg a) = f'.deg (g.deg a) := congr($(c.comm).deg a)
  have q (b) : g''.deg (e.deg b) = e'.deg (g'.deg b) := congr(($w).deg b)
  refine ⟨fun h => ⟨w, r.1 h.ring, fun {b} z z' => ?_, fun {a d} z => ?_, fun d => ?_, ?_⟩,
    fun h => ⟨(congrArg f.comp w).trans (congrArg (·.comp e') c.comm), r.2 h.ring, fun {a} z z' => ?_, fun z => ?_, fun d => ?_, ?_⟩⟩
  · obtain ⟨a, rfl, y⟩ := c.deg_exact (z'.trans (map_zero _).symm)
    rw [h.deg_inj z y, map_zero]
  · obtain ⟨b, d, rfl⟩ := c.deg_surj d
    obtain ⟨x, y, rfl⟩ := h.deg_exact (b := a - e.deg b) (c := d) (by simp [z, q])
    exact ⟨b + f.deg x, by simp_all, by simp [p]⟩
  · obtain ⟨a, b, z⟩ := h.deg_surj d
    exact ⟨a, _, z⟩
  · refine Ideal.le_radical.trans (le_trans ?_ (Ideal.radical_le_radical_iff.2 h.irr_le))
    rw [Ideal.radical_mul, Ideal.radical_mul]
    exact inf_le_inf_left _ (Ideal.radical_le_radical_iff.2 (f'.map_irr_le e'))
  · exact c.deg_inj (h.deg_inj z (by simp [p, z'])) z'
  · obtain ⟨b, rfl, y⟩ := h.deg_exact z
    obtain ⟨a, rfl, x⟩ := c.deg_exact y
    exact ⟨a, rfl, x⟩
  · obtain ⟨a, d, rfl⟩ := h.deg_surj d
    obtain ⟨b, d, rfl⟩ := c.deg_surj d
    exact ⟨a + e.deg b, d, by simp [q, add_assoc]⟩
  · have a := Ideal.radical_le_radical_iff.2 ((Ideal.map_mono (f := e'.ring) c.irr_le).trans (Ideal.map_radical_le _))
    have b := Ideal.radical_le_radical_iff.2 (e.map_irr_le g'')
    rw [Ideal.map_mul, Ideal.radical_mul, Ideal.map_map, Ideal.map_map] at a
    rw [w] at b
    refine Ideal.le_radical.trans (le_trans ?_ (Ideal.radical_le_radical_iff.2 h.irr_le))
    rw [Ideal.radical_mul, Ideal.radical_mul]
    exact le_inf inf_le_left ((inf_le_inf_right _ b).trans a)

theorem isPushout_of (w : f.comp g' = g.comp f')
    (ext : ∀ (C : Type) [CommRing C] (p q : Y'.A →+* C), p.comp g'.ring = q.comp g'.ring → p.comp f'.ring = q.comp f'.ring → p = q)
    (lift : ∀ (C : Type) [CommRing C] (p : Y.A →+* C) (q : X'.A →+* C), p.comp f.ring = q.comp g.ring →
      ∃ r : Y'.A →+* C, r.comp g'.ring = p ∧ r.comp f'.ring = q) :
    IsPushout (CommRingCat.ofHom f.ring) (CommRingCat.ofHom g.ring) (CommRingCat.ofHom g'.ring) (CommRingCat.ofHom f'.ring) := by
  choose r a b using fun s : PushoutCocone (CommRingCat.ofHom f.ring) (CommRingCat.ofHom g.ring) =>
    lift s.pt s.inl.hom s.inr.hom congr($(s.condition).hom)
  exact .of_isColimit (PushoutCocone.IsColimit.mk (f := CommRingCat.ofHom f.ring) (g := CommRingCat.ofHom g.ring)
    (inl := CommRingCat.ofHom g'.ring) (inr := CommRingCat.ofHom f'.ring) congr(CommRingCat.ofHom ($w).ring) (fun s => CommRingCat.ofHom (r s))
    (fun s => CommRingCat.hom_ext (a s)) (fun s => CommRingCat.hom_ext (b s))
    fun s m x y => CommRingCat.hom_ext (ext _ _ _ (congr(($x).hom).trans (a s).symm) (congr(($y).hom).trans (b s).symm)))

theorem cuts_cutMap (I : Ideal X.A) [X.Homog I] : (X.cutMap I).Cuts I := ⟨Ideal.Quotient.mk_surjective, Ideal.mk_ker, bijective_id, Ideal.le_radical⟩

theorem cuts_of_inverse {e : Map X Y} (h : f.comp e = .id X) (h' : e.comp f = .id Y) : f.Cuts ⊥ where
  surj a := ⟨_, congr(($h').ring a)⟩
  ker := (RingHom.injective_iff_ker_eq_bot _).1 (LeftInverse.injective (g := e.ring) fun a => congr(($h).ring a))
  deg := bijective_iff_has_inverse.2 ⟨e.deg, fun a => congr(($h).deg a), fun a => congr(($h').deg a)⟩
  irr_le := by simpa [h'] using e.map_irr_le f

theorem Cuts.cartesian {I : Ideal X.A} (c : g.Cuts I) (c' : g'.Cuts (I.map f.ring)) (w : f.comp g' = g.comp f') : Cartesian f g f' g' where
  comm := w
  ring := isPushout_of w (fun _ _ _ _ e _ => (RingHom.cancel_right c'.surj).1 e) fun C _ p q e => by
    have l : RingHom.ker g'.ring ≤ RingHom.ker p := c'.ker ▸ Ideal.map_le_iff_le_comap.2 fun a h =>
      congr($e a).trans ((congrArg q (c.ker.ge h)).trans q.map_zero)
    have z := g'.ring.liftOfSurjective_comp c'.surj ⟨p, l⟩
    refine ⟨_, z, (RingHom.cancel_right c.surj).1 ?_⟩
    rw [← e, RingHom.comp_assoc, show f'.ring.comp g.ring = g'.ring.comp f.ring from congr(($w.symm).ring), ← RingHom.comp_assoc, z]
  deg_inj _ h := c.deg.1 (h.trans (map_zero _).symm)
  deg_exact {b a} h := by
    obtain ⟨a, rfl⟩ := c.deg.2 a
    exact ⟨a, c'.deg.1 (congr(($w).deg a).trans h.symm), rfl⟩
  deg_surj d := (c'.deg.2 d).imp fun _ e => ⟨0, by simp [e]⟩
  irr_le := Ideal.mul_le_inf.trans (inf_le_left.trans c'.irr_le)

open Algebra.TensorProduct in
theorem exists_prod_ringHom {C : Type} [CommRing C] (p : X.A →+* C) (q : Y.A →+* C) (h : ∀ c, q (algebraMap k _ c) = p (algebraMap k _ c)) :
    ∃ r : (X.prod Y).A →+* C, r.comp (X.fst Y).ring = p ∧ r.comp (X.snd Y).ring = q := by
  let _ := (p.comp (algebraMap k X.A)).toAlgebra
  exact ⟨(productMap (⟨p, fun _ => rfl⟩ : X.A →ₐ[k] C) ⟨q, h⟩).toRingHom, RingHom.ext (productMap_left_apply _ _), RingHom.ext (productMap_right_apply _ _)⟩

theorem prod_ringHom_ext {C : Type} [CommRing C] {p q : (X.prod Y).A →+* C} (a : p.comp (X.fst Y).ring = q.comp (X.fst Y).ring)
    (b : p.comp (X.snd Y).ring = q.comp (X.snd Y).ring) : p = q := Algebra.TensorProduct.ringHom_ext a b

theorem pair_ring_fst (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : (f.pair g).ring.comp (X.fst Y).ring = f.ring := congr($(fst_pair f g).ring)
theorem pair_ring_snd (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : (f.pair g).ring.comp (X.snd Y).ring = g.ring := congr($(snd_pair f g).ring)

theorem cartesian_fst (f : Map Y X) [f.Linear] (W : Variety k) : Cartesian f (X.fst W) (f.prodMap (.id W)) (Y.fst W) where
  comm := (fst_pair ..).symm
  ring := isPushout_of (fst_pair ..).symm
    (fun _ _ p q a b => prod_ringHom_ext a (by simpa only [RingHom.comp_assoc, pair_ring_snd] using! congr(($b).comp (X.snd W).ring)))
    fun C _ p q e => by
      refine (exists_prod_ringHom p (q.comp (X.snd W).ring) fun c => ?_).imp fun r ⟨a, b⟩ => ⟨a, prod_ringHom_ext ?_ ?_⟩
      · simpa only [RingHom.comp_apply, Linear.commutes] using! congr($e.symm (algebraMap k _ c))
      · rw [RingHom.comp_assoc, pair_ring_fst, ← e, ← a]; rfl
      · rw [RingHom.comp_assoc, pair_ring_snd]; exact b
  deg_inj _ h := congr(($h).1)
  deg_exact {_ a} h := ⟨a.1, (congr(($h).1).trans (add_zero _)).symm, Prod.ext rfl (congr(($h).2).trans (zero_add _))⟩
  deg_surj d := ⟨d.1, (0, d.2), Prod.ext (show d.1 + (f.deg 0 + 0) = d.1 by simp) (show 0 + (0 + d.2) = d.2 by simp)⟩
  irr_le := le_trans (Ideal.mul_mono_right ((Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_right)).trans
    ((Ideal.map_map (X.snd W).ring _).trans (congrArg (Ideal.map · W.irr) (pair_ring_snd ..))).le)) Ideal.le_radical

theorem cartesian_snd (f : Map Y X) [f.Linear] (W : Variety k) : Cartesian f (W.snd X) ((Map.id W).prodMap f) (W.snd Y) where
  comm := (snd_pair ..).symm
  ring := isPushout_of (snd_pair ..).symm
    (fun _ _ p q a b => prod_ringHom_ext (by simpa only [RingHom.comp_assoc, pair_ring_fst] using! congr(($b).comp (W.fst X).ring)) a)
    fun C _ p q e => by
      refine (exists_prod_ringHom (q.comp (W.fst X).ring) p fun c => ?_).imp fun r ⟨b, a⟩ => ⟨a, prod_ringHom_ext ?_ ?_⟩
      · simpa only [RingHom.comp_apply, Linear.commutes] using! congr($e (algebraMap k _ c))
      · rw [RingHom.comp_assoc, pair_ring_fst]; exact b
      · rw [RingHom.comp_assoc, pair_ring_snd, ← e, ← a]; rfl
  deg_inj _ h := congr(($h).2)
  deg_exact {_ a} h := ⟨a.2, (congr(($h).2).trans (zero_add _)).symm, Prod.ext (congr(($h).1).trans (add_zero _)) rfl⟩
  deg_surj d := ⟨d.2, (d.1, 0), Prod.ext (show 0 + (d.1 + 0) = d.1 by simp) (show d.2 + (0 + f.deg 0) = d.2 by simp)⟩
  irr_le := (mul_comm ..).trans_le <| le_trans (Ideal.mul_mono_left ((Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_left)).trans
    ((Ideal.map_map (W.fst X).ring _).trans (congrArg (Ideal.map · W.irr) (pair_ring_fst ..))).le)) Ideal.le_radical

end RamanujanBound.Variety.Map
