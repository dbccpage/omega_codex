import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
import Gln.GaussianModel.Cohomology.Variety.DoubleCover
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Cartesian

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function GaussianCohomology

variable {k : Type} [Field k] {X Y X' Y' : Variety k}

namespace Map
variable {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y} [f.Linear] [g.Linear] [f'.Linear] [g'.Linear]

theorem Cartesian.overDiagonal (c : Cartesian f g f' g') : Cartesian ((Map.id X).pair (.id X)) (f.prodMap g) (g'.pair f') (f.comp g') := by
  have w : ((Map.id X).pair (.id X)).comp (f.comp g') = (f.prodMap g).comp (g'.pair f') := by simp [c.comm]
  have deg (a : X.G × X.G) : (f.prodMap g).deg a = ((f.deg a.1, g.deg a.2) : Y.G × X'.G) := Prod.ext (add_zero _) (zero_add _)
  refine ⟨w, isPushout_of w (fun C _ p q _ e => ?_) fun C _ p q e => ?_, fun {a} (s : a.1 + a.2 = 0) z => ?_,
    fun {b d} (e : g'.deg (f.deg b) = g'.deg d.1 + f'.deg d.2) => ?_, fun d => ?_, Ideal.mul_le_inf.trans (inf_le_right.trans (Eq.trans_le ?_ c.irr_le))⟩
  · refine congrArg CommRingCat.Hom.hom (c.ring.hom_ext (k := CommRingCat.ofHom p) (l := CommRingCat.ofHom q) (CommRingCat.hom_ext ?_) (CommRingCat.hom_ext ?_))
    · exact show p.comp g'.ring = q.comp g'.ring by rw [← pair_ring_fst g' f', ← RingHom.comp_assoc, e]; rfl
    · exact show p.comp f'.ring = q.comp f'.ring by rw [← pair_ring_snd g' f', ← RingHom.comp_assoc, e]; rfl
  · have a := congrArg (·.comp (X.fst X).ring) e
    have b := congrArg (·.comp (X.snd X).ring) e
    simp only [RingHom.comp_assoc, pair_ring_fst, pair_ring_snd] at a b
    obtain ⟨r, u, v⟩ := c.ring.exists_desc (CommRingCat.ofHom (q.comp (Y.fst X').ring)) (CommRingCat.ofHom (q.comp (Y.snd X').ring)) (CommRingCat.hom_ext (a.symm.trans b))
    refine ⟨r.hom, congr(($u).hom.comp f.ring).trans a.symm, prod_ringHom_ext ?_ ?_⟩
    · rw [RingHom.comp_assoc, pair_ring_fst]; exact congr(($u).hom)
    · rw [RingHom.comp_assoc, pair_ring_snd]; exact congr(($v).hom)
  · obtain ⟨p, q⟩ := Prod.mk_eq_zero.1 ((deg a).symm.trans z)
    have := c.deg_inj p (by rw [eq_neg_of_add_eq_zero_left s, map_neg, q, neg_zero])
    exact Prod.ext this (by rwa [this, zero_add] at s)
  · obtain ⟨a, p, q⟩ := c.deg_exact (b := f.deg b - d.1) (c := d.2) (by rw [map_sub, e, add_sub_cancel_left])
    exact ⟨((b - a, a) : X.G × X.G), sub_add_cancel b a, (deg _).trans (Prod.ext (by simp [p]) q)⟩
  · obtain ⟨a, b, e⟩ := c.deg_surj d
    exact ⟨0, ((a, b) : Y.G × X'.G), by rw [map_zero, zero_add]; exact e⟩
  · change (Y.irr.map (Y.fst X').ring * X'.irr.map (Y.snd X').ring).map _ = _
    rw [Ideal.map_mul, Ideal.map_map, Ideal.map_map, pair_ring_fst, pair_ring_snd]

theorem flat_ring_prodMap {e : Map Y' X'} [e.Linear] (a : f.ring.Flat) (b : e.ring.Flat) : (f.prodMap e).ring.Flat := by
  have : (f.prodMap e).ring = (Algebra.TensorProduct.map f.alg e.alg).toRingHom := prod_ringHom_ext
    ((pair_ring_fst ..).trans congr(($(Algebra.TensorProduct.map_comp_includeLeft f.alg e.alg)).toRingHom).symm)
    ((pair_ring_snd ..).trans congr(($(Algebra.TensorProduct.map_comp_includeRight f.alg e.alg)).toRingHom).symm)
  rw [this]
  exact RingHom.Flat.tensorProductMap (f := f.alg) (g := e.alg) a b

end Map

namespace Double
open ClassSpace GaussianFoundations.Laurent

variable {h : X.G} (D : X.Double h)

theorem cartesian_map (φ : Map Y X) {l : Y.G} (E : Y.Double l) (e : φ.deg h = l) (ef : φ.ring D.f = E.f) (eQ : φ.ring D.Q = E.Q) :
    Map.Cartesian φ D.proj (D.map φ E e ef eQ) E.proj := by
  have w : φ.comp E.proj = D.proj.comp (D.map φ E e ef eQ) := (D.proj_comp_lift ..).symm
  refine ⟨w, Map.isPushout_of w (fun C _ p q a b => RingHom.ext fun z => ?_) fun C _ p q c => ?_, fun _ z => z, fun {_ c} e => ⟨c, e.symm, rfl⟩,
    fun d => ⟨d, 0, by rw [map_zero, add_zero]; rfl⟩, Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩
  · obtain ⟨x, y, rfl⟩ := E.exists_eq z
    replace a (x : Y.A) : p (E.proj.ring x) = q (E.proj.ring x) := congr($a x)
    replace b : p E.w = q E.w := by simpa using congr($b D.w)
    simp only [map_add, _root_.map_mul, a, b]
  replace c (x : X.A) : p (φ.ring x) = q (D.proj.ring x) := congr($c x)
  obtain ⟨r, a, b⟩ : ∃ r : E.cover.A →+* C, (∀ x, r (E.proj.ring x) = p x) ∧ r E.w = q D.w :=
    ⟨E.liftRing p (q D.w) (by simpa [← ef, ← eQ, c] using congrArg q D.w_eq), fun x => show p x + p 0 * _ = _ by simp, show p 0 + p 1 * _ = _ by simp⟩
  refine ⟨r, RingHom.ext a, RingHom.ext fun z => ?_⟩
  obtain ⟨x, y, rfl⟩ := D.exists_eq z
  simp [a, b, c]

variable [X.Projective]

section
variable {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem push_proj_one : push D.proj (1 : ClassSpace D.cover R) = 1 + twist (-h) 1 := by
  have inj := D.proj.fromPush_injective D.cover.O injective_id
  let p := D.proj.fromPush D.cover.O
  let v : D.proj.push D.cover.O ⟶ X.O.twist (-h) := ⟨⟨⟨fun z => QuadraticAlgebra.im (p z), fun x y => congrArg QuadraticAlgebra.im (p.map_add x y)⟩,
    fun a z => (congrArg QuadraticAlgebra.im (p.map_smulₛₗ a z)).trans (show a * _ + 0 * _ + _ * 0 * _ = _ by simp)⟩,
    fun {g _} m => show _ ∈ X.deg (g + -h) from sub_eq_add_neg g h ▸ (D.proj.fromPush_mem m).2⟩
  rw [← ord_O, push_ord_of_le _ Map.Affine.out .of_finite, ← ord_O, twist_ord]
  refine (isAdditive_ord R).exact D.proj.toPushO v ⟨D.proj.coherent_of_bijOn (M := D.cover.O) .of_finite _ (D.proj.bijOn_fromPush _), Set.subset_univ _⟩
    (fun a b e => ?_) (fun z => ⟨fun e => ⟨QuadraticAlgebra.re (p z), inj ((D.proj.fromPush_toPushO _).trans (QuadraticAlgebra.ext rfl e.symm))⟩, ?_⟩) fun a => ?_
  · exact congrArg QuadraticAlgebra.re ((D.proj.fromPush_toPushO a).symm.trans ((congrArg p e).trans (D.proj.fromPush_toPushO b)))
  · rintro ⟨a, rfl⟩; exact congrArg QuadraticAlgebra.im (D.proj.fromPush_toPushO a)
  · exact (D.proj.fromPush_surjective D.cover.O surjective_id (⟨0, a⟩ : QuadraticAlgebra X.A D.Q D.f)).imp fun _ => congrArg QuadraticAlgebra.im

theorem one_eq_sections (s t : Map X D.cover) [s.Linear] [t.Linear] (hs : D.proj.comp s = .id X) (ht : D.proj.comp t = .id X)
    (sum : s.ring D.w + t.ring D.w = D.f) : (1 : ClassSpace D.cover R) = push s 1 + twist (-D.proj.deg h) (push t 1) := by
  have irr {s : Map X D.cover} (e : D.proj.comp s = .id X) : D.cover.irr.map s.ring ≤ X.irr.radical :=
    ((Ideal.map_map D.proj.ring s.ring).trans congr(X.irr.map ($e).ring)).trans_le Map.Affine.out
  have deg {s : Map X D.cover} (e : D.proj.comp s = .id X) : Bijective s.deg := by
    change Bijective (D.proj.comp s).deg
    rw [e]; exact bijective_id
  have S (a : X.A) : s.ring (D.proj.ring a) = a := congr(($hs).ring a)
  have T (a : X.A) : t.ring (D.proj.ring a) = a := congr(($ht).ring a)
  obtain ⟨c, hc⟩ : ∃ c, c = D.w - D.proj.ring (s.ring D.w) := ⟨_, rfl⟩
  have lin (z : D.cover.A) : D.proj.ring (t.ring z) * c = z * c := by
    obtain ⟨a, b, rfl⟩ := D.exists_eq z
    have e := congr(D.proj.ring (s.ring $(D.w_eq)))
    simp only [map_add, map_sub, _root_.map_mul, S, T, hc, eq_sub_of_add_eq' sum] at e ⊢
    linear_combination D.proj.ring b * (e - D.w_eq)
  let p := t.fromPush X.O
  let u : (t.push X.O).twist (-D.proj.deg h) ⟶ D.cover.O := ⟨⟨⟨fun z => D.proj.ring (p z) * c, by simp [add_mul]⟩, fun a z => by
    simp only [map_smulₛₗ, smul_eq_mul, _root_.map_mul, RingHom.id_apply]; linear_combination D.proj.ring (p z) * lin a⟩, fun {g _} m =>
    D.cover.mul_mem (D.proj.map_mem (t.fromPush_mem (g := g + -D.proj.deg h) m))
      (hc ▸ sub_mem D.w_mem (D.proj.map_mem (g := h) (Set.mem_of_mem_of_subset (s.map_mem D.w_mem) congr(X.deg (($hs).deg h)).le)))
      (eq_add_neg_iff_add_eq.1 congr(($ht).deg (g + -D.proj.deg h : D.cover.G)))⟩
  have inj := s.fromPush_injective X.O (deg hs).1
  rw [← ord_O (X := X), push_ord_of_le s (irr hs) .of_finite, push_ord_of_le t (irr ht) .of_finite, twist_ord, add_comm]
  refine (isAdditive_ord R).exact u s.toPushO (.of_finite (Set.subset_univ _)) (fun x y e => t.fromPush_injective X.O (deg ht).1 ?_) (fun z => ?_)
    fun z => ⟨D.proj.ring (s.fromPush X.O z), inj ((s.fromPush_toPushO _).trans (S _))⟩
  · have im (a : X.A) : QuadraticAlgebra.im (D.proj.ring a * c : D.cover.A) = a :=
      congrArg QuadraticAlgebra.im (Eq.trans (α := D.cover.A) (by rw [hc, map_neg, _root_.map_mul]; ring) (D.add_mul_w (-(a * s.ring D.w)) a))
    exact (im _).symm.trans ((congrArg QuadraticAlgebra.im e).trans (im _))
  rw [← map_eq_zero_iff _ inj, s.fromPush_toPushO]
  refine ⟨fun e => ?_, fun ⟨x, e⟩ => e ▸ show s.ring (D.proj.ring (p x) * c) = 0 by simp [hc, S]⟩
  obtain ⟨a, b, rfl⟩ := D.exists_eq z
  obtain ⟨x, q : p x = b⟩ := t.fromPush_surjective X.O (deg ht).2 b
  replace e := congrArg D.proj.ring e
  simp only [map_add, _root_.map_mul, map_zero, S] at e
  exact ⟨x, show D.proj.ring (p x) * c = _ by rw [q, hc]; linear_combination -e⟩

theorem pull_diagonal [X.IsSmooth] : pull (D.proj.prodMap D.proj) (push ((Map.id X).pair (.id X)) (1 : ClassSpace X R)) =
    push ((Map.id D.cover).pair (.id _)) 1 + push ((Map.id D.cover).pair D.inv) (twist (-D.proj.deg h) 1) := by
  let E := D.comap D.proj
  let q := D.map D.proj E rfl rfl rfl
  have sec (i : Map D.cover D.cover) (e : D.proj.comp i = D.proj) :
      ∃ (s : Map D.cover E.cover) (_ : s.Linear), E.proj.comp s = .id _ ∧ q.comp s = i ∧ s.ring E.w = i.ring D.w := by
    have I (a : X.A) : i.ring (D.proj.ring a) = D.proj.ring a := congr(($e).ring a)
    refine ⟨E.lift (.id _) (i.ring D.w) (Set.mem_of_mem_of_subset (i.map_mem D.w_mem) congr(D.cover.deg (($e).deg h)).le)
      (by simpa [I, E] using congrArg i.ring D.w_eq), inferInstance, E.proj_comp_lift .., D.map_ext ?_ (by simp [q]), E.lift_w ..⟩
    rw [← Maps.comp_assoc, D.proj_comp_lift, Maps.comp_assoc, E.proj_comp_lift, e]; rfl
  obtain ⟨s, _, a, b, c⟩ := sec (.id _) rfl
  obtain ⟨t, _, a', b', c'⟩ := sec D.inv D.proj_comp_inv
  have d : t.deg (-E.proj.deg (D.proj.deg h)) = -D.proj.deg h := (map_neg ..).trans congr(-($a').deg (D.proj.deg h))
  rw [pull_push (f' := E.proj.pair q) (D.cartesian_map D.proj E rfl rfl rfl).overDiagonal ((Map.flatOn_of_ring (Map.flat_ring_prodMap D.flat_proj D.flat_proj)).independent _),
    pull_one, E.one_eq_sections s t a a' (by rw [c, c']; simp [E]), ← push_twist, d, map_add, push_push, push_push]
  simp only [Maps.pair_comp, a, b, a', b']

end
end Double
end RamanujanBound.Variety
