import Gln.GaussianModel.Cohomology.Classes.Product.ExternalExactness
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Tor
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace

noncomputable section
namespace GaussianCohomology.Pairing
open RamanujanBound Variety Rep Function CategoryTheory TensorProduct Filter

variable {k : Type} [Field k] {W X Y : Variety k} {R S N : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]
  (P : Pairing k R S N) (E : X.Rep R) (F : X.Rep S)

def toProduct : E.toMod.tensor F.toMod ⟶ (P.product E F).toMod := (E.outer F).toMap P.both

theorem isMap_product : IsMap P.both (E.outer F) (P.product E F) (P.toProduct E F) := isMap ..

theorem toProduct_act (r s m n) : P.toProduct E F (E.act r m ⊗ₜ F.act s n) = (P.product E F).act (P.left r * P.right s) (P.toProduct E F (m ⊗ₜ n)) :=
  (P.isMap_product E F).act (r ⊗ₜ s) (m ⊗ₜ n)

theorem exists_product_lift (G : X.Rep N) (p : E.toMod.tensor F.toMod ⟶ G.toMod)
    (h : ∀ r s m n, p (E.act r m ⊗ₜ F.act s n) = G.act (P.left r * P.right s) (p (m ⊗ₜ n))) : ∃ q : P.product E F ⟶ G, ∀ z, q (P.toProduct E F z) = p z :=
  (P.isMap_product E F).exists_lift G p (outer_comm P.both G p.hom h)

variable {E F} in
theorem product_ext {G : X.Rep N} {p q : P.product E F ⟶ G} (e : ∀ m n, p (P.toProduct E F (m ⊗ₜ n)) = q (P.toProduct E F (m ⊗ₜ n))) : p = q :=
  (P.isMap_product E F).hom_ext fun z => z.inductionOn e fun _ _ a b => by simp only [map_add, a, b]

theorem like_product_times (V : X.Mod) : (P.product E (V.times S S)).Like ((E.tensor V).map P.left) := by
  have c := isMap (E.tensor V) P.left
  generalize (E.tensor V).toMap P.left = u at c
  generalize (E.tensor V).map P.left = G at u c
  obtain ⟨p, hp⟩ : ∃ p : E →ₗ[X.A] V ⊗[k] S →ₗ[X.A] G, ∀ m v s, p m (v ⊗ₜ s) = G.act (P.right s) (u (m ⊗ₜ v)) :=
    ⟨TensorProduct.curry (AlgebraTensorModule.lift ((G.act.comp P.right).toLinearMap.flip ∘ₗ u.hom) ∘ₗ
      (AlgebraTensorModule.assoc k X.A X.A E V S).symm.toLinearMap), fun _ _ _ => rfl⟩
  have act (r m v) : u (E.act r m ⊗ₜ v) = G.act (P.left r) (u (m ⊗ₜ v)) := c.act r (m ⊗ₜ v)
  obtain ⟨q, hq⟩ := P.exists_product_lift E (V.times S S) G (Mod.tensorDesc E.toMod (V.copies S) _ p fun _ _ m hm _ hn =>
    Mod.times_induction hn (fun v hv s => hp m v s ▸ G.act_mem _ (u.map_mem (E.tmul_mem V hm hv))) fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun r s m n => show p _ (V.actTimes S S s n) = G.act _ (p m n) from
      n.inductionOn (fun v t => by simp only [Mod.actTimes_tmul, hp, act, ← Module.End.mul_apply, ← map_mul, mul_assoc, smul_eq_mul, (P.commute r (s * t)).eq])
        fun _ _ a b => by simp only [map_add, a, b]
  replace hq (m v s) : q (P.toProduct E (V.times S S) (m ⊗ₜ (v ⊗ₜ s))) = _ := (hq _).trans (hp m v s)
  have key (r s m v) := P.toProduct_act E (V.times S S) r s m (v ⊗ₜ 1)
  simp only [Mod.actTimes_tmul, smul_eq_mul, mul_one] at key
  obtain ⟨w, hw⟩ := c.exists_lift (P.product E (V.times S S))
    (Mod.tensorMap (𝟙 E.toMod) (Mod.ofHom V (V.copies S) ((AlgebraTensorModule.mk k X.A V S).flip 1) fun _ _ h => Mod.tmul_mem_times h 1) ≫ P.toProduct E (V.times S S))
    fun r z => z.inductionOn (fun m v => by have := key r 1 m v; rwa [map_one, mul_one] at this) fun _ _ a b => by simp only [map_add, a, b]
  replace hw (m v) : w (u (m ⊗ₜ v)) = P.toProduct E (V.times S S) (m ⊗ₜ (v ⊗ₜ 1)) := hw _
  refine like_of_iso ⟨q, w, P.product_ext fun m n => ?_, c.hom_ext fun z => ?_⟩
  · exact n.inductionOn (fun v s => by simpa [hq, hw] using (key 1 s m v).symm) fun _ _ a b => by simp only [tmul_add, map_add, a, b]
  · exact z.inductionOn (by simp [hq, hw]) fun _ _ a b => by simp only [map_add, a, b]

theorem like_times_tensor (U V : X.Mod) : ((U.tensor V).times R R).Like ((U.times R R).tensor V) :=
  let e := AlgebraTensorModule.rightComm k X.A X.A U V R
  like_of_bijective ⟨⟨e.toLinearMap, fun h => Mod.times_induction (M := U.tensor V) h (fun _ h r => Mod.tensor_induction h
    (fun _ _ _ a _ b c => (U.copies R).tmul_mem V (Mod.tmul_mem_times a r) b c) fun _ _ a b => by rw [add_tmul, map_add]; exact add_mem a b)
      fun _ _ a b => by rw [map_add]; exact add_mem a b⟩, fun r z => z.inductionOn
        (fun z _ => z.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [add_tmul, map_add, a, b]) fun _ _ a b => by simp only [map_add, a, b]⟩ e.bijective

theorem like_pull_product (f : Map Y X) [f.Linear] : ((P.product E F).pull f).Like (P.product (E.pull f) (F.pull f)) := by
  have e := f.pullTensor_toPull E.toMod F.toMod
  generalize f.pullTensor E.toMod F.toMod = t at e
  refine ((P.isMap_product E F).pull f).like.symm.trans (Like.map (like_of_bijective (E := (E.outer F).pull f) (F := (E.pull f).outer (F.pull f))
    ⟨t.hom, fun r z => ?_⟩ (Mod.equiv t).bijective) _)
  refine r.inductionOn (fun r s => ?_) fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]
  induction z using Map.Pull.induction with
  | add _ _ a b => simp only [map_add, a, b]
  | smul _ _ a => simp only [LinearMap.map_smul, a]
  | of z => exact z.inductionOn (fun m n => (e (E.act r m) (F.act s n)).trans (congrArg ((E.pull f).actOuter (F.pull f) (r ⊗ₜ s)) (e m n)).symm)
                fun _ _ a b => by simp only [map_add, a, b]

theorem like_pull_twice (f : Map Y X) (g : Map W Y) {c : Map W X} [f.Linear] [g.Linear] [c.Linear] (e : f.comp g = c) : (E.pull c).Like ((E.pull f).pull g) := by
  refine like_of_bijective ⟨(f.pullComp E.toMod g e).hom, fun r z => ?_⟩ (Mod.equiv (f.pullComp E.toMod g e)).bijective
  exact congr($(show c.pullMap (E.op r) ≫ (f.pullComp E.toMod g e).hom = (f.pullComp E.toMod g e).hom ≫ g.pullMap (f.pullMap (E.op r)) from
    c.pull_ext (by simp)).hom z)

theorem like_pull_self : (E.pull (.id X)).Like E := by
  refine like_of_bijective ⟨(Map.pullId E.toMod).hom, fun r z => ?_⟩ (Mod.equiv (Map.pullId E.toMod)).bijective
  exact congr($(show (Map.id X).pullMap (E.op r) ≫ (Map.pullId E.toMod).hom = (Map.pullId E.toMod).hom ≫ E.op r from Map.pull_ext _ (by simp)).hom z)

variable (F : Y.Rep S)

theorem like_pull_box (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : ((P.box E F).pull (f.pair g)).Like (P.product (E.pull f) (F.pull g)) :=
  (P.like_pull_product ..).trans (P.product_congr (like_pull_twice E _ _ (f.fst_pair g)).symm (like_pull_twice F _ _ (f.snd_pair g)).symm)

theorem like_diagonal (F : X.Rep S) : ((P.box E F).pull ((Map.id X).pair (.id X))).Like (P.product E F) :=
  (P.like_pull_box ..).trans (P.product_congr (like_pull_self E) (like_pull_self F))

theorem like_product_map {R' S' : Type} [Ring R'] [Algebra k R'] [Ring S'] [Algebra k S'] (φ : R' →ₐ[k] R) (ψ : S' →ₐ[k] S) (E : X.Rep R') (F : X.Rep S') :
    (P.product (E.map φ) (F.map ψ)).Like ((P.comap φ ψ).product E F) :=
  let ⟨_, B⟩ := P.exists_boxes (E.map φ) (F.map ψ)
  (P.like_diagonal ..).symm.trans (((B.comap (isMap ..) (isMap ..)).like_box.symm.pull _).trans (like_diagonal ..))

variable {E} {q : Map W (X.prod Y)}

theorem flat_second : (X.snd Y).FlatOn .univ := fun _ _ _ i => .of_injective <| Map.pullLin_injective _
  (by exact (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat Y.A (Y.A ⊗[k] X.A))).comp
        (.of_bijective (f := (Algebra.TensorProduct.comm k Y.A X.A).toRingHom) (Algebra.TensorProduct.comm k Y.A X.A).bijective)) i

theorem acyclic_box (s : E.IsFree) (h : ((X.snd Y).comp q).FlatOn .univ) : q.Acyclic .univ (P.box E F).toMod := by
  obtain ⟨V, _, _, _, _, -, -, g, e⟩ := s
  have free {Z : Variety k} (f : Map (X.prod Y) Z) [f.Linear] : ((Z.O.times R V).pull f).Like ((X.prod Y).O.times R V) :=
    (ClassSpace.Line.like_pull_times ..).trans (like_of_bijective (Mod.timesMap f.pullStructureSheafIso.hom .id) (AlgebraTensorModule.congr (Mod.equiv f.pullStructureSheafIso) (.refl k V)).bijective)
  have l : (P.box (X.O.times R V) F).Like ((P.product (Y.O.times R V) F).pull (X.snd Y)) :=
    (P.product_congr ((free _).trans (free _).symm) (.refl _)).trans (P.like_pull_product ..).symm
  have a := ((Map.acyclic_pull_iff (flat_second.acyclic _) q).2 (h.acyclic _)).of_like l.symm.mod (Set.mapsTo_univ ..)
  exact (q.acyclic_of_equiv (V := (P.box (X.O.times R V) F).toMod.twist (g, 0)) a (.refl ..)).of_like
    ((P.box_congr e (like_of_iso F.twistZero).symm).trans (P.like_box_twist (X.O.times R V) F g 0)).symm.mod (Set.mapsTo_univ ..)

theorem null_tor_box [RegularRing R] [RegularRing S] (h : ((X.snd Y).comp q).FlatOn .univ) {n i : ℕ} (s : E.Syzygy n)
    (z : ∀ V, W.Null (q.tor V (i + n + 1))) : W.Null (q.tor (P.box E F).toMod (i + 1)) := by
  induction n generalizing E i with
  | zero => exact z _
  | succ n ih =>
    obtain ⟨L, Q, s, f, t⟩ := s
    obtain ⟨_, _, _, u, v, s, a, b, c⟩ := P.short_box_left s F
    exact (q.rightExact.like_tor a.symm.mod _).null <| (((P.acyclic_box F f h).of_like b.mod (Set.mapsTo_univ ..)).like_shift s i).null <|
      (q.rightExact.like_tor c.mod _).null (ih (i := i + 1) t (by rwa [add_right_comm i 1 n]))

end GaussianCohomology.Pairing
