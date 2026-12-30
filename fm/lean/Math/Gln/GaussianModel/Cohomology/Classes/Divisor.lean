import Gln.GaussianModel.Cohomology.Classes.RingIndependence
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.RegularSequence
import Gln.GaussianModel.Ramanujan.Variety.Koszul.RegularQuotient

namespace GaussianCohomology.Divisor
open RamanujanBound Variety Function Finset TensorProduct
open CategoryTheory hiding Mod

variable {k : Type} [Field k] {X Y : Variety k} {f : Map Y X} {R : Type} [Ring R] [Algebra k R] {E K L G : X.Rep R}

theorem like_coker (u : K ⟶ L) (v : L ⟶ G) (e : X.ExactOn .univ u.mod.hom v.mod.hom) (s : X.SurjOn .univ v.mod.hom) : (Rep.coker u).Like G := by
  have t := ShortExact.of_on (f := (Rep.fromImage u).mod) (g := v.mod) (.of_injective Subtype.val_injective)
    ((SurjOn.of_surjective (Mod.toImage_surjective u.mod)).exactOn_comp.1 e) s
  exact (Rep.like_coker (u := Rep.fromImage u) (v := Rep.toCoker u) (.sub _)).symm.trans (Rep.like_coker (u := Rep.fromImage u) (v := v) t)

theorem like_periodic (u : K ⟶ L) (w : L →ₗ[X.A] K) {d : X.G} (mem : ∀ {g m}, m ∈ L.deg g → w m ∈ K.deg (g + d))
    (comm : ∀ r m, w (L.act r m) = K.act r (w m)) (a : Exact w u.hom) (b : Exact u.hom w) : (Rep.coker u).Like ((Rep.ker u).twist d) :=
  like_coker (G := (Rep.ker u).twist d) u ⟨⟨w.codRestrict u.mod.hom.ker a.apply_apply_eq_zero, mem⟩, fun r m => Subtype.ext (comm r m)⟩
    (.of_exact fun m => Subtype.ext_iff.trans (b m)) (.of_surjective fun m => ((a m.1).1 m.2).imp fun _ => Subtype.ext)

theorem like_tensor {V : X.Mod} (e : E.toMod.tensor V ≅ G.toMod) (c : ∀ r m v, e.hom (E.act r m ⊗ₜ v) = G.act r (e.hom (m ⊗ₜ v))) : (E.tensor V).Like G :=
  Rep.like_of_mod (E := E.tensor V) e fun r => Mod.tensor_ext (c r)

theorem like_tensor_twist (E : X.Rep R) (V : X.Mod) (g : X.G) : (E.tensor (V.twist g)).Like ((E.tensor V).twist g) :=
  like_tensor (G := (E.tensor V).twist g) (E.toMod.tensorTwist V g) fun _ _ _ => rfl

theorem like_tensor_line (E : X.Rep R) (g : X.G) : (E.tensor (X.O.twist g)).Like (E.twist g) :=
  like_tensor (G := E.twist g) (E.toMod.tensorLine g) fun r m (a : X.A) => ((E.act r).map_smul a m).symm

theorem like_tensor_pi (E : X.Rep R) {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → X.Mod) : (E.tensor (.pi V)).Like (.pi fun i => E.tensor (V i)) :=
  like_tensor (G := .pi fun i => E.tensor (V i)) (E.toMod.tensorPi V) fun _ _ _ => rfl

theorem like_tensor_quot [f.Linear] {I : Ideal X.A} [X.O.Homog I] (c : f.Cuts I) (E : X.Rep R) : (E.tensor (X.O.quot I)).Like ((E.pull f).push f) := by
  have : X.Homog I := .of_mod ‹_›
  refine (like_tensor (G := E.modIdeal I) (E.toMod.tensorQuot I) fun r m => Ideal.Quotient.mk_surjective.forall.2 fun a => ?_).trans
    (Rep.like_of_bijective (Variety.Rep.desc (E := E) (F := (E.pull f).push f)
      ⟨f.unit E.toMod, fun r m => (LinearMap.congr_fun (Identify.unit_natural f (E.op r)) m).symm⟩ (c.ker_unit E.toMod).ge)
      ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (c.ker_unit E.toMod).symm), fun x =>
        let ⟨a, h⟩ := c.unit_surjective E.toMod x; ⟨Submodule.Quotient.mk a, h⟩⟩)
  have e (m : E) : (E.toMod.tensorQuot I).hom (m ⊗ₜ Ideal.Quotient.mk I a) = Submodule.Quotient.mk (a • m) := quotTensorEquivQuotSMul_mk_tmul I a m
  exact (e _).trans ((congrArg ((E.modIdeal I).act r) (e m)).trans (by simp)).symm

theorem short_tensor {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} (s : Tor.Near .univ u v) (a : E.toMod.rightExact.Acyclic .univ W) :
    (E.tensor U).Short (E.tensor V) (E.tensor W) :=
  .of_on (Rep.tensorMap (𝟙 E) u) (Rep.tensorMap (𝟙 E) v) ((injOn_lTensor_iff E).2 (a.near_injOn s))
    (.of_exact (lTensor_exact E s.exact s.surj)) (.of_surjective (LinearMap.lTensor_surjective E s.surj))

theorem acyclic_twist {M V : X.Mod} (g : X.G) (a : M.rightExact.Acyclic .univ V) : M.rightExact.Acyclic .univ (V.twist g) :=
  fun i => (V.twist_tor M g _).disjoint_iff.2 (a i)

theorem injective_of_free {s : X.Form} (r : X.RegularSeq X.A [s.val]) (l : L.IsFree) : Injective (LinearMap.lsmul X.A (L.H 0) s.val) := by
  have key (M : X.Mod) (t : X.torsion M = ⊥) (i : X.InjOn .univ (LinearMap.lsmul X.A M s.val)) : Injective (LinearMap.lsmul X.A M s.val) :=
    LinearMap.ker_eq_bot.1 (eq_bot_mono (null_submodule.1 ((Mod.injOn_univ (M.mul s)).1 i)) t)
  obtain ⟨V, _, _, _, _, _, _, g, e⟩ := l
  have free : X.RegularSeq (X.A ⊗[k] V) [s.val] := regularSeq_singleton.2 <|
    (injOn_congr (.of_bijective (TensorProduct.lid X.A (X.A ⊗[k] V)).bijective) (.of_injective (TensorProduct.lid X.A (X.A ⊗[k] V)).injective)
      (ext' fun b m => (mul_smul s.val b m).symm)).1 ((regularSeq_singleton.1 r).rTensor (Q := X.A ⊗[k] V) fun _ _ => inferInstance)
  have reg := regularSeq_singleton.1 (((e.symm.trans L.like_H).congr (fun E => X.RegularSeq E [s.val]) fun _ _ _ i =>
    propext (RegularSeq.of_isoOn (i.mono (Set.subset_univ _)))).mp free)
  exact key (L.H 0).toMod (X.torsion_H L) reg

variable [X.Projective] [Y.Projective] [f.Linear] [Norm R] [Neumann R]

theorem twist_foldr {ι : Type} [DecidableEq ι] (s : ι → X.Form) (x : ClassSpace X R) {l : List ι} (n : l.Nodup) :
    (-1 : ℝ) ^ l.length • ClassSpace.twist (∑ i ∈ l.toFinset, (s i).deg) ((l.map s).foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x) =
      ∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have out : i ∉ l.toFinset := by simpa using (List.nodup_cons.1 n).1
    have e : ∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #(insert i T) • ClassSpace.twist (∑ i ∈ insert i T, (s i).deg) x =
        -ClassSpace.twist (s i).deg (∑ T ∈ l.toFinset.powerset, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) x) := by
      rw [map_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun T m => by simp [notMem_of_mem_powerset_of_notMem m out, pow_succ]
    rw [List.toFinset_cons, sum_powerset_insert out, e, ← ih n.of_cons, sum_insert out]
    simp [pow_succ, smul_sub, ← sub_eq_add_neg, neg_add_eq_sub]

theorem cl_tensor_koszul {n : ℕ} {s : Fin n → X.Form} (r : X.RegularSeq X.A (.ofFn fun i => (s i).val)) (e : E.IsSheaf)
    (a : E.toMod.rightExact.Acyclic .univ ((X.O.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg))) :
    (-1 : ℝ) ^ n • (E.tensor ((X.O.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg))).cl =
      ∑ T : Finset (Fin n), (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl := by
  have line (g : X.G) := (like_tensor_line E g).symm.isSheaf (e.twist g)
  have pi (p : ℕ) := like_tensor_pi E fun T : {T : Finset (Fin n) // #T = p} => X.O.twist (∑ i ∈ T.1, (s i).deg)
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (n + 1)) fun T _ => mem_range_succ_iff.2 (card_finset_fin_le T)]
  refine Eq.trans (by simp [pow_succ]) (RegularSeq.koszul_induction (M := X.O) r (P := fun p Q => E.toMod.rightExact.Acyclic .univ Q → (E.tensor Q).IsSheaf ∧
    -(-1 : ℝ) ^ p • (E.tensor Q).cl = ∑ q ∈ range p, ∑ T : Finset (Fin n) with #T = q, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl) ?_ ?_ a).2
  · intro Q _ _
    have z : X.Null (E.tensor Q) := .of_subsingleton
    exact ⟨Rep.isSheaf_of_null z, by simp [ClassSpace.cl_of_null z]⟩
  intro p _ Q Q' u v i x o ih a
  have flat : Module.Flat X.A (X.O.koszul s p) := inferInstanceAs (Module.Flat X.A ({T : Finset (Fin n) // #T = p} → X.A))
  obtain ⟨q, ih⟩ := ih fun j => ((RightExact.acyclic_of_flat flat).shift_iff (S := .univ) ⟨i, x, o⟩ j).1 (a _)
  have t := short_tensor ⟨i, x, o⟩ a
  have q' := t.isSheaf₃ q ((pi p).symm.isSheaf (.pi fun _ => line _))
  have sum : ∑ T : Finset (Fin n) with #T = p, (-1 : ℝ) ^ #T • ClassSpace.twist (∑ i ∈ T, (s i).deg) E.cl = (-1 : ℝ) ^ p • (E.tensor (X.O.koszul s p)).cl := by
    rw [(pi p).cl, ClassSpace.cl_pi fun _ => line _, smul_sum, sum_subtype (p := fun T => #T = p) _ (by simp)]
    exact sum_congr rfl fun T _ => by rw [T.2, ClassSpace.twist_cl, (like_tensor_line E _).cl]
  exact ⟨q', by rw [sum_range_succ, ← ih, sum, t.cl q q']; module⟩

theorem push_pull_regularSeq {l : List X.Form} (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) (x : ClassSpace X R) :
    ClassSpace.push f (ClassSpace.pull f x) = l.foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x := by
  have := c.finiteTor r
  obtain ⟨T, val⟩ : ∃ T : ClassSpace X R →L[ℝ] ClassSpace X R, ∀ x, T x = l.foldr (fun s x => x - ClassSpace.twist (-s.deg) x) x :=
    l.rec ⟨.id _ _, fun _ => rfl⟩ fun s _ ⟨T, e⟩ => ⟨T - ClassSpace.twist (-s.deg) ∘L T, by simp [e]⟩
  obtain ⟨d, syz⟩ := (ClassSpace.eventually_syzygy f 0).exists
  refine congr($(ClassSpace.ext_syzygy (S := ClassSpace.push f ∘L ClassSpace.pull f) (T := T) d fun E e => ?_) x).trans (val x)
  obtain ⟨a, p⟩ := syz R E e
  obtain ⟨n, s, rfl⟩ : ∃ n, ∃ s : Fin n → X.Form, .ofFn s = l := ⟨_, _, List.ofFn_get l⟩
  replace c : f.Cuts (Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule X.A X.O)) := by convert c; simp [Ideal.ofList, Set.range]
  have : X.Homog (Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule X.A X.O)) := .of_mod (X.O.homog_smul _)
  have x := cl_tensor_koszul (s := s) (by rwa [List.map_ofFn] at r) e.isSheaf (acyclic_twist _ fun i => (c.tor_iff E.toMod i).1 (a i))
  have y := twist_foldr s E.cl (List.nodup_finRange n)
  rw [List.toFinset_finRange, powerset_univ, ← x, List.length_finRange, (like_tensor_twist E _ _).cl, ← ClassSpace.twist_cl, ← List.ofFn_eq_map] at y
  rw [ContinuousLinearMap.comp_apply, ClassSpace.pull_cl f e.isSheaf a, ClassSpace.push_cl_of_le f c.irr_le p, val, ← (like_tensor_quot c E).cl]
  simpa only [ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero] using congrArg (ClassSpace.twist (-∑ i, (s i).deg)) (smul_right_injective _ (by simp) y).symm

theorem push_pull_divisor {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) (x : ClassSpace X R) :
    ClassSpace.push f (ClassSpace.pull f x) = x - ClassSpace.twist (-s.deg) x := push_pull_regularSeq (l := [s]) (by simpa) r x

omit [X.Projective] [Y.Projective] [Norm R] [Neumann R] in
theorem like_factorisation {s : X.Form} (c : f.Cuts (.span {s.val})) (u : K ⟶ L) (i : Injective u.hom) (j : Injective (LinearMap.lsmul X.A L s.val))
    (z : ∀ l, ∃ m, u m = s.val • l) : (Rep.coker (Rep.pullMap u f)).Like ((Rep.ker (Rep.pullMap u f)).twist (f.deg s.deg)) := by
  obtain ⟨w, e⟩ := Mod.exists_lift (L.toMod.mul s) (i := Mod.twistMap u.mod s.deg) i z
  obtain ⟨w, e, mem⟩ : ∃ w : L →ₗ[X.A] K, (∀ l, u (w l) = s.val • l) ∧ ∀ {g m}, m ∈ (f.pull L.toMod).deg g → f.pullLin w m ∈ (f.pull K.toMod).deg (g + f.deg s.deg) :=
    ⟨w.hom, fun l => congr(($e).hom l), fun h => (f.pullTwist K.toMod s.deg).hom.map_mem ((f.pullMap w).map_mem h)⟩
  have e' (m : K) : w (u m) = s.val • m := i ((e _).trans (map_smul ..).symm)
  have key {M N : X.Mod} (u : M →ₗ[X.A] N) (w : N →ₗ[X.A] M) (i : Injective u) (e : ∀ l, u (w l) = s.val • l) : Exact (f.pullLin w) (f.pullLin u) := by
    have zero (n : N) : f.toPull N n = 0 ↔ ∃ l, u (w l) = n := by
      rw [← LinearMap.mem_ker, f.ker_toPull c.surj, c.ker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]; simp [e]
    refine .of_comp_of_mem_range (funext ((f.toPull_surjective c.surj N).forall.2 fun n => (zero _).2 ⟨n, rfl⟩))
      ((f.toPull_surjective c.surj M).forall.2 fun m z => ?_)
    obtain ⟨n, z⟩ := (zero _).1 z
    exact ⟨f.toPull N n, congrArg (f.toPull M) (i z)⟩
  refine like_periodic (Rep.pullMap u f) (f.pullLin w) mem (fun r => (f.toPull_surjective c.surj L.toMod).forall.2 fun l => ?_)
    (key (M := K.toMod) (N := L.toMod) u.hom w i e) (key (M := L.toMod) (N := K.toMod) w u.hom (fun a b h => j ((e a).symm.trans (h ▸ e b))) e')
  exact congrArg (f.toPull K) (show w (L.act r l) = K.act r (w l) from i (by simp [e]))

theorem pull_push_divisor {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) (y : ClassSpace Y R) :
    ClassSpace.pull f (ClassSpace.push f y) = y - ClassSpace.twist (-f.deg s.deg) y := by
  have := c.finiteTor_divisor r
  have acyclic (L : X.Rep R) (j : Injective (LinearMap.lsmul X.A L s.val)) : f.Acyclic .univ L.toMod :=
    Map.Cuts.acyclic (l := [s]) (by simpa) r (regularSeq_singleton.2 (.of_injective j))
  have four {K L E : Y.Rep R} (u : K ⟶ L) (a : K.IsSheaf) (e : E.IsSheaf) (x : (Rep.coker u).Like E) (y : (Rep.coker u).Like ((Rep.ker u).twist (f.deg s.deg))) :
      L.cl - K.cl = E.cl - ClassSpace.twist (-f.deg s.deg) E.cl := by
    have ker := Rep.isSheaf_twist.1 ((x.symm.trans y).isSheaf e)
    have t : (Rep.ker u).Short K (Rep.image u) := .of_exact (Rep.fromKer u) (Rep.toImage u) Subtype.val_injective
      (fun m => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map u.hom m)) (Mod.toImage_surjective u.mod)
    rw [(Rep.Short.of_shortExact (Rep.fromImage u) (Rep.toCoker u) (.sub _)).cl (t.isSheaf₃ ker a) (x.symm.isSheaf e), t.cl ker (t.isSheaf₃ ker a), ← x.cl, y.cl,
      ← ClassSpace.twist_cl, ClassSpace.twist_twist, neg_add_cancel, ClassSpace.twist_zero]
    abel
  have key {K L G : X.Rep R} (u : K ⟶ L) (v : L ⟶ G) (h : Injective u.hom ∧ Exact u.hom v.hom ∧ X.SurjOn .univ v.hom) (l : L.IsSheaf) (g : G.IsSheaf)
      (j : Injective (LinearMap.lsmul X.A L s.val)) (z : ∀ m : G, s.val • m = 0) {E : Y.Rep R} (e : E.IsSheaf) (x : (G.pull f).Like E) :
      ClassSpace.pull f G.cl = E.cl - ClassSpace.twist (-f.deg s.deg) E.cl := by
    have t := Rep.Short.of_on u v (.of_injective h.1) (.of_exact h.2.1) h.2.2
    have a := acyclic K fun a b e => h.1 (j (by simpa using congrArg u.hom e))
    have p := t.isSheaf₁ l g
    rw [eq_sub_of_add_eq' (t.cl p g).symm, map_sub, ClassSpace.pull_cl f l (acyclic L j), ClassSpace.pull_cl f p a]
    exact four (Rep.pullMap u f) (p.pull f a) e ((like_coker (Rep.pullMap u f) (Rep.pullMap v f) (ExactOn.pull (u := u.mod) (v := v.mod) f (.of_exact h.2.1) h.2.2)
      (SurjOn.pull (u := v.mod) f h.2.2)).trans x) (like_factorisation c u h.1 j fun l => (h.2.1 _).1 (by rw [map_smul, z]))
  refine DFunLike.congr_fun (ClassSpace.ext_sheaf (S := ClassSpace.pull f ∘L ClassSpace.push f) (T := ContinuousLinearMap.id ℝ (ClassSpace Y R) - ClassSpace.twist (-f.deg s.deg)) fun E e => ?_) y
  have x : ((E.push f).pull f).Like E := by
    have val (m) : f.counit E.toMod (f.toPull _ m) = f.fromPush E.toMod m := f.descLin_toPull _ m
    exact Rep.like_of_bijective (E := (E.push f).pull f) (F := E)
      ⟨f.counit E.toMod, fun r => LinearMap.congr_fun (congrArg Variety.Mod.Hom.hom (f.adjunction.counit.naturality (E.op r)))⟩
      ⟨(f.toPull_surjective c.surj (f.push E.toMod)).forall₂.2 fun a b h => congrArg _ (f.fromPush_injective _ c.deg.1 ((val a).symm.trans (h.trans (val b)))),
        (f.fromPush_surjective _ c.deg.2).forall.2 fun m => ⟨_, val m⟩⟩
  have z (m : E.push f) : s.val • m = 0 := f.fromPush_injective E.toMod c.deg.1 (by simp [show f.ring s.val = 0 from c.ker.ge (Ideal.mem_span_singleton_self _)])
  have g := ClassSpace.isSheaf_push_of_le f c.irr_le e
  rw [ContinuousLinearMap.comp_apply, ClassSpace.push_cl_of_le f c.irr_le e]
  generalize E.push f = G at x z g
  obtain ⟨K, L, t, l⟩ : ∃ K L : X.Rep R, K.Short L G ∧ L.IsFree := by
    obtain ⟨h, a, hh, reg⟩ := g
    obtain ⟨_, _, _, res⟩ := Rep.exists_resolution hh a
    obtain ⟨K, rfl, t⟩ := res R G reg
    exact ⟨_, _, (t 0).1, Rep.isFree_free _ ((t 0).2.1.fine.space 0) _⟩
  obtain ⟨u, v, h⟩ := t.exists_exact
  rw [G.like_H.cl]
  exact key u v h (L.like_H.isSheaf l.isSheaf) (G.like_H.isSheaf g) (injective_of_free r l) (smul_H_eq_zero z) e ((G.like_H.pull f).symm.trans x)

end GaussianCohomology.Divisor
