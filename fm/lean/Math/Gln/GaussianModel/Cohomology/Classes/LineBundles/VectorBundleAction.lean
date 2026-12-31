import Gln.GaussianModel.Cohomology.Classes.LineBundles.Defs
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Finset Line CategoryTheory TensorProduct

section
variable {k : Type} [Field k] {X Y : Variety k} {R : Type} [Ring R] [Algebra k R] {U V W : X.Mod} {E F G : X.Rep R}

theorem _root_.RamanujanBound.Variety.Rep.Short.tensor (s : E.Short F G) (b : X.FlatOn .univ V) : (E.tensor V).Short (F.tensor V) (G.tensor V) := by
  obtain ⟨E', F', G', u, v, s, e, f, g⟩ := s
  exact (Rep.Short.of_shortExact (tensorMap u (𝟙 V)) (tensorMap v (𝟙 V)) (.of_on (b.injOn_rTensor (.of_injective s.inj))
    (b.exactOn_rTensor (.of_exact s.exact)) ((Variety.SurjOn.of_surjective s.surj).rTensor V))).congr (e.symm.tensor V) (f.symm.tensor V) (g.symm.tensor V)

theorem _root_.RamanujanBound.Variety.Rep.short_tensor (E : X.Rep R) {u : U ⟶ V} {v : V ⟶ W} (s : X.ShortExact u.hom v.hom) (b : X.FlatOn .univ W) :
    (E.tensor U).Short (E.tensor V) (E.tensor W) :=
  .of_shortExact (tensorMap (𝟙 E) u) (tensorMap (𝟙 E) v)
    (.of_on (b.injOn_lTensor_of_coker (Q := E) (s.injOn _) (s.exactOn _) (s.surjOn _)) ((s.exactOn _).lTensor E (s.surjOn _)) ((s.surjOn _).lTensor E))

namespace Line

theorem like_tensor (e : E.toMod.tensor V ≅ F.toMod) (h : ∀ r m v, e.hom (E.act r m ⊗ₜ v) = F.act r (e.hom (m ⊗ₜ v))) : (E.tensor V).Like F :=
  like_of_bijective ⟨e.hom, fun r x => x.inductionOn (h r) fun _ _ a b => by simp only [map_add, a, b]⟩ (Mod.equiv e).bijective

variable (E)

theorem like_line (g : X.G) : (E.tensor (X.O.twist g)).Like (E.twist g) :=
  like_tensor (F := E.twist g) (E.toMod.tensorLine g) fun r m a => ((E.act r).map_smul a m).symm

theorem short_line (U : X.Mod) (g : X.G) : (E.tensor U).Short (E.tensor (U.prod (X.O.twist g))) (E.twist g) :=
  (E.short_tensor (u := U.inl (X.O.twist g)) (v := U.snd (X.O.twist g)) (.of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective)
    (bundle_of_flat (M := X.A)).flat).congr (.refl _) (.refl _) (like_line E g)

theorem like_pull_tensor (V : X.Mod) (f : Map Y X) [f.Linear] : ((E.tensor V).pull f).Like ((E.pull f).tensor (f.pull V)) := by
  have c (r : R) : ((E.tensor V).pull f).op r ≫ (f.pullTensor E.toMod V).hom = (f.pullTensor E.toMod V).hom ≫ ((E.pull f).tensor (f.pull V)).op r :=
    f.pull_ext fun x => x.inductionOn (fun m v => (f.pullTensor_toPull E.toMod V (E.act r m) v).trans
      (congrArg (((E.pull f).tensor (f.pull V)).act r) (f.pullTensor_toPull E.toMod V m v)).symm) fun _ _ a b => by simp only [map_add, a, b]
  exact like_of_bijective ⟨(f.pullTensor E.toMod V).hom, fun r m => congr($(c r).hom m)⟩ (Mod.equiv (f.pullTensor E.toMod V)).bijective

@[elab_as_elim] theorem bundle_induction [X.Projective] {P : X.Mod → Prop} (b : X.Bundle V) (null : ∀ V : X.Mod, X.Null V → P V)
    (step : ∀ (U : X.Mod) g, X.Bundle U → P U → P (U.prod (X.O.twist g)))
    (res : ∀ K L : ℕ → X.Mod, (∀ {R : Type} [Ring R] [Algebra k R] (E : X.Rep R) j, (E.tensor (K (j + 1))).Short (E.tensor (L j)) (E.tensor (K j))) →
      (∀ j, X.Bundle (L j)) → (∀ j, P (L j)) → P (K 0)) : P V := by
  have cover (V : {V : X.Mod // X.Bundle V}) : ∃ (L : X.Mod) (u : L ⟶ V.1), X.Bundle L ∧ P L ∧ Surjective u.hom := by
    obtain ⟨n, d, v, hv, span⟩ := V.1.exists_generators (S := ⊤) V.2.finite.fg_top
    suffices ∀ s : Finset (Fin n), ∃ (L : X.Mod) (u : L ⟶ V.1), X.Bundle L ∧ P L ∧ ∀ i ∈ s, v i ∈ u.hom.range by
      obtain ⟨L, u, b, p, h⟩ := this univ
      exact ⟨L, u, b, p, fun _ => (span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => h i (mem_univ i)))) trivial⟩
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨X.free Empty.elim, 0, bundle_of_flat, null _ .of_subsingleton, by simp⟩
    | insert i s _ ih =>
      obtain ⟨L, u, b, p, h⟩ := ih
      refine ⟨L.prod (X.O.twist (-d i)), Mod.copair u ⟨.toSpanSingleton X.A _ (v i), fun ha => V.1.smul_mem' ha (hv i)⟩,
        b.prod (bundle_of_flat (M := X.A)), step _ _ b p, forall_mem_insert .. |>.2 ⟨⟨(0, 1), by simp⟩, fun j m => ?_⟩⟩
      obtain ⟨x, e⟩ := h j m
      exact ⟨(x, 0), by simpa⟩
  choose L u bL p s using cover
  let K (j : ℕ) : {V : X.Mod // X.Bundle V} := j.rec ⟨V, b⟩ fun _ V => ⟨Mod.ker (u V), (bL V).ker V.2 (.of_surjective (s V))⟩
  have e (V) : X.ShortExact ((L V).incl (u V).hom.ker).hom (u V).hom := .of_exact Subtype.val_injective (LinearMap.exact_subtype_ker_map _) (s V)
  refine res (fun j => (K j).1) (fun j => L (K j)) (fun E j => ?_) (fun _ => bL _) fun _ => p _
  have := E.short_tensor (e (K j)) (K j).2.flat
  exact this

end Line
end

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {U V W : X.Mod} {E F G : X.Rep R} {h : X.G}

theorem _root_.RamanujanBound.Variety.Rep.IsSheaf.tensor (s : E.IsSheaf) (b : X.Bundle V) : (E.tensor V).IsSheaf :=
  bundle_induction b (fun _ n => isSheaf_of_null n.tensor_right) (fun U g _ p => (short_line E U g).isSheaf₂ p (s.twist g))
    fun K _ e _ p => isSheaf_of_resolution (K := fun j => E.tensor (K j)) (e E) p 0

theorem exists_size_tensor_le (b : X.Bundle V) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R),
    E.IsSheaf → (E.tensor V).size ≤ C * E.size := by
  refine bundle_induction b (fun V n => ⟨0, le_rfl, fun R _ _ _ _ E _ => ?_⟩) (fun U g b ⟨C, c, h⟩ => ?_) fun K L e b p => ?_
  · have z (i : ℕ) (g : X.G) : Subsingleton (((E.tensor V).H i).Part g) := Rep.Part.subsingleton_iff.2 (Null.H_eq_bot (M := E.toMod.tensor V) n.tensor_right i g)
    simp [Rep.size, total, Rep.dimH]
  · obtain ⟨D, d, h'⟩ := exists_size_twist_le g
    refine ⟨C + D, by positivity, fun R _ _ _ _ E s => ?_⟩
    grw [(short_line E U g).size₂ (s.tensor b) (s.twist g), h R E s, h' R E s, add_mul]
  · choose C c h using p
    refine ⟨X.width * ∑ j ∈ range X.width, C j, mul_nonneg (by simp) (sum_nonneg fun j _ => c j), fun R _ _ _ _ E s => ?_⟩
    have key (i : ℕ) (g : X.G) (n : ℕ) : (E.tensor (K 0)).dimH i g ≤ ∑ j ∈ range n, (E.tensor (L j)).total g + (E.tensor (K n)).dimH (i + n) g := by
      have k := isSheaf_of_resolution (K := fun j => E.tensor (K j)) (e E) fun j => s.tensor (b j)
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ← add_assoc i]; linarith [((e E n).dimH (k _) (k _) (i + n) g).2.2.2, (E.tensor (L n)).dimH_le_total (i + n) g]
    calc (E.tensor (K 0)).size ≤ ∑ n ∈ range X.width, ∑ _ ∈ range X.width, ∑ j ∈ range X.width, (E.tensor (L j)).total (n • X.pol) :=
          sum_le_sum fun n _ => sum_le_sum fun i _ => (key i _ X.width).trans_eq (by rw [dimH_of_width _ le_add_self, add_zero])
      _ = X.width * ∑ j ∈ range X.width, (E.tensor (L j)).size := by simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]; rw [sum_comm]; rfl
      _ ≤ _ := by rw [mul_assoc, sum_mul]; gcongr with j; exact h j R E s

theorem exists_fine_tensor (b : X.Bundle V) : ∃ B : Finset X.G, ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R) g,
    E.IsSheaf → (∀ b ∈ B, E.Fine (g + b)) → (E.tensor V).Fine g :=
  have := b.finite
  V.exists_good_tensor.imp fun _ h _ _ _ _ _ E g s f => ((like_H E).symm.tensor V).fine <|
    (((like_H E).isSheaf s).tensor b).fine (h (E.toMod.H 0) (fun x => .inr (b.flat x trivial)) g fun b m => (f b m).good).higher

theorem eventually_regularFrom_tensor (b : X.Bundle V) (hh : X.Ample h) (g a : X.G) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom h g → (E.tensor V).RegularFrom h (a + n • h) := by
  obtain ⟨B, hB⟩ := exists_fine_tensor b
  filter_upwards [B.eventually_all.2 fun b _ => eventually_regularFrom hh hh (.inr hh) g (a + b)] with n H R _ _ _ _ E r m
  exact hB R E _ (r.isSheaf hh) fun b hb => by convert H b hb R E r m using 1; abel

theorem times_cl (b : X.Bundle V) (s : E.IsSheaf) : times V E.cl = (E.tensor V).cl := by
  obtain ⟨n, r⟩ := (eventually_regularFrom_tensor b X.ample_pol 0 0).exists
  obtain ⟨C, c, hC⟩ := exists_norm_cl_le X.ample_pol (0 + n • X.pol)
  obtain ⟨D, d, hD⟩ := exists_size_tensor_le b
  refine lift_cl ((exists_lift (fun _ _ _ e x _ z => (e.tensor b.flat).cl (x.tensor b) (z.tensor b)) (mul_nonneg c d) fun E e => ?_).imp fun _ => And.right) s
  grw [hC R _ (r R E e), hD R E (e.isSheaf X.ample_pol), mul_assoc]

theorem exists_norm_times_le (b : X.Bundle V) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (x : ClassSpace X R),
    ‖times V x‖ ≤ C * ‖x‖ := by
  obtain ⟨n, r⟩ := (eventually_regularFrom_tensor b X.ample_pol 0 0).exists
  obtain ⟨C, c, hC⟩ := exists_norm_cl_le X.ample_pol (0 + n • X.pol)
  obtain ⟨D, d, hD⟩ := exists_size_tensor_le b
  obtain ⟨A, a, hA⟩ := exists_norm_le.{1} X.ample_pol 0 0
  refine ⟨A * (C * D), by positivity, fun R _ _ _ _ => hA R _ _ _ (by positivity) fun E s e => ?_⟩
  grw [times_cl b s, hC R _ (r R E e), hD R E s, mul_assoc]

variable (x : ClassSpace X R)

theorem times_add {u : U ⟶ V} {v : V ⟶ W} (s : X.ShortExact u.hom v.hom) (a : X.Bundle U) (b : X.Bundle V) (c : X.Bundle W) :
    times V x = times U x + times W x := DFunLike.congr_fun (ext_sheaf (T := times U + times W) fun E e => by
  rw [add_apply, times_cl a e, times_cl b e, times_cl c e, (E.short_tensor s c.flat).cl (e.tensor a) (e.tensor c)]) x

theorem times_of_isoOn (u : V ⟶ W) (i : X.IsoOn .univ u.hom) : times V x = times W x :=
  congr(lift _ $(funext fun E : X.Rep R => (like_of_isoOn (tensorMap (𝟙 E) u) (i.lTensor E)).cl) x)

theorem times_line (g : X.G) : times (X.O.twist g) x = twist g x := DFunLike.congr_fun (ext_sheaf fun E e => by
  rw [times_cl (V := X.O.twist g) (bundle_of_flat (M := X.A)) e, twist_cl, (like_line E g).cl]) x

theorem times_O : times X.O x = x := by rw [← times_of_isoOn x X.O.twistZero.hom (.of_bijective bijective_id), times_line, twist_zero]

theorem times_twist (b : X.Bundle V) (g : X.G) : times V (twist g x) = twist g (times V x) := by
  refine DFunLike.congr_fun (ext_sheaf (S := times V ∘L twist g) (T := twist g ∘L times V) fun E e => ?_) x
  simp only [ContinuousLinearMap.comp_apply, twist_cl, times_cl b e, times_cl b (e.twist g)]
  exact (like_tensor (E := E.twist g) (F := (E.tensor V).twist g) (E.toMod.twistTensor V g) fun _ _ _ => rfl).cl

theorem times_times (a : X.Bundle V) (b : X.Bundle W) : times W (times V x) = times (V.tensor W) x := by
  refine DFunLike.congr_fun (ext_sheaf (S := times W ∘L times V) fun E e => ?_) x
  rw [ContinuousLinearMap.comp_apply, times_cl a e, times_cl b (e.tensor a), times_cl (V := V.tensor W) (a.tensor b) e]
  exact (like_tensor (E := E.tensor V) (F := E.tensor (V.tensor W)) (E.toMod.tensorAssoc V W) fun _ m _ =>
    m.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, add_tmul, a, b]).cl

theorem times_ord (b : X.Bundle V) (c : X.Coherent W) : times V (ord R W) = ord R (W.tensor V) := by
  refine (times_cl b (isSheaf_times R c)).trans (like_tensor (E := W.times R R) (F := (W.tensor V).times R R)
    (Mod.tensorIsoOf (W.copies R) V _ (AlgebraTensorModule.rightComm k X.A X.A W V R).symm fun _ _ _ h _ hv => ?_) fun _ m _ => ?_).cl
  · exact Mod.times_induction h (fun _ hm r => Mod.tmul_mem_times (W.tmul_mem V hm hv rfl) r) fun _ _ a b => by rw [add_tmul, map_add]; exact add_mem a b
  · exact m.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, add_tmul, a, b]

theorem times_one (b : X.Bundle V) : times V 1 = ord R V := (times_ord (W := X.O) b .of_finite).trans (ord_congr V.tensorLid)

theorem pull_times (f : Map Y X) [f.Linear] [t : f.FiniteTor] (b : X.Bundle V) : pull f (times V x) = times (f.pull V) (pull f x) := by
  obtain ⟨d, hd⟩ := t.out
  have key (n) : ∀ E : X.Rep R, E.Syzygy n → ∀ i, d ≤ i + n → Y.Null (f.tor (E.toMod.tensor V) (i + 1)) := by
    induction n with
    | zero => exact fun _ _ i l => hd _ _ (by omega)
    | succ n ih =>
      rintro E ⟨L, Q, s, ⟨W, _, _, _, _, _, _, g, e⟩, q⟩ i l
      obtain ⟨E', L', Q', u, v, s, e₁, e₂, e₃⟩ := (s.congr (.refl _) e (.refl _)).tensor b.flat
      have a : f.Acyclic .univ L'.toMod := (RightExact.acyclic_of_flatOn (V := ((X.freeOn R W g).tensor V).toMod)
        (FlatOn.tensor (M := X.A ⊗[k] W) (fun _ _ => inferInstance) b.flat)
        (Set.mapsTo_univ ..)).of_like e₂.mod (Set.mapsTo_univ ..)
      exact (f.rightExact.like_tor e₁.symm.mod _).null ((a.like_shift s i).null ((f.rightExact.like_tor e₃.mod _).null (ih Q q (i + 1) (by omega))))
  obtain ⟨n, l, hn⟩ := ((Filter.eventually_ge_atTop d).and (eventually_syzygy f 0)).exists
  refine DFunLike.congr_fun (ext_syzygy (S := pull f ∘L times V) (T := times (f.pull V) ∘L pull f) n fun E e => ?_) x
  have s := e.isSheaf
  simp only [ContinuousLinearMap.comp_apply]
  rw [times_cl b s, pull_cl f s (hn R E e).1, times_cl (b.pull f) (hn R E e).2, ← (like_pull_tensor E V f).cl]
  exact pull_cl f (s.tensor b) fun i => Set.univ_disjoint.2 ((Mod.null_iff _).1 (key n E e i (by omega)))

theorem push_times (f : Map Y X) [f.Linear] (b : X.Bundle V) (y : ClassSpace Y R) : push f (times (f.pull V) y) = times V (push f y) := by
  have b' := b.pull f
  have := b'.finite
  obtain ⟨B, hB⟩ := (f.pull V).exists_good_tensor
  have key (E : Y.Rep R) (s : E.IsSheaf) (r : ∀ b ∈ insert 0 B, E.Regular (f.deg X.pol) b) : push f (times (f.pull V) E.cl) = times V (push f E.cl) := by
    obtain ⟨s', e⟩ := push_good f s (r 0 (by simp))
    rw [e, times_cl b s', times_cl b' s, (push_good f (s.tensor b') fun n => hB E.toMod (fun x => .inr (b'.flat x trivial)) _ fun b m => by
      simpa [add_comm] using r b (by simp [m]) n).2]
    let i := Mod.tensorComm .. ≪≫ Mod.isoOfBijective _ (f.projection_bijective E.toMod V) ≪≫ f.pushCongr ((f.pull V).tensorComm E.toMod)
    have hi (m v) : f.fromPush (E.toMod.tensor (f.pull V)) (i.hom (m ⊗ₜ v)) = f.fromPush _ m ⊗ₜ f.toPull V v :=
      (f.fromPush_pushMap ((f.pull V).tensorComm E.toMod).hom _).trans (congrArg _ (f.fromPush_projection E.toMod V v m))
    have c (r : R) : ((E.push f).tensor V).op r ≫ i.hom = i.hom ≫ ((E.tensor (f.pull V)).push f).op r := f.push_ext fun x =>
      x.inductionOn (fun m v => (hi _ v).trans (.trans (congrArg (· ⊗ₜ[Y.A] f.toPull V v) (E.fromPush_act f r m))
        (((E.tensor (f.pull V)).fromPush_act f r _).trans (congrArg _ (hi m v))).symm)) fun _ _ a b => by simp only [map_add, a, b]
    exact (like_of_bijective (E := (E.push f).tensor V) (F := (E.tensor (f.pull V)).push f) ⟨i.hom, fun r m => congr($(c r).hom m)⟩ (Mod.equiv i).bijective).symm.cl
  refine DFunLike.congr_fun (ext_twist (S := push f ∘L times (f.pull V)) (T := times V ∘L push f) Y.ample_pol 0 fun E (s : E.IsSheaf) => ?_) y
  obtain ⟨h, g, hh, r⟩ := id s
  filter_upwards [(insert 0 B).eventually_all.2 fun b _ => eventually_regularFrom hh Y.ample_pol (.inl (X.generated_pol.comap f)) g b] with n H
  rw [(like_H _).cl]
  exact key _ ((like_H _).isSheaf (s.twist _)) fun b m j => (regularFrom_twist.2 (H b m R E r) j).good

end GaussianCohomology.ClassSpace
