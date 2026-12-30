import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.TorIndependence
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.DirectImageBaseChange
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct Tor RightExact Filter

variable {k : Type} [Field k] {W X Y X' Y' : Variety k}

namespace Mod
variable (Φ : Y.Mod ⥤ X.Mod)

theorem tor_functor_iff (T : X.RightExact W) (e : ∀ V, Short (Φ.map (toCover V)) (Φ.map (toBase V))) (a : ∀ V, T.Acyclic .univ (Φ.obj (cover V))) :
    ∀ i V, Disjoint .univ (W.supp (T.tor (Φ.obj V) (i + 1))) ↔ W.InjOn .univ (T.map (Φ.map (toCover (syz^[i] V)))).hom
  | 0, V => (a V).first_iff (e V).near
  | i + 1, V => ((a V).shift_iff (e V).near i).trans (tor_functor_iff T e a i _)

theorem short_tensor {K L V : X.Mod} {u : K ⟶ L} {v : L ⟶ V} (s : Short u v) (N : X.Mod) [Module.Flat X.A N] :
    Short (tensorMap u (𝟙 N)) (tensorMap v (𝟙 N)) :=
  ⟨Module.Flat.rTensor_preserves_injective_linearMap _ s.inj, rTensor_exact N s.exact s.surj, LinearMap.rTensor_surjective N s.surj⟩

variable [Φ.Additive] {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → Y.Mod}

theorem sum_map_piProj (m : Φ.obj (pi L)) : ∑ i, Φ.map (piIncl L i) (Φ.map (piProj L i) m) = m := by
  have : ∑ i, piProj L i ≫ piIncl L i = 𝟙 _ := hom_ext fun m => by simpa using Finset.univ_sum_single m
  simpa using congr((Φ.map $this).hom m)

theorem acyclic_map_pi (g : Map W X) (h : ∀ i, g.Acyclic .univ (Φ.obj (L i))) : g.Acyclic .univ (Φ.obj (pi L)) :=
  g.acyclic_of_retract h (fun i => (Φ.map (piProj L i)).hom) (fun i => (Φ.map (piIncl L i)).hom) fun m =>
    (eventually_ge_atTop .univ).mono fun _ e => Finset.univ_subset_iff.1 e ▸ sum_map_piProj Φ m

theorem isoOn_app_pi {Ψ : Y.Mod ⥤ X.Mod} [Ψ.Additive] (η : ∀ V, Φ.obj V ⟶ Ψ.obj V) (nat : ∀ {V V'} (u : V ⟶ V') m, η V' (Φ.map u m) = Ψ.map u (η V m))
    (h : ∀ i, X.IsoOn .univ (η (L i)).hom) : X.IsoOn .univ (η (pi L)).hom := by
  refine .mk (Variety.injOn_iff.2 fun x _ m z => ?_) (surjOn_iff_disjoint.2 (Set.disjoint_left.2 fun x _ => ?_))
  · rw [← x.mem_killed, ← sum_map_piProj Φ m]
    exact sum_mem fun i _ => x.map_killed _ (Variety.injOn_iff.1 (h i).inj x trivial _ (by rw [nat, z, map_zero]))
  · refine notMem_supp_iff_killed.2 ((Submodule.mkQ_surjective _).forall.2 fun m => ?_)
    rw [← sum_map_piProj Ψ m, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha, n, e⟩ := Variety.surjOn_iff.1 (h i).surj x trivial (Ψ.map (piProj L i) m)
    exact ⟨a, ha, (map_smul ..).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨Φ.map (piIncl L i) n, by rw [nat, e, map_smul]⟩)⟩

end Mod

namespace Map
variable {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y} {E N : Y.Mod}

theorem smul_bijective_pull (g' : Map Y' Y) {a : Y.A} (h : Bijective fun n : N => a • n) : Bijective fun n : g'.Pull N => g'.ring a • n := by
  have : LinearMap.lsmul Y'.A (g'.Pull N) (g'.ring a) = g'.pullLin (LinearMap.lsmul Y.A N a) := Pull.ext _ (by simp)
  change Bijective (LinearMap.lsmul Y'.A (g'.Pull N) (g'.ring a))
  let _ := g'.ring.toAlgebra
  exact this ▸ ((LinearEquiv.ofBijective (LinearMap.lsmul Y.A N a) h).lTensor Y'.A).bijective

theorem injOn_pull_tensor {K L : Y.Mod} {u : K ⟶ L} (h : Y'.InjOn .univ (g'.pullMap u).hom) (N : Y.Mod) [Module.Flat Y.A N] :
    Y'.InjOn .univ (g'.pullMap (Mod.tensorMap u (𝟙 N))).hom := by
  refine (injOn_congr (a := (g'.pullTensor K N).hom.hom) (b := (g'.pullTensor L N).hom.hom) (.of_bijective (Mod.equiv (g'.pullTensor K N)).bijective)
    (.of_injective (Mod.equiv (g'.pullTensor L N)).injective) (Pull.ext _ fun x => ?_)).2 (h.rTensor (Q := g'.Pull N) flatOn_of_flat)
  exact x.inductionOn (by simp) (by simp +contextual only [map_add, implies_true])

theorem acyclic_tensor_flat (a : g'.Acyclic .univ E) (N : Y.Mod) [Module.Flat Y.A N] : g'.Acyclic .univ (E.tensor N) := fun i =>
  (Mod.tor_functor_iff N.tensorRight g'.rightExact (fun V => Mod.short_tensor (short_cover V) N) (fun _ => acyclic_of_flat inferInstance) i E).2
    (injOn_pull_tensor (acyclic_iff_injOn.1 a i) N)

theorem pushMap_toCohomology (f : Map Y X) (u : E ⟶ N) (m) : f.pushMap N.toH (f.pushMap u m) = f.pushMap (Mod.mapH u 0) (f.pushMap E.toH m) :=
  congr($((f.pushFunctor.map_comp u N.toH).symm.trans (f.pushFunctor.map_comp E.toH (Mod.mapH u 0))).hom m)

namespace Cartesian
variable (c : Cartesian f g f' g')
include c

theorem isoOn_chart (h : N.OnChart) : X'.IsoOn .univ (f'.pushMap (g'.pull N).toH).hom := by
  obtain ⟨s, hs, b⟩ := h
  replace b := g'.smul_bijective_pull b
  have r {t} (h : t ∈ X'.irr) := c.irr_le (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hs) (Ideal.mem_map_of_mem _ h))
  refine .mk ((f'.injOn_pushMap_iff _).2 fun x _ m _ z => ?_) (Mod.surjOn_of_deg _ fun x _ d y hy => ?_) <;> obtain ⟨t, ht, n⟩ := x.exists_form
  · obtain ⟨j, e⟩ := Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 (toH_eq_zero.1 z)) (r ht)
    exact ⟨t ^ j, mt (x.isPrime.mem_of_pow_mem j) n, Mod.eq_zero_of_pow_smul (n := j) b.1 (by simpa [mul_pow, mul_smul] using e)⟩
  · obtain ⟨j, m, e⟩ := exists_toH_eq_pow_smul (r ht) (f'.fromPush _ y)
    obtain ⟨m, rfl⟩ := b.2.iterate j m
    rw [smul_iterate, map_smul, mul_pow, mul_smul] at e
    exact ⟨t.val ^ j, mt (x.isPrime.mem_of_pow_mem j) n, f'.exists_pushMap _ (Mod.smul_mem _ (t ^ j).mem hy)
      ⟨m, by rw [LinearMap.map_smulₛₗ, map_pow]; exact IsSMulRegular.pow j (smul_bijective_H b 0).1 e⟩⟩

variable (i : f.Independent g)
include i

theorem tor_iff [Module.Flat Y.A N] (h : N.OnChart) (j : ℕ) (V : Y.Mod) : Disjoint .univ (X'.supp (g.tor (f.push (V.tensor N)) (j + 1))) ↔
    X'.InjOn .univ (f'.pushMap (g'.pullMap (Mod.tensorMap (toCover (syz^[j] V)) (𝟙 N)))).hom :=
  (Mod.tor_functor_iff (N.tensorRight ⋙ f.pushFunctor) g.rightExact
    (fun V => have s := Mod.short_tensor (short_cover V) N; ⟨f.pushMap_injective s.inj, f.pushMap_exact s.exact, f.pushMap_surjective s.surj⟩)
    (fun V => i ((cover V).tensor N) inferInstance (h.tensor _)) j V).trans (c.injOn_iff _)

theorem acyclic_chart [Module.Flat Y.A N] (h : N.OnChart) (a : g'.Acyclic .univ E) : g.Acyclic .univ (f.push (E.tensor N)) := fun j =>
  (c.tor_iff i h j E).2 <| (f'.injOn_pushMap_iff _).2 fun x d m hm z => (f'.injOn_pushMap_iff _).1 (c.isoOn_chart (h.tensor _)).inj x d m hm <|
    toH_eq_zero.2 (null_submodule.1 ((Mod.injOn_univ _).1 (injOn_pull_tensor (acyclic_iff_injOn.1 a j) N)) z)

theorem finiteTor [h : g.FiniteTor] : g'.FiniteTor := by
  refine finiteTor_iff.2 ((finiteTor_iff.1 h).imp fun d h V j => ?_)
  have H (N : Y.Mod) [Module.Flat Y.A N] (o : N.OnChart) := (f'.injOn_pushMap_iff _).1 ((c.tor_iff i o _ V).1 (h _ j))
  rw [← zero_add (j + d), Map.tor, tor_iterate, disjoint_first]
  generalize syz^[j + d] V = V at H
  refine Mod.injOn_of_deg (g'.pullMap (toCover V)) fun y _ e m hm z => ?_
  obtain ⟨b, a, rfl⟩ := c.deg_surj e
  obtain ⟨s, hs, n⟩ := (g'.pt y).exists_form
  obtain ⟨N, ι, _, o, iso⟩ := Mod.exists_onChart hs
  obtain ⟨t, ht, z⟩ := H (N.twist b) o (f'.pt y) a (g'.pullMap ((syz V).withSection ι) m)
    (g'.pull_induction hm (fun p q r hr v hv e => by
      rw [map_smul]
      exact Mod.smul_mem' _ hr (g'.toPull_mem ((syz V).tmul_mem (N.twist b) (h := -b) hv
        (N.mem_of_eq (ι.map_mem Y.one_mem) (by simp)) rfl)) (by simp [← add_assoc, e]))
      fun _ _ p q => by rw [map_add]; exact add_mem p q)
    (.trans (LinearMap.congr_fun (f := g'.pullLin (Mod.tensorMap (toCover V) (𝟙 N)).hom ∘ₗ g'.pullLin ((syz V).withSection ι).hom)
      (g := g'.pullLin ((cover V).withSection ι).hom ∘ₗ g'.pullLin (toCover V).hom) (Pull.ext _ fun _ => rfl) m)
      ((congrArg (g'.pullLin ((cover V).withSection ι).hom) z).trans (map_zero _)))
  exact y.killed_of_smul (mt (f'.mem_pt t.mem).2 ht)
    (Variety.injOn_iff.1 (((syz V).isoOn_withSection iso).pull g').inj y n _ ((map_smul ..).trans z))

variable {h : X.G} (hh : X.Ample h)
include hh

theorem exists_step (a : g'.Acyclic .univ E) (r : E.Regular (f.deg h) 0) : ∃ (C Q : Y.Mod) (u : E ⟶ C) (v : C ⟶ Q), Near .univ u v ∧
    Near .univ (f.pushMap u) (f.pushMap v) ∧ g'.Acyclic .univ Q ∧ Q.Regular (f.deg h) 0 ∧
    g.Acyclic .univ (f.push C) ∧ X'.IsoOn .univ (f'.pushMap (g'.pull C).toH).hom := by
  obtain ⟨n, s, hs, cov⟩ := exists_forms_of_closed (X := Y) (P := fun s => s.val ∈ Y.irr) isClosed_univ fun y _ => y.exists_form.imp fun _ => .symm
  obtain ⟨L, u, iso, o, p, q⟩ : ∃ (L : Fin n → Y.Mod) (u : E ⟶ .pi L), (∀ j, Y.IsoOn (s j).chart (u ≫ Mod.piProj L j).hom) ∧ (∀ j, (L j).OnChart) ∧
      (∀ j, g'.Acyclic .univ (L j)) ∧ ∀ j, g.Acyclic .univ (f.push (L j)) := by
    choose N ι _ o iso using fun j => Mod.exists_onChart (hs j)
    exact ⟨fun j => E.tensor (N j), Mod.piLift fun j => E.withSection (ι j), fun j => E.isoOn_withSection (iso j), fun j => (o j).tensor E,
      fun j => acyclic_tensor_flat a _, fun j => c.acyclic_chart i (o j) a⟩
  have near : Near .univ u ((Mod.pi L).toQuot u.hom.range) := ⟨fun y _ => let ⟨j, m⟩ := cov y trivial; InjOn.of_comp (iso j).inj y m,
    LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
  have null := (Mod.injOn_univ u).1 near.inj
  refine ⟨_, _, _, _, near, ⟨?_, f.pushMap_exact near.exact, f.pushMap_surjective near.surj⟩,
    a.near_cokernel (Mod.acyclic_map_pi (𝟭 _) g' p) near fun y _ => ?_, fun m => ?_, Mod.acyclic_map_pi f.pushFunctor g q,
    Mod.isoOn_app_pi (g'.pullFunctor ⋙ f'.pushFunctor) (Ψ := g'.pullFunctor ⋙ Mod.functorH Y' 0 ⋙ f'.pushFunctor)
      (fun V => f'.pushMap (g'.pull V).toH) (fun u => f'.pushMap_toCohomology (g'.pullMap u)) fun j => c.isoOn_chart (o j)⟩
  · refine (Mod.injOn_univ _).2 (Mod.null_of_ray (M := .ker (f.pushMap u)) (g := 0) hh fun m => eq_bot_iff.2 fun x hx => Subtype.ext ?_)
    refine f.push_eq hx (zero_mem _) (((r m).eq_zero (by simpa using f.fromPush_mem hx) (null_submodule.1 null ?_)).trans (map_zero _).symm)
    exact (f.fromPush_pushMap u x.1).symm.trans ((congrArg _ x.2).trans (map_zero _))
  · obtain ⟨j, m⟩ := cov (g'.pt y) trivial
    exact InjOn.of_comp (f := g'.pullLin u.hom) (g := g'.pullLin (Mod.piProj L j).hom) (S := g'.pt ⁻¹' (s j).chart) (by rw [← g'.pullLin_comp]; exact ((iso j).pull g').inj) y m
  · refine Mod.good₃ near.short.inj near.short.exact near.surj ?_ (Mod.good_pi.2 fun j => let ⟨_, a, b⟩ := o j; Mod.good_of_chart (Ideal.le_radical a) b)
    exact Mod.good₃ (f := E.incl u.hom.ker) (g := Mod.toImage u) Subtype.val_injective
      (fun m => ⟨fun h => ⟨⟨m, congr(($h).1)⟩, rfl⟩, fun ⟨n, h⟩ => h ▸ Subtype.ext n.2⟩) (Mod.toImage_surjective u)
      ((Mod.good_of_null null).2 (eq_bot_iff.2 fun x hx => Subtype.ext ((r m).eq_zero hx (null_submodule.1 null x.2)))) (r m)

variable [g.FiniteTor]

theorem acyclic_push (a : g'.Acyclic .univ E) (r : E.Regular (f.deg h) 0) : g.Acyclic .univ (f.push E) := by
  obtain ⟨d, H⟩ := finiteTor_iff.1 ‹g.FiniteTor›
  replace H (E : Y.Mod) (_ : g'.Acyclic .univ E) (_ : E.Regular (f.deg h) 0) := H (f.push E)
  induction d with
  | zero => exact H E a r
  | succ d ih =>
    refine ih fun E a r j => ?_
    obtain ⟨C, Q, u, v, -, s, a, r, p, -⟩ := c.exists_step i hh a r
    exact (p.shift_iff s _).1 (H Q a r j)

theorem injOn_pushMap_toCohomology (a : g'.Acyclic .univ E) (r : E.Regular (f.deg h) 0) : X'.InjOn .univ (f'.pushMap (g'.pull E).toH).hom := by
  obtain ⟨C, Q, u, v, -, s, a, r, -, e⟩ := c.exists_step i hh a r
  refine .of_comp (g := (f'.pushMap (Mod.mapH (g'.pullMap u) 0)).hom) ?_
  convert e.inj.comp ((c.injOn_iff u).1 ((c.acyclic_push i hh a r).near_injOn s)) using 1
  exact LinearMap.ext fun m => (f'.pushMap_toCohomology _ m).symm

theorem isoOn_pushMap_toCohomology (a : g'.Acyclic .univ E) (r : E.Regular (f.deg h) 0) : X'.IsoOn .univ (f'.pushMap (g'.pull E).toH).hom := by
  refine .mk (c.injOn_pushMap_toCohomology i hh a r) (surjOn_iff.2 fun x _ n => ?_)
  obtain ⟨C, Q, u, v, s, -, a, r, -, e⟩ := c.exists_step i hh a r
  replace s := s.pull a
  have t := ShortExact.of_on s.inj (.of_exact s.exact) (.of_surjective s.surj)
  obtain ⟨p, hp, m, e⟩ := surjOn_iff.1 e.surj x trivial (f'.pushMap (Mod.mapH (g'.pullMap u) 0) n)
  obtain ⟨q, hq, z⟩ := Variety.injOn_iff.1 (c.injOn_pushMap_toCohomology i hh a r) x trivial (f'.pushMap (g'.pullMap v) m) <| by
    rw [pushMap_toCohomology, e, map_smul, (f'.pushMap_exact (u := Mod.mapH (g'.pullMap u) 0) (v := Mod.mapH (g'.pullMap v) 0) (t.exact₂ 0)).apply_apply_eq_zero, smul_zero]
  obtain ⟨l, z⟩ := (f'.pushMap_exact s.exact (q • m)).1 ((map_smul ..).trans z)
  refine ⟨q * p, x.isPrime.mul_notMem hq hp, l, f'.pushMap_injective (u := Mod.mapH (g'.pullMap u) 0) t.injective ?_⟩
  rw [← pushMap_toCohomology, z, map_smul, e, map_smul, mul_smul]

end Cartesian
end Map
end RamanujanBound.Variety
