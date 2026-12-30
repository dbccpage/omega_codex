import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic

namespace RamanujanBound.Variety.Map
open Function CategoryTheory Tor

variable {k : Type} [Field k] {W X Y : Variety k} {f : Map Y X} {f' : Map W Y} {U V V' : X.Mod} {u : U ⟶ V} {v : V ⟶ V'} {m n : ℕ}

def TorDimensionLE (f : Map Y X) (n : ℕ) (V : X.Mod) : Prop := ∀ i ≥ n, Disjoint .univ (Y.supp (f.tor V (i + 1)))

theorem torDimensionLE_zero_iff_acyclic : f.TorDimensionLE 0 V ↔ f.Acyclic .univ V := ⟨fun h i => h i i.zero_le, fun h i _ => h i⟩

theorem torDimensionLE_succ_iff_syzygy : f.TorDimensionLE (n + 1) V ↔ f.TorDimensionLE n (syz V) := by
  refine ⟨fun h i l => ?_, fun h i l => ?_⟩
  · rw [tor, ← RightExact.tor_add_two]; exact h _ (by omega)
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [tor, RightExact.tor_add_two]; exact h _ (by omega)

theorem finiteTor_iff_torDimensionLE : f.FiniteTor ↔ ∃ n, ∀ V, f.TorDimensionLE n V := by
  refine ⟨fun ⟨n, h⟩ => ⟨n, fun V i l => by simp [(h V (i + 1) (by omega)).supp_eq]⟩, fun ⟨n, h⟩ => ⟨n, fun V i l => ?_⟩⟩
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact null_of_disjoint (h V i (by omega))

namespace TorDimensionLE

theorem of_acyclic (h : f.Acyclic .univ V) : f.TorDimensionLE n V := fun i _ => h i

theorem mono (h : f.TorDimensionLE m V) (l : m ≤ n) : f.TorDimensionLE n V := fun i c => h i (l.trans c)

theorem like (h : f.TorDimensionLE n V) (e : Mod.Like .univ V V') : f.TorDimensionLE n V' := fun i l => (f.rightExact.like_tor e _).disjoint_iff.1 (h i l)

theorem extension (a : f.TorDimensionLE n U) (b : f.TorDimensionLE n V') (s : Tor.Short u v) : f.TorDimensionLE n V := fun i l =>
  ((a i l).union_right (b i l)).mono_right (supp_subset_of_exact (f.rightExact.exact_torMap s _))

theorem kernel (a : f.TorDimensionLE n V) (b : f.TorDimensionLE (n + 1) V') (s : Tor.Short u v) : f.TorDimensionLE n U := fun i l =>
  let ⟨_, _, e⟩ := f.rightExact.exists_connecting s (i + 1)
  ((b (i + 1) (by omega)).union_right (a i l)).mono_right (supp_subset_of_exact e)

theorem exists_short (a : f.Acyclic .univ V') (s : Tor.Short u v) :
    ∃ (K : Y.Mod) (p : f.pull U ⟶ K) (i : K ⟶ f.pull V), p ≫ i = f.pullMap u ∧ Y.IsoOn .univ p.hom ∧ Tor.Short i (f.pullMap v) := by
  have e : Exact (f.pullMap u).hom (f.pullMap v).hom := f.rightExact.exact s.exact s.surj
  refine ⟨_, Mod.lift (f.pullMap u) (f.pullMap v).hom.ker e.apply_apply_eq_zero, _, rfl, .mk ?_ (.of_surjective fun z => ?_),
    short_ker (v := f.pullMap v) (f.rightExact.surj s.surj)⟩
  · exact injOn_iff.2 fun y m z h => injOn_iff.1 (a.injOn s) y m z congr(($h).1)
  · exact ((e _).1 z.2).imp fun _ => Subtype.ext

theorem flat_pull (f : Map Y X) (_ : Module.Flat X.A V) : Module.Flat Y.A (f.pull V) :=
  letI := f.ring.toAlgebra; Module.Flat.baseChange X.A Y.A V

theorem acyclic_comp (a : f.Acyclic .univ V) (b : f'.Acyclic .univ (f.pull V)) : (f.comp f').Acyclic .univ V := by
  refine RightExact.acyclic_of_class (fun V => f.Acyclic .univ V ∧ f'.Acyclic .univ (f.pull V)) (fun {U V V'} u v s l ⟨a, b⟩ => ?_) ⟨a, b⟩
  obtain ⟨K, p, i, e, iso, t⟩ := exists_short a s
  refine ⟨⟨(RightExact.acyclic_of_flat l).kernel a s,
    ((RightExact.acyclic_of_flat (flat_pull f l)).kernel b t).of_like (Mod.Like.of_isoOn p iso).symm (Set.mapsTo_univ ..)⟩, ?_⟩
  have c : (f.pullComp U f').hom ≫ f'.pullMap p ≫ f'.pullMap i = (f.comp f').pullMap u ≫ (f.pullComp V f').hom :=
    pull_ext _ fun m => by simpa using congrArg (f'.toPull _) congr(($e).hom (f.toPull U m))
  refine injOn_iff.2 fun y m (z : (f.comp f').pull U) (h : (f.comp f').pullMap u z = 0) => ?_
  obtain ⟨r, n, hr⟩ := injOn_iff.1 (show W.InjOn .univ (f'.pullMap i).hom from b.injOn t) y m (f'.pullMap p ((f.pullComp U f').hom z))
    (congr(($c).hom z).trans ((congrArg _ h).trans (map_zero (f.pullComp V f').hom.hom)))
  obtain ⟨r', n', hr'⟩ := injOn_iff.1 (IsoOn.pull (u := p) f' iso).inj y trivial (r • (f.pullComp U f').hom z) ((map_smul ..).trans hr)
  exact ⟨r' * r, y.ideal.primeCompl.mul_mem n' n, (Mod.equiv (f.pullComp U f')).map_eq_zero_iff.1 
    (((f.pullComp U f').hom.hom.map_smul _ z).trans ((mul_smul ..).trans hr'))⟩

theorem comp_zero (a : f.Acyclic .univ V) (b : f'.TorDimensionLE m (f.pull V)) : (f.comp f').TorDimensionLE m V := by
  induction m generalizing V with
  | zero => exact of_acyclic (acyclic_comp a (torDimensionLE_zero_iff_acyclic.1 b))
  | succ m ih =>
    have l : Module.Flat X.A (cover V) := inferInstance
    obtain ⟨K, p, i, -, iso, t⟩ := exists_short a (short_cover V)
    exact torDimensionLE_succ_iff_syzygy.2 (ih ((RightExact.acyclic_of_flat l).kernel a (short_cover V))
      (((of_acyclic (RightExact.acyclic_of_flat (flat_pull f l))).kernel b t).like (Mod.Like.of_isoOn p iso).symm))

theorem comp (a : f.TorDimensionLE n V) (b : ∀ V, f'.TorDimensionLE m V) : (f.comp f').TorDimensionLE (m + n) V := by
  induction n generalizing V with
  | zero => exact comp_zero (torDimensionLE_zero_iff_acyclic.1 a) (b _)
  | succ n ih => exact torDimensionLE_succ_iff_syzygy.2 (ih (torDimensionLE_succ_iff_syzygy.1 a))

theorem acyclic_id (V : X.Mod) : (Map.id X).Acyclic .univ V := by
  refine RightExact.acyclic_of_injOn (fun U V u i => .of_injective ?_) V
  have c : (Map.id X).pullMap u ≫ (pullId V).hom = (pullId U).hom ≫ u := pull_ext _ (by simp)
  exact fun a b e => (Mod.equiv (pullId U)).injective (i (congr(($c).hom a).symm.trans ((congrArg (pullId V).hom.hom e).trans congr(($c).hom b))))

end TorDimensionLE
end RamanujanBound.Variety.Map
