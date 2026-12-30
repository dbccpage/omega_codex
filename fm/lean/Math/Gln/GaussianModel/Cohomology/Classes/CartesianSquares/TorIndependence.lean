import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.DimensionShifting
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Symmetry

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct Tor RightExact

variable {k : Type} [Field k] {X Y X' : Variety k}

namespace Mod
variable {M N P : X.Mod} {S : Set X.Point}

theorem isoOn_toAway (M : X.Mod) (s : X.Form) : X.IsoOn s.chart (M.toAway s).hom := by
  have n {x : X.Point} (h : x ∈ s.chart) (a : Submonoid.powers s.val) : a.1 ∉ x.ideal := Submonoid.powers_le (P := x.ideal.primeCompl).2 h a.2
  refine .mk (Variety.injOn_iff.2 fun x h m z => ?_) (Variety.surjOn_iff.2 fun x h m => ?_)
  · obtain ⟨a, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers s.val) (LocalizedModule.mkLinearMap (.powers s.val) M)).1 z
    exact ⟨a, n h a, e⟩
  · obtain ⟨⟨m, a⟩, e⟩ := IsLocalizedModule.surj (.powers s.val) (LocalizedModule.mkLinearMap (.powers s.val) M) m
    exact ⟨a, n h a, m, e.symm⟩

theorem exists_onChart {s : X.Form} (h : s.val ∈ X.irr) : ∃ (N : X.Mod) (ι : X.O ⟶ N), Module.Flat X.A N ∧ N.OnChart ∧ X.IsoOn s.chart ι.hom :=
  ⟨_, X.O.toAway s, Localization.flat X.A (.powers s.val), ⟨s, h, smul_bijective_away X.A _⟩, X.O.isoOn_toAway s⟩

theorem OnChart.tensor (h : N.OnChart) (M : X.Mod) : (M.tensor N).OnChart := h.imp fun _ h => ⟨h.1, smul_bijective_right _ h.2⟩

theorem eq_zero_of_pow_smul {M : Type} [AddCommGroup M] [Module X.A M] {a : X.A} (h : Injective fun m : M => a • m) {n : ℕ} {m : M}
    (z : a ^ n • m = 0) : m = 0 := IsSMulRegular.pow n h (z.trans (smul_zero _).symm)

theorem OnChart.injective (h : M.OnChart) (u : M ⟶ N) (i : X.InjOn .univ u.hom) : Injective u.hom := (injective_iff_map_eq_zero _).2 fun _ z =>
  let ⟨_, s, b⟩ := h; let ⟨_, e⟩ := null_submodule.1 ((injOn_univ u).1 i) z _ s; eq_zero_of_pow_smul b.1 e

variable (M) in
@[simps] def withSection (ι : X.O ⟶ N) : M ⟶ M.tensor N :=
  ⟨(TensorProduct.mk X.A M N).flip (ι 1), fun h => M.tmul_mem N h (ι.map_mem X.one_mem) (add_zero _)⟩

variable (M) in
theorem isoOn_withSection {ι : X.O ⟶ N} (h : X.IsoOn S ι.hom) : X.IsoOn S (M.withSection ι).hom := by
  rw [show (M.withSection ι).hom = ι.hom.lTensor M ∘ₗ (TensorProduct.rid X.A M).symm.toLinearMap from LinearMap.ext fun _ => rfl]
  exact (h.lTensor M).comp (.of_bijective (LinearEquiv.bijective _))

theorem acyclic_comm (h : M.rightExact.Acyclic .univ N) : N.rightExact.Acyclic .univ M := fun i => (tor_comm N M _).disjoint_iff.1 (h i)

end Mod

namespace Map
variable (f : Map Y X) {g : Map X' X} {K L : X.Mod} {M N : Y.Mod}

theorem injOn_pushMap_iff (u : M ⟶ N) : X.InjOn .univ (f.pushMap u).hom ↔
    ∀ (x : X.Point) a, ∀ m ∈ M.deg (f.deg a), u m = 0 → ∃ s : X.Form, s.val ∉ x.ideal ∧ f.ring s.val • m = 0 := by
  refine ⟨fun h x a m hm z => ?_, fun h => Mod.injOn_of_deg _ fun x _ a m hm z => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (f.bijOn_fromPush M a).surjOn hm
    refine ((Mod.injOn_iff _).1 h x trivial n (f.push_eq (Mod.Hom.map_mem _ hn) (zero_mem _) (by simpa))).imp fun s e => ⟨e.1, ?_⟩
    rw [← LinearMap.map_smulₛₗ, e.2, map_zero]
  · obtain ⟨s, n, e⟩ := h x a _ (f.fromPush_mem hm) (by rw [← f.fromPush_pushMap, z, map_zero])
    exact ⟨_, n, f.push_eq (Mod.smul_mem _ s.mem hm) (zero_mem _) (by simpa)⟩

theorem injOn_tensor_push (u : K ⟶ L) (N : Y.Mod) {S : Set X.Point} :
    X.InjOn S (Mod.tensorMap u (𝟙 (f.push N))).hom ↔ X.InjOn S (f.pushMap (Mod.tensorMap (f.pullMap u) (𝟙 N))).hom := by
  refine injOn_congr (.of_bijective (f.projection_bijective N K)) (.of_injective (f.projection_bijective N L).1) (congrArg Mod.Hom.hom <|
    f.push_ext (u := f.projection N K ≫ f.pushMap _) (v := Mod.tensorMap u (𝟙 _) ≫ f.projection N L) fun x => ?_)
  refine x.inductionOn (fun m n => ?_) (by simp +contextual only [map_add, implies_true])
  refine (f.fromPush_pushMap ..).trans (.trans ?_ (f.fromPush_projection N L (u m) n).symm)
  rw [f.fromPush_projection]; rfl

theorem independent_of (H : ∀ x : X'.Point, ∃ (P : X'.Mod) (ι : X'.O ⟶ P), X'.IsoOn {x} ι.hom ∧ ∀ c, f.Acyclic .univ (g.push (P.twist c))) :
    f.Independent g := fun N _ hN => acyclic_iff_injOn.2 fun i x _ => by
  obtain ⟨P, ι, iso, a⟩ := H x
  have b (c) : (f.push N).rightExact.Acyclic .univ (g.push (P.twist c)) := acyclic_iff_injOn.2 fun j =>
    (f.injOn_tensor_push _ N).2 <| .of_injective <| f.pushMap_injective <| (hN.tensor _).injective _ <|
      InjOn.rTensor (Q := N) (acyclic_iff_injOn.1 (a c) j) flatOn_of_flat
  suffices ∀ {K L : X.Mod} (u : K ⟶ L), (∀ c, X.InjOn .univ (Mod.tensorMap u (𝟙 (g.push (P.twist c)))).hom) → X'.InjOn {x} (g.pullMap u).hom from
    this _ (fun c => acyclic_iff_injOn.1 (Mod.acyclic_comm (b c)) i) x rfl
  refine fun {K L} u h => Mod.injOn_of_deg _ ?_
  rintro x rfl d m hm z
  obtain ⟨s, n, e⟩ := (g.injOn_pushMap_iff _).1 ((g.injOn_tensor_push u _).1 (h d)) (g.pt x) 0 (m ⊗ₜ ι 1)
    ((g.pull K).tmul_mem (P.twist d) (h := -d) hm (P.mem_of_eq (ι.map_mem X'.one_mem) (by simp)) (by simp))
    ((congrArg (· ⊗ₜ[X'.A] ι 1) z).trans (zero_tmul ..))
  exact x.killed_of_smul (mt (g.mem_pt s.mem).2 n) (injOn_iff.1 ((g.pull K).isoOn_withSection iso).inj x rfl _ e)

variable {f}

theorem Independent.symm (h : f.Independent g) : g.Independent f := g.independent_of fun y =>
  let ⟨s, m, n⟩ := y.exists_form
  let ⟨N, ι, a, b, e⟩ := Mod.exists_onChart m
  ⟨N, ι, e.mono (by simpa), fun c => h (N.twist c) a b⟩

theorem FlatOn.independent (h : g.FlatOn .univ) (f : Map Y X) : f.Independent g := fun _ _ _ => h.acyclic _

theorem Independent.of_lines (h : ∀ c, f.Acyclic .univ (g.push (X'.O.twist c))) : f.Independent g :=
  f.independent_of fun _ => ⟨_, 𝟙 _, .of_bijective bijective_id, h⟩

end Map
end RamanujanBound.Variety
