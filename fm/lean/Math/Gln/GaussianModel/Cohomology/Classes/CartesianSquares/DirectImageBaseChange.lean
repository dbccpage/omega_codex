import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs

noncomputable section
namespace RamanujanBound.Variety.Map.Cartesian
open CategoryTheory Function TensorProduct

variable {k : Type} [Field k] {X Y X' Y' : Variety k} {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y}
  (c : Cartesian f g f' g') (N : Y.Mod)
include c

theorem pull_universal : (∀ P : g'.Pull N → Prop, (∀ a n, P (f'.ring a • g'.toPull N n)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x) ∧
    ∀ (T : Type) [AddCommGroup T] (w : X'.A →+ N →+ T), (∀ a b n, w (g.ring a * b) n = w b (f.ring a • n)) →
      ∃ v : g'.Pull N →+ T, ∀ a n, v (f'.ring a • g'.toPull N n) = w a n := by
  algebraize [f.ring, g.ring, f'.ring, g'.ring, g'.ring.comp f.ring]
  have : IsScalarTower X.A X'.A Y'.A := .of_algebraMap_eq' congr($(c.comm).ring)
  have : Algebra.IsPushout X.A X'.A Y.A Y'.A := CommRingCat.isPushout_iff_isPushout.1 c.ring.flip
  let _ := Module.compHom N f.ring
  have : IsScalarTower X.A Y.A N := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e, he⟩ : ∃ e : X'.A ⊗[X.A] N ≃+ g'.Pull N, ∀ a n, e (a ⊗ₜ n) = f'.ring a • g'.toPull N n :=
    ⟨(Algebra.IsPushout.cancelBaseChange X.A X'.A Y.A Y'.A N).symm.toAddEquiv, fun a n =>
      (Algebra.IsPushout.cancelBaseChange_symm_tmul X.A X'.A Y.A Y'.A N a n).trans (tmul_eq_smul_one_tmul _ n)⟩
  refine ⟨fun P a b => e.surjective.forall.2 fun x => ?_, fun T _ w h => ⟨(liftAddHom (R := X.A) w h).comp e.symm.toAddMonoidHom, fun a n => ?_⟩⟩
  · exact x.inductionOn (fun _ _ => he .. ▸ a ..) fun _ _ p q => e.map_add .. ▸ b _ _ p q
  · rw [← he]; exact congrArg (liftAddHom (R := X.A) w h) (e.symm_apply_apply _)

theorem exists_inverse (d : X'.G) : ∃ v : g'.Pull N →+ g.Pull (f.push N), ∀ {l b a x}, a ∈ X'.deg l → x ∈ (f.push N).deg b → l + g.deg b = d →
    v (f'.ring a • g'.toPull N (f.fromPush N x)) = a • g.toPull _ x := by
  classical
  have (l : X'.G) : ∃ q : N →+ f.push N, (∀ {b x}, x ∈ (f.push N).deg b → l + g.deg b = d → q (f.fromPush N x) = x) ∧
      ∀ {e n}, n ∈ N.deg e → (¬∃ b, f.deg b = e ∧ l + g.deg b = d) → q n = 0 := by
    let p (b) : N →+ f.push N := (f.toPush N b).comp ((N.proj _).codRestrict _ (N.proj_mem _)).toAddMonoidHom
    obtain ⟨q, h⟩ := N.exists_addHom fun e => if h : ∃ b, f.deg b = e ∧ l + g.deg b = d then p h.choose else 0
    refine ⟨q, fun {b x} m e => ?_, fun m e => by rw [h m, dite_eq_right e]; rfl⟩
    have z : ∃ a, f.deg a = f.deg b ∧ l + g.deg a = d := ⟨b, rfl, e⟩
    rw [h (f.fromPush_mem m), dite_eq_left z, show z.choose = b from sub_eq_zero.1 (c.deg_inj (by rw [map_sub, z.choose_spec.1, sub_self])
      (by rw [map_sub, add_left_cancel (z.choose_spec.2.trans e.symm), sub_self]))]
    exact f.push_eq (f.toPush_mem ..) m ((f.fromPush_toPush ..).trans (N.proj_of_mem (f.fromPush_mem m)))
  choose q hit miss using this
  obtain ⟨w, hw⟩ := X'.O.exists_addHom fun l => (smulAddHom X'.A (g.Pull (f.push N))).compl₂ ((g.toPull _).toAddMonoidHom.comp (q l))
  replace hw {l a} (h : a ∈ X'.deg l) (n) : w a n = a • g.toPull _ (q l n) := congr($(hw h) n)
  refine ((c.pull_universal N).2 _ w fun a b n => ?_).imp fun v h l b a x ha hx e => by rw [h, hw ha, hit l hx e]
  refine X.O.induction (fun h a ha => ?_) (by simp +contextual [add_mul, add_smul]) a
  refine X'.O.induction (fun l b hb => ?_) (by simp +contextual [mul_add]) b
  refine N.induction (fun e n hn => ?_) (by simp +contextual) n
  rw [hw hb, hw (X'.mul_mem (g.map_mem ha) hb rfl)]
  by_cases z : ∃ j, f.deg j = e ∧ g.deg h + l + g.deg j = d
  · obtain ⟨j, rfl, z⟩ := z
    obtain ⟨x, hx, rfl⟩ := (f.bijOn_fromPush N j).surjOn hn
    rw [hit _ hx z, ← LinearMap.map_smulₛₗ, hit l ((f.push N).smul_mem ha hx) (by rw [← z, map_add]; abel), LinearMap.map_smulₛₗ, mul_comm, mul_smul]
  · rw [miss _ hn z, miss l (N.smul_mem (f.map_mem ha) hn) fun ⟨j, x, y⟩ => z ⟨j - h, by simp [x], by rw [← y, map_sub]; abel⟩]
    simp

theorem exists_exchange : ∃ θ : g.pull (f.push N) ⟶ f'.push (g'.pull N), Bijective θ.hom ∧
    ∀ x, f'.fromPush (g'.pull N) (θ (g.toPull _ x)) = g'.toPull N (f.fromPush N x) := by
  obtain ⟨θ, h⟩ : ∃ θ : g.pull (f.push N) ⟶ f'.push (g'.pull N), ∀ x, f'.fromPush (g'.pull N) (θ (g.toPull _ x)) = g'.toPull N (f.fromPush N x) := by
    refine ⟨f'.unit _ ≫ f'.pushMap ((g.pullComp _ f' rfl).inv ≫ (f.pullComp _ g' c.comm).hom ≫ g'.pullMap (f.counit N)), fun x => ?_⟩
    refine (f'.fromPush_pushMap ..).trans ?_
    rw [f'.fromPush_pushLift, ← g.pullComp_toPull _ f' rfl]
    simp only [Mod.hom_comp, LinearMap.comp_apply, Mod.inv_hom_apply]
    simp
  refine ⟨θ, ⟨(Mod.injective_iff _).2 fun d x hx z => ?_, (Mod.surjective_iff _).2 fun d y hy => ?_⟩, h⟩
  · obtain ⟨v, hv⟩ := c.exists_inverse N d
    suffices v (f'.fromPush (g'.pull N) (θ x)) = x by rw [← this, z, map_zero, map_zero]
    refine g.pull_induction hx (fun l b a ha x hx e => ?_) (by simp +contextual only [map_add, implies_true])
    rw [map_smul, LinearMap.map_smulₛₗ, h, hv ha hx e]
  · suffices ∀ z, ∃ x ∈ (g.pull (f.push N)).deg d, f'.fromPush (g'.pull N) (θ x) = (g'.pull N).proj (f'.deg d) z from
      (this _).imp fun x e => f'.push_eq (θ.map_mem e.1) hy (e.2.trans (Mod.proj_of_mem _ (f'.fromPush_mem hy)))
    let P (z) := ∃ x ∈ (g.pull (f.push N)).deg d, f'.fromPush (g'.pull N) (θ x) = (g'.pull N).proj (f'.deg d) z
    have add : ∀ x y, P x → P y → P (x + y) := fun _ _ ⟨x, a, p⟩ ⟨y, b, q⟩ => ⟨x + y, add_mem a b, by simp only [map_add, p, q]⟩
    refine (c.pull_universal N).1 P (fun a n => ?_) add
    refine X'.O.induction (fun l a ha => ?_) (fun _ _ p q => by rw [map_add, add_smul]; exact add _ _ p q) a
    refine N.induction (fun e n hn => ?_) (fun _ _ p q => by rw [map_add, smul_add]; exact add _ _ p q) n
    have m := (g'.pull N).smul_mem (f'.map_mem ha) (g'.toPull_mem hn)
    by_cases z : f'.deg l + g'.deg e = f'.deg d
    · obtain ⟨j, rfl, e⟩ := c.deg_exact (b := e) (c := d - l) (by simp [← z])
      obtain ⟨x, hx, rfl⟩ := (f.bijOn_fromPush N j).surjOn hn
      exact ⟨_, Mod.smul_mem' _ ha (g.toPull_mem hx) (by simp [e]), by rw [map_smul, LinearMap.map_smulₛₗ, h, ← z, Mod.proj_of_mem _ m]⟩
    · exact ⟨0, zero_mem _, by rw [Mod.proj_of_ne _ m z, map_zero, map_zero]⟩

@[irreducible] def exchange : g.pull (f.push N) ⟶ f'.push (g'.pull N) := (c.exists_exchange N).choose

theorem exchange_bijective : Bijective (c.exchange N).hom := by unfold exchange; exact (c.exists_exchange N).choose_spec.1

theorem fromPush_exchange (x) : f'.fromPush (g'.pull N) (c.exchange N (g.toPull _ x)) = g'.toPull N (f.fromPush N x) := by
  unfold exchange; exact (c.exists_exchange N).choose_spec.2 x

variable {N} {M : Y.Mod} (u : M ⟶ N)

theorem exchange_natural : (f'.pushMap (g'.pullMap u)).hom ∘ₗ (c.exchange M).hom = (c.exchange N).hom ∘ₗ (g.pullMap (f.pushMap u)).hom := by
  refine congrArg Mod.Hom.hom (f'.push_ext (u := c.exchange M ≫ f'.pushMap (g'.pullMap u)) (v := g.pullMap (f.pushMap u) ≫ c.exchange N) ?_)
  refine Pull.induction g (fun x => ?_) (by simp +contextual only [map_add, implies_true]) (by simp +contextual only [LinearMap.map_smulₛₗ, implies_true])
  refine (f'.fromPush_pushMap ..).trans (.trans ?_ (c.fromPush_exchange N (f.pushMap u x)).symm)
  rw [c.fromPush_exchange, f.fromPush_pushMap]; rfl

theorem injOn_iff {S : Set X'.Point} : X'.InjOn S (g.pullMap (f.pushMap u)).hom ↔ X'.InjOn S (f'.pushMap (g'.pullMap u)).hom :=
  injOn_congr (.of_bijective (c.exchange_bijective M)) (.of_injective (c.exchange_bijective N).1) (c.exchange_natural u)

end RamanujanBound.Variety.Map.Cartesian
