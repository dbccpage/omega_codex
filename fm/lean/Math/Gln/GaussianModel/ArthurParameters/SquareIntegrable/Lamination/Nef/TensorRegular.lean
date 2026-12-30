import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic
import Gln.GaussianModel.Ramanujan.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.TensorProduct
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Variety Filter CategoryTheory Function TensorProduct

variable {k : Type} [Field k] {X : Variety k} {K F F' M N : X.Mod}

variable (X) in
def NoTorsion (V : Type) [AddCommGroup V] [Module X.A V] : Prop := ∀ v : V, (∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • v = 0) → v = 0

theorem noTorsion_germs {Γ : Type} [Group Γ] (C : X.Covering Γ) (V : Type) [AddCommGroup V] [Module X.A V] : NoTorsion X (C.Germs V) := fun _ h =>
  funext₃ fun x n γ => let ⟨_, o, e⟩ := h x; (Point.germ_cancel o).1 ((congrFun₃ e x n γ).trans (smul_zero _).symm)

theorem regular_twist (reg : M.IsRegular) (g : X.G) : (M.twist g).IsRegular := ((tendsto_add_large g).eventually reg).mono fun _ => Mod.good_twist.2

theorem regular_free_tensor (reg : M.IsRegular) (ι : Type) (b : X.G) : ((X.free fun _ : ι => b).tensor M).IsRegular := by
  classical
  have good {M N : X.Mod} (e : M ≅ N) {g} : N.Good g → M.Good g := (Mod.good_congr e.hom (Mod.equiv e).bijective).2
  exact Eventually.mono (regular_twist reg b) fun g h => good (Mod.tensorComm .. ≪≫ Mod.tensorCongr (.refl M) (Mod.freeIsoSum _) ≪≫ Mod.tensorSum ..)
    (Mod.good_sum.2 fun _ => good (M.tensorLine b) h)

theorem short_tensor {f : K ⟶ F} {g : F ⟶ N} (E : X.ShortExact f.hom g.hom) (flat : X.FlatOn .univ M) :
    X.ShortExact (Mod.tensorMap f (𝟙 M)).hom (Mod.tensorMap g (𝟙 M)).hom :=
  .of_on (flat.injOn_rTensor (E.injOn _)) (flat.exactOn_rTensor (E.exactOn _)) ((E.surjOn _).rTensor M)

theorem acyclic_tensor {r : ℕ} (top : ∀ (M : Type) [AddCommGroup M] [Module X.A M], ∀ i ≥ r, ∀ c : X.H i M, c = 0) (flat : X.FlatOn .univ M) (reg : M.IsRegular)
    {l : List X.G} (h : N.Resolved l) : ∀ᶠ g in X.large, ∀ i, r ≤ i + l.length → ((N.tensor M).H (i + 1)).deg g = ⊥ := by
  induction l generalizing N with
  | nil => exact .of_forall fun _ i l => eq_bot_iff.2 fun _ _ => top _ _ (Nat.le_succ_of_le l) _
  | cons b l ih =>
    obtain ⟨ι, f, null, h⟩ := h
    filter_upwards [ih h, regular_free_tensor reg ι (-b)] with g a b i le
    exact (short_tensor (f := Mod.incl _ f.hom.ker) (.ker null) flat).bot₃ (b.higher i) (a _ (by rw [List.length_cons] at le; omega))

structure Product (q : F ⟶ N) (M : X.Mod) where
  P : X.Mod
  flat : X.FlatOn .univ P
  regular : P.IsRegular
  free : NoTorsion X P
  u : F.tensor M ⟶ P
  onto : Surjective u.hom
  zero {v} (m : M) : q v = 0 → u (v ⊗ₜ m) = 0
  desc {V : Type} [AddCommGroup V] [Module X.A V] (β : F →ₗ[X.A] M →ₗ[X.A] V) : NoTorsion X V → (∀ v m, q v = 0 → β v m = 0) →
    ∃ σ : P →ₗ[X.A] V, ∀ v m, σ (u (v ⊗ₜ m)) = β v m

theorem exists_desc {U V W : Type} [AddCommGroup U] [Module X.A U] [AddCommGroup V] [Module X.A V] [AddCommGroup W] [Module X.A W] {u : U →ₗ[X.A] V}
    (onto : Surjective u) (f : U →ₗ[X.A] W) (h : ∀ m, u m = 0 → f m = 0) : ∃ σ : V →ₗ[X.A] W, ∀ m, σ (u m) = f m :=
  ⟨u.ker.liftQ f h ∘ₗ (u.quotKerEquivOfSurjective onto).symm.toLinearMap, fun m => congrArg (u.ker.liftQ f h) (u.quotKerEquivOfSurjective_symm_apply onto m)⟩

theorem nonempty_product {q : F ⟶ N} (null : X.Null (N ⧸ q.hom.range)) (hN : X.FlatOn .univ N) (hM : X.FlatOn .univ M) (reg : (F.tensor M).IsRegular)
    (H : ∀ᶠ g in X.large, ∀ i, (((Mod.ker q).tensor M).H (i + 1)).deg g = ⊥) : Nonempty (Product q M) := by
  have E := short_tensor (f := Mod.incl _ q.hom.ker) (.ker null) hM
  let f := Mod.tensorMap q (𝟙 M) ≫ (N.tensor M).toH
  have onto : X.SurjOn .univ f.hom := (X.isoOn_toH _ _).surj.comp (E.surjOn _)
  have null := (Mod.surjOn_univ f).1 onto
  refine ⟨Mod.sub _ f.hom.range, ?_, ?_, fun v h => Subtype.ext ?_, ⟨f.hom.rangeRestrict, f.map_mem⟩, f.hom.surjective_rangeRestrict,
    fun {v} m z => Subtype.ext (show X.toH _ (q v ⊗ₜ m) = 0 by simp [z]), fun β free z => ?_⟩
  · exact (IsoOn.mk (f := f.hom.range.subtype) (.of_injective Subtype.val_injective) (.of_null (by rwa [Submodule.range_subtype]))).flatOn_iff.2
      ((X.isoOn_toH _ _).flatOn_iff.1 (hN.tensor hM))
  · filter_upwards [reg, H] with g a b
    refine (Mod.good_H.2 fun i => E.bot₃ (a.higher i) (b _)).sub_of_null null fun c hc => ?_
    obtain ⟨c, mem, rfl⟩ := E.exists₃ hc ((b 0).le (E.δ_mem hc))
    obtain ⟨m, -, rfl⟩ := a.exists mem
    exact ⟨m, (mapH_toH ..).symm⟩
  · exact (X.torsion_H _).le (mem_torsion_iff_forms.2 fun x => (h x).imp fun _ => .imp_right (congrArg Subtype.val))
  refine (exists_desc f.hom.surjective_rangeRestrict (TensorProduct.lift β) fun w e => free _ fun x => ?_).imp fun _ h _ _ => h _
  obtain ⟨s, hs, e⟩ := mem_torsion_iff_forms.1 (toH_eq_zero.1 (congrArg Subtype.val e)) x
  have zero {V : Type} [AddCommGroup V] [Module X.A V] (l : F ⊗[X.A] M →ₗ[X.A] V) (h : ∀ v m, q v = 0 → l (v ⊗ₜ m) = 0) (w) :
      l (Mod.tensorMap (Mod.incl _ q.hom.ker) (𝟙 M) w) = 0 :=
    LinearMap.congr_fun (ext' (g := l ∘ₗ q.hom.ker.subtype.rTensor M) (h := 0) fun v m => h v m v.2) w
  obtain ⟨t, ht, m, e⟩ := (Mod.exactOn_iff _ _ (zero _ fun v m h => show q v ⊗ₜ m = 0 by simp [h])).1 (E.exactOn .univ) x trivial (s.val • w) ((map_smul ..).trans e)
  exact ⟨t * s, x.isPrime.mul_notMem ht hs, by rw [← map_smul, Form.val_mul, mul_smul, ← e]; exact zero _ z _⟩

def Product.congr {q : F ⟶ N} (P : Product q M) (e : F' ≅ F) : Product (e.hom ≫ q) M where
  __ := P
  u := Mod.tensorMap e.hom (𝟙 M) ≫ P.u
  onto := P.onto.comp (LinearMap.rTensor_surjective M (Mod.equiv e).surjective)
  zero m z := P.zero m z
  desc β free z := (P.desc (β ∘ₗ e.inv.hom) free fun v m h => z _ m ((congrArg q.hom ((Mod.equiv e).apply_symm_apply v)).trans h)).imp
    fun _ h v m => (h _ m).trans (congrArg (β · m) ((Mod.equiv e).symm_apply_apply v))

structure Letters (N : X.Mod) where
  U : Type
  [group : AddCommGroup U]
  [module : Module k U]
  deg : X.G
  q : (X.const U).twist deg ⟶ N
  onto : X.SurjOn .univ q.hom
  product {M : X.Mod} : X.FlatOn .univ M → M.IsRegular → Nonempty (Product q M)

attribute [instance] Letters.group Letters.module

theorem nonempty_letters (flat : X.FlatOn .univ N) (h : N.Resolvable) : Nonempty (Letters N) := by
  classical
  obtain ⟨r, top⟩ := X.exists_H_eq_zero
  obtain ⟨_ | ⟨b, l⟩, len, h⟩ := h (r + 1)
  · cases len
  obtain ⟨ι, f, null, h⟩ := h
  let e : (X.const (ι →₀ k)).twist (-b) ≅ X.free fun _ : ι => -b := Mod.isoOfBijective ⟨(finsuppScalarRight k X.A X.A ι).toLinearMap, fun {g m} h =>
    constDeg_induction (Q := fun m => finsuppScalarRight k X.A X.A ι m ∈ (X.free fun _ : ι => -b).deg g) h
      (fun a ha v => Mod.mem_free.2 fun i => by simpa using Submodule.smul_mem _ (v i) ha) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
    (LinearEquiv.bijective _)
  exact ⟨_, _, e.hom ≫ f, (SurjOn.of_null null).comp (.of_surjective (Mod.equiv e).surjective), fun hM reg =>
    (nonempty_product null flat hM (regular_free_tensor reg ..) ((acyclic_tensor top hM reg h).mono fun _ h i => h i (by rw [List.length_cons] at len; omega))).map (·.congr e)⟩

end ArthurParameters.Nef
