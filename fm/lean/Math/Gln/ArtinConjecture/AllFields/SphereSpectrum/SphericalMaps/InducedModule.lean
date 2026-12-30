import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCochains
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch Function
open ArtinSoluble.Z.K hiding ExactAt cob
variable {p : ℕ} [Fact p.Prime] {J V : Type} [SmallCategory J] {A B : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, Module (ZMod p) (B j)]

structure MeanDiagram.IsSum (X : MeanDiagram p A) (T : Act J V) (pr : ∀ j, V → Module.End (ZMod p) (A j)) : Prop where
  mean : ∀ j m, IsMean p (pr j m)
  nat : ∀ {i j} (φ : i ⟶ j) m a, pr j (T.act φ m) (X.map φ a) = X.map φ (pr i m a)
  idem : ∀ j m a, pr j m (pr j m a) = pr j m a
  orth : ∀ j m n a, m ≠ n → pr j m (pr j n a) = 0
  span : ∀ j a, a ∈ AddSubmonoid.closure {b | ∃ m, pr j m b = b}

namespace MeanDiagram.IsSum
variable {X : MeanDiagram p A} {T : Act J V} {pr : ∀ j, V → Module.End (ZMod p) (A j)} (h : X.IsSum T pr)

abbrev fam : Fam p V A where
  toAct := T
  toMeanDiagram := X
  sub j s := ⟨⟨⟨{a | ∀ m ∈ s, pr j m a = a}, fun a b m k => by rw [map_add, a m k, b m k]⟩, by simp⟩, fun a m k => by rw [map_neg, a m k]⟩
  null _ _ := ⊥
  sub_anti _ _ _ _ l _ a m k := a m (l k)
  null_anti := by simp
  sub_act φ _ _ _ a := List.forall_mem_map.2 fun m k => by rw [h.nat, a m k]
  null_act := by simp +contextual
  pair j _ _ := .bot ⟨fun v a m k => (h.mean j m v).trans (congrArg Mean.mean (funext fun i => a i m k))⟩ fun _ _ => .rfl

theorem isCocycle {Y : Dg B} (f : ∀ j, A j →+ B j) (nat : ∀ {i j} (φ : i ⟶ j) a, f j (X.map φ a) = Y.map φ (f i a)) :
    h.fam.IsCocycle Y 0 fun j _ => f j :=
  ⟨⟨by simp, by simp +contextual, fun φ _ _ a _ => nat φ a⟩, fun j s l a _ => by obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 l; simp [cob]⟩

include h in
theorem exists_glue {M : Type} [AddCommGroup M] (j) (g : V → A j →+ M) : ∃ G : A j →+ M, ∀ m a, pr j m a = a → G a = g m a := by
  have z {m n a} (e : pr j m a = a) (ne : n ≠ m) : g n (pr j n a) = 0 := by rw [← e, h.orth _ _ _ _ ne, map_zero]
  have fin (a) : (support fun m => g m (pr j m a)).Finite := by
    induction h.span j a using AddSubmonoid.closure_induction with
    | mem a e => exact e.elim fun m e => (Set.finite_singleton m).subset fun n k => by_contra fun ne => k (z e ne)
    | zero => simp
    | add a b _ _ x y => simp only [map_add]; exact (x.union y).subset (support_add _ _)
  exact ⟨.mk' (fun a => ∑ᶠ m, g m (pr j m a)) fun a b => by simp only [map_add]; exact finsum_add_distrib (fin a) (fin b),
    fun m a e => (finsum_eq_single _ m fun _ => z e).trans (by rw [e])⟩

theorem qis (j) : IsQuasiIsomorphism (N := X.cx.M j) (h.fam.ev 0 (fun _ _ a => a) j) := by
  have co : h.fam.IsCocycle X.toDg 0 fun _ _ a => a := h.isCocycle (fun _ => .id _) fun _ _ => rfl
  have one {m a} (e : pr j m a = a) : a ∈ h.fam.sub j [m] := List.forall_mem_singleton.2 e
  obtain ⟨G, hG⟩ := h.exists_glue j fun m => .mk' (fun a => h.fam.of j [m] (pr j m a)) fun a b => by
    rw [map_add, Fam.of_add (one (h.idem ..)) (one (h.idem ..))]
  replace hG (m a) (e : pr j m a = a) : G a = h.fam.of j [m] a := (hG m a e).trans (congrArg (h.fam.of j [m]) e)
  have dup {s a} (m : a ∈ h.fam.sub j s) : a ∈ h.fam.sub j (s.take 1 ++ s) := fun x k => m x ((List.mem_append.1 k).elim List.mem_of_mem_take id)
  have c : h.fam.IsCo j fun s a => h.fam.of j (s.take 1 ++ s) a :=
    ⟨by simp, fun _ _ _ a _ b => Fam.of_add (dup a) (dup b), fun _ _ _ _ z => Fam.of_null z⟩
  obtain ⟨H, hH⟩ : ∃ H : Module.End (ZMod p) (h.fam.FamilyChains j), ∀ s, ∀ a ∈ h.fam.sub j s, H (h.fam.of j s a) = h.fam.of j (s.take 1 ++ s) a :=
    ⟨_, fun _ _ => c.desc_of⟩
  have key : ∀ x, d (H x) + H (d x) + G (h.fam.ev 0 (fun _ _ a => a) j x) = x := by
    refine Fam.ext _ _ (fun _ _ => by simp only [map_add]; abel) (fun _ _ => rfl) fun s ne a m => ?_
    obtain rfl | a0 := eq_or_ne a 0
    · rw [Fam.of_null (zero_mem _)]; simp
    obtain ⟨x, hx⟩ := s.exists_mem_of_ne_nil ne
    have top {t : List V} (n : t ≠ []) (l : t ⊆ s) : t.take 1 = [x] := by
      obtain ⟨y, t, rfl⟩ := t.exists_cons_of_ne_nil n
      exact congrArg ([·]) (by_contra fun n => a0 (by rw [← h.orth j y x a n, m x hx, m y (l (by simp))]))
    rw [hH _ _ m, Fam.d_of (dup m), Fam.d_of m, co.ev_of m, top ne (List.Subset.refl _), map_cob H]
    have e : cob (fun t => H (h.fam.of j t a)) s = cob (fun t => h.fam.of j (x :: t) a - if t = [] then h.fam.of j [x] a else 0) s :=
      Fam.cob_congr' m (by simp) fun t n l m => by rw [hH _ _ m, top n l, if_neg n, sub_zero]; rfl
    rw [e, cob_sub, List.singleton_append, cob]
    obtain ⟨y, t, rfl⟩ := s.exists_cons_of_ne_nil ne
    by_cases z : t = [] <;> simp [z, cob, cob_zero, hG x a (m x hx)]
  refine ⟨fun x y z e => ⟨H x, ?_⟩, fun (a : A j) _ => ⟨G a, 0, ?_⟩⟩
  · simpa [z, show h.fam.ev 0 (fun _ _ a => a) j x = 0 from e.symm] using key x
  suffices d (G a) = 0 ∧ h.fam.ev 0 (fun _ _ a => a) j (G a) = a from ⟨this.1, this.2.trans (add_zero a).symm⟩
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ (h.span j a)
  · rintro a ⟨m, e⟩; rw [hG m a e, Fam.d_of (one e), co.ev_of (one e)]; simp [cob]
  all_goals simp +contextual

include h

theorem sph [StableData p] [Stable p] (Y : MeanDiagram p B) (f : ∀ j, A j →+ B j) (nat : ∀ {i j} (φ : i ⟶ j) a, f j (X.map φ a) = Y.map φ (f i a))
    (me : ∀ j m, IsMean p fun a => f j (pr j m a)) : Sph (𝟭 J) X.lift Y.lift 0 fun j => f j := by
  have co : h.fam.IsCocycle X.toDg 0 fun _ _ a => a := h.isCocycle (fun _ => .id _) fun _ _ => rfl
  have a := (Fam.Spherical.of_mean co fun _ _ _ _ => rfl).sph
  have b := (Fam.Spherical.of_mean (X := Y) (h.isCocycle f nat) fun j m v k => by
    simpa only [h.mean j m v, fun i => k i m (List.mem_singleton_self m)] using me j m v).sph
  rw [one_smul] at a b
  refine a.cancel_source h.qis (Dg.isMap (u := 𝟭 J) (fun j => f j) (fun _ => map_add _) nat) (b.congr fun j => ?_)
  refine Fam.ext (M := B j) _ _ (map_add _) (by simp) fun s _ a m => ?_
  rw [co.ev_of m, (h.isCocycle f nat).ev_of m, apply_ite (f j), map_zero]

theorem tensor (Y : MeanDiagram p B) : (Y.tensor X).IsSum T fun j m => (pr j m).lTensor (B j) where
  mean j m := .tensor .id (h.mean j m)
  nat φ m a := by induction a <;> simp_all [h.nat]
  idem j m a := by induction a <;> simp_all [h.idem]
  orth j m n a ne := by induction a <;> simp_all [h.orth _ _ _ _ ne]
  span j a := by
    refine TensorProduct.induction_on a (zero_mem _) (fun b a => ?_) fun _ _ => add_mem
    induction h.span j a using AddSubmonoid.closure_induction with
    | mem a e => exact AddSubmonoid.subset_closure (e.imp fun m e => by simp [e])
    | zero => simp
    | add _ _ _ _ x y => rw [TensorProduct.tmul_add]; exact add_mem x y

theorem comap {I : Type} [SmallCategory I] (u : I ⥤ J) : (X.comap u).IsSum (T.comap u) fun i => pr (u.obj i) :=
  ⟨fun _ => h.mean _, fun _ => h.nat _, fun _ => h.idem _, fun _ => h.orth _, fun _ => h.span _⟩

end ArtinAllFields.SphereSpectrum.MeanDiagram.IsSum
