import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing Function DirectSum
open scoped ENNReal

variable {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] (𝒜 : ℤ → S) [GradedRing 𝒜] {r : ℕ} {R : Type} [Ring R] {a b k n : ℤ}

structure Coords (r : ℕ) where
  x : Fin (r + 1) → B
  mem (i) : x i ∈ 𝒜 1
  central (i) (y : B) : Commute (x i) y

def below (n : ℤ) : AddSubgroup B := .closure {x | ∃ k ≤ n, x ∈ 𝒜 k}

variable {𝒜} {M N : GrMod 𝒜 (ModuleCat.{0} R)}

abbrev Coords.axes (c : Coords 𝒜 r) : Axes 𝒜 r :=
  ⟨1, c.x, c.mem, c.central, fun g _ => ⟨0, Ideal.subset_span (Set.mem_iUnion.2 ⟨-g, by simpa using SetLike.one_mem_graded 𝒜⟩)⟩⟩

structure IsTop (t : B) (p : M ⟶ N) : Prop where
  inj {a b : ℤ} : a + 1 = b → Injective (M.act a b t)
  exact {a b : ℤ} : a + 1 = b → Exact (M.act a b t) (p.app b)
  onto {a : ℤ} : 0 ≤ a → Surjective (p.app a)

open Free (Sp coords) in
theorem Coords.exists_elements (c : Coords 𝒜 r) (M : GrMod 𝒜 (ModuleCat.{0} R)) : ∃ (V : _) (E : (affine c.axes).Elements (fun n : ℤ => n) M V),
    ∀ i {a b : ℤ}, a + 1 = b → ∀ m, (coords 0 r).val i • E.of a m = E.of b (M.act a b (c.x i) m) := by
  obtain ⟨V, ⟨E⟩⟩ : ∃ V, Nonempty ((affine c.axes).Elements (fun n : ℤ => n) M V) := ⟨_, ⟨Affine.elementsAt _ M (𝟭 _) _ fun a b : ℤ => mul_one (b - a)⟩⟩
  refine ⟨V, E, fun i a b e m => (E.of_act (a := a) (b := b) ((Sp 0 r).O.mem_of_eq ((coords 0 r).mem i) (eq_sub_of_add_eq' e)) m).symm.trans ?_⟩
  rw [affine_coords]

open Free (Sp coords) in
theorem Coords.mono_toH₀ (c : Coords 𝒜 r) (h : ∀ b ≥ a, ∀ m, (∀ i, M.act b (b + 1) (c.x i) m = 0) → m = 0) : Mono ((c.axes.toH₀ R a).app M) := by
  obtain ⟨V, E, e⟩ := c.exists_elements M
  refine (E.mono_iff a).2 fun _ k t => ?_
  obtain ⟨m, rfl⟩ := E.mem_deg.1 k
  obtain ⟨n, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := (LinearMap.toSpanSingleton _ _ (E.of a m)).ker) t (Sp 0 r).irr_fg
  clear k t
  induction n generalizing a with
  | zero => simpa using @l 1 (by simp)
  | succ n ih =>
    refine E.of_eq_zero.2 (h a le_rfl m fun i => E.of_eq_zero.1 (ih (a := a + 1) (fun b _ => h b (by omega)) _ fun z k => ?_))
    exact (congrArg (z • ·) (e i rfl m)).symm.trans ((smul_smul ..).trans (l (Ideal.mul_mem_mul k (coords_mem i))))

open Free (Sp coords) in
open Variety in
theorem IsTop.good {c : Coords 𝒜 r} {p : M ⟶ N} (h : IsTop (c.x 0) p) (mono : ∀ b ≥ a, Mono ((c.axes.toH₀ R b).app N)) :
    IsIso ((c.axes.toH₀ R a).app M) ∧ (0 ≤ a → (∀ b ≥ a, c.axes.Good N b) → c.axes.Good M a) := by
  obtain ⟨V, E, e⟩ := c.exists_elements M
  obtain ⟨W, F, -⟩ := c.exists_elements N
  obtain ⟨u, ov⟩ := E.exists_over F 1 p
  simp only [Affine.Elements.Over, one_smul] at ov
  have irr := coords_mem (r := r) 0
  have mem := (coords 0 r).mem 0
  replace e := @e 0
  generalize (coords 0 r).val 0 = t at e irr mem
  have zero (v : V) : t • u v = 0 := E.induction (fun (a : ℤ) m => by
    rw [← map_smul, e rfl, ov]; exact F.of_eq_zero.2 ((h.exact rfl).apply_apply_eq_zero m)) (by simp +contextual) v
  have div {b : ℤ} {v} (k : v ∈ V.deg b) (z : u v = 0) : ∃ w ∈ V.deg (b - 1 : ℤ), t • w = v := by
    obtain ⟨m, rfl⟩ := E.mem_deg.1 k
    obtain ⟨m, rfl⟩ := (h.exact (sub_add_cancel b 1) m).1 (F.of_eq_zero.1 ((ov ..).symm.trans z))
    exact ⟨_, E.of_mem _ m, e (sub_add_cancel b 1) m⟩
  have onto {b : ℤ} {w} (k : w ∈ W.deg b) (l : 0 ≤ b) : w ∈ u.hom.range := by
    obtain ⟨m, rfl⟩ := F.mem_deg.1 k
    obtain ⟨m, rfl⟩ := h.onto l m
    exact ⟨_, ov ..⟩
  have S : (Sp 0 r).ShortExact (.lsmul _ V t) u.hom := by
    refine ⟨fun v (z : t • v = 0) => V.mem_of_proj_mem fun b : ℤ => ?_, by simp [zero], fun v z _ _ => ⟨0, ?_⟩, fun w => ?_⟩
    · obtain ⟨m, k⟩ := E.mem_deg.1 (V.proj_mem b v)
      have := V.proj_add_smul mem b v
      rw [z, map_zero, ← k, e rfl] at this
      rw [← k, E.of_eq_zero.2 ((map_eq_zero_iff _ (h.inj rfl)).1 (E.of_eq_zero.1 this.symm))]
      exact zero_mem _
    · rw [pow_zero, one_smul]
      exact V.mem_of_proj_mem (S := (LinearMap.lsmul _ V t).range) fun b : ℤ => (div (V.proj_mem b v) (by rw [← Mod.proj_hom, z, map_zero])).imp fun _ => And.right
    suffices u.hom.range.mkQ w ∈ (Sp 0 r).torsion _ from fun x m => (this x m).imp fun _ => (Submodule.Quotient.mk_eq_zero _).1
    refine F.induction (fun (b : ℤ) m x k => ?_) (fun _ _ a b => by rw [map_add]; exact add_mem a b) w
    refine Ideal.span_le (I := .radical (LinearMap.toSpanSingleton _ _ _).ker).2 (Set.range_subset_iff.2 fun i => ⟨b.natAbs, ?_⟩) (Free.irr_eq.le k)
    exact (Submodule.Quotient.mk_eq_zero _).2 (onto (b := b.natAbs • (1 : ℤ) + b) (W.smul_mem ((Sp 0 r).pow_mem ((coords 0 r).mem i) _) (F.of_mem b m))
      (by rw [nsmul_one]; omega))
  have one : IsIso ((c.axes.toH₀ R a).app M) := by
    refine @isIso_of_mono_of_epi _ _ _ _ _ _ (c.mono_toH₀ fun b _ m z => h.inj rfl ((z 0).trans (map_zero _).symm)) ((E.epi_iff a).2 fun s m => ?_)
    obtain ⟨n, v, m, k⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (s := ⟨_, t, mem⟩) (Ideal.le_radical irr) m
    change v ∈ V.deg (a + n • (1 : ℤ) : ℤ) at m
    induction n generalizing v with
    | zero => exact ⟨v, by simpa using k⟩
    | succ n ih =>
      rw [pow_succ', mul_smul, ← mapH_lsmul] at k
      obtain ⟨w, d, rfl⟩ := div m ((F.mono_iff _).1 (mono (a + (n + 1) • 1) (by simp; omega)) _ (u.map_mem m)
        (toH_eq_zero.1 (by rw [← mapH_toH, k]; exact (S.exact₂ 0).apply_apply_eq_zero _)))
      exact ih w (S.injective ((mapH_toH ..).trans k)) (V.mem_of_eq d (show a + (n + 1) • (1 : ℤ) - 1 = _ by module))
  refine ⟨one, fun pos good => (E.good_iff a).2 ⟨(E.isIso_iff a).1 one, fun i => (Submodule.eq_bot_iff _).2 fun s m => ?_⟩⟩
  obtain ⟨n, z⟩ := (Sp 0 r).null_H V i s t irr
  clear one mono
  induction n generalizing a s with
  | zero => simpa using z
  | succ n ih =>
    obtain ⟨w, k, rfl⟩ := ShortExact.exists₁ (M := V.twist (-1 : ℤ)) (N := V) (g := u) (d := (1 + a : ℤ))
      (f := ⟨.lsmul _ V t, fun {g : ℤ} _ m => V.smul_mem' mem m (add_add_neg_cancel'_right 1 g)⟩) S (c := s)
      ((Mod.cohomologyDegreePart_twist ..).ge ((V.H _).mem_of_eq m (show a = 1 + a + -1 by omega)))
      ((mapH_lsmul ..).trans (ih (a := 1 + a) (by omega) (fun b _ => good b (by omega)) _ ((V.H _).smul_mem mem m) (by rwa [smul_smul, ← pow_succ])))
    have g := (F.good_iff (1 + a : ℤ)).1 (good _ (by omega))
    obtain _ | i := i
    · obtain ⟨w, d, rfl⟩ := g.exists k
      obtain ⟨v, rfl⟩ := onto d (by omega)
      exact (S.exact₃ 0 _).2 ⟨_, mapH_toH ..⟩
    · rw [(Submodule.eq_bot_iff _).1 (g.higher i) w k]; exact map_zero _

theorem mem_below {x} (h : x ∈ 𝒜 k) (l : k ≤ n) : x ∈ below 𝒜 n := AddSubgroup.subset_closure ⟨k, l, h⟩

@[elab_as_elim] theorem below_induction {P : B → Prop} {x} (h : x ∈ below 𝒜 n) (mem : ∀ k ≤ n, ∀ x ∈ 𝒜 k, P x) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  AddSubgroup.closure_induction'' (fun _ ⟨k, l, m⟩ => mem k l _ m) (fun _ ⟨k, l, m⟩ => mem k l _ (neg_mem m)) (mem n le_rfl _ (zero_mem _)) (fun x y _ _ => add x y) h

instance : SetLike.GradedMonoid (below 𝒜) where
  one_mem := mem_below (SetLike.one_mem_graded 𝒜) le_rfl
  mul_mem _ _ _ _ x y := below_induction x (fun _ k _ x => below_induction y (fun _ l _ y => mem_below (SetLike.mul_mem_graded x y) (add_le_add k l))
    fun _ _ a b => by rw [mul_add]; exact add_mem a b) fun _ _ a b => by rw [add_mul]; exact add_mem a b

theorem decompose_eq {x} (h : x ∈ 𝒜 k) (n) : decompose 𝒜 x n = if k = n then x else 0 := by
  split_ifs with e; exacts [decompose_of_mem_same 𝒜 (e ▸ h), decompose_of_mem_ne 𝒜 h e]

variable (𝒜)

abbrev coneDeg := Rees.deg (below 𝒜)

def inCone : B →+* Rees (below 𝒜) := Rees.lift _ 𝒜 (.id ℤ) (.id B) fun _ _ h => mem_below h le_rfl

def horizon : Rees (below 𝒜) := .of _ 1 1 (mem_below (SetLike.one_mem_graded 𝒜) zero_le_one)

theorem exists_leading : ∃ φ : Rees (below 𝒜) →+* B, ∀ n, ∀ x ∈ coneDeg 𝒜 n, φ x = decompose 𝒜 (Rees.val _ x) n :=
  exists_ringHom _ _ (by simp) (fun _ => by rw [map_one, decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]) fun a b x y hx hy _ => by
    rw [map_mul]
    refine below_induction (Rees.val_mem hx) (fun k _ x hx => ?_) (by simp +contextual [add_mul, -decompose_mul])
    refine below_induction (Rees.val_mem hy) (fun l _ y hy => ?_) (by simp +contextual [mul_add, -decompose_mul])
    rw [decompose_eq hx, decompose_eq hy, decompose_eq (SetLike.mul_mem_graded hx hy)]; split_ifs <;> first | omega | simp

def leading : Rees (below 𝒜) →+* B := (exists_leading 𝒜).choose

variable {𝒜}

theorem leading_eq {x} (h : x ∈ coneDeg 𝒜 n) : leading 𝒜 x = decompose 𝒜 (Rees.val _ x) n := (exists_leading 𝒜).choose_spec n x h
theorem inCone_mem (n x) (h : x ∈ 𝒜 n) : inCone 𝒜 x ∈ coneDeg 𝒜 n := Rees.lift_mem (below 𝒜) 𝒜 (.id ℤ) _ _ _ _ h
theorem horizon_mem (e : a + 1 = b) : horizon 𝒜 ∈ coneDeg 𝒜 (b - a) := eq_sub_of_add_eq' e ▸ Rees.of_mem ..
@[simp] theorem val_inCone (x) : Rees.val _ (inCone 𝒜 x) = x := Rees.val_lift ..
@[simp] theorem val_horizon : Rees.val _ (horizon 𝒜) = 1 := Rees.val_of ..

@[simp] theorem leading_inCone (x) : leading 𝒜 (inCone 𝒜 x) = x :=
  Decomposition.inductionOn 𝒜 (by simp) (fun x => by simp [leading_eq (inCone_mem _ _ x.2)]) (by simp +contextual) x

@[simp] theorem leading_horizon : leading 𝒜 (horizon 𝒜) = 0 := by
  rw [leading_eq (horizon_mem (a := 0) rfl), val_horizon, decompose_eq (SetLike.one_mem_graded 𝒜)]; rfl

@[elab_as_elim] theorem cone_induction {P : Rees (below 𝒜) → Prop} {x} (h : x ∈ coneDeg 𝒜 n)
    (mem : ∀ (j : ℕ) (k : ℤ), j + k = n → ∀ y ∈ 𝒜 k, P (horizon 𝒜 ^ j * inCone 𝒜 y)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  suffices ∃ y ∈ coneDeg 𝒜 n, Rees.val _ y = Rees.val _ x ∧ P y from let ⟨_, m, e, p⟩ := this; Rees.ext m h e ▸ p
  refine below_induction (Rees.val_mem h) (fun k l y m => ⟨_, ?_, ?_, mem (n - k).toNat k (by omega) y m⟩)
    fun _ _ ⟨x, a, b, c⟩ ⟨y, d, e, f⟩ => ⟨_, add_mem a d, by simp [b, e], add x y c f⟩
  · simpa [l] using SetLike.mul_mem_graded (SetLike.pow_mem_graded (n - k).toNat (horizon_mem (𝒜 := 𝒜) (a := 0) rfl)) (inCone_mem _ _ m)
  · simp

abbrev Coords.cone (c : Coords 𝒜 r) : Coords (coneDeg 𝒜) r :=
  haveI m i := add_mem (inCone_mem _ _ (c.mem i)) (nsmul_mem (horizon_mem (𝒜 := 𝒜) (a := 0) rfl) (1 - i.1))
  ⟨_, m, fun i => Rees.central (m i) fun y => by simpa using (c.central i y).add_left (Nat.cast_commute (1 - i.1) y)⟩

abbrev Coords.top (c : Coords 𝒜 r) : Hom c.cone.axes c.axes :=
  ⟨.id ℤ, leading 𝒜, fun _ _ h => (leading_eq h).symm ▸ SetLike.coe_mem _, rfl, by simp⟩

variable (N) (T : Set ℤ)

def window (n : ℤ) : Submodule R (Tot N) := ⨆ k : {k // k ∈ T ∧ k ≤ n}, (Tot.of N k).range

variable {N T}

theorem mem_window (h : k ∈ T) (l : k ≤ n) (m) : Tot.of N k m ∈ window N T n := Submodule.mem_iSup_of_mem ⟨k, h, l⟩ ⟨m, rfl⟩

@[elab_as_elim] theorem window_induction {P : Tot N → Prop} {x} (h : x ∈ window N T n) (mem : ∀ k ∈ T, k ≤ n → ∀ m, P (Tot.of N k m)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) : P x := Submodule.iSup_induction (motive := P) _ h (by rintro k _ ⟨m, rfl⟩; exact mem k k.2.1 k.2.2 m) zero add

theorem window_mono (l : a ≤ b) : window N T a ≤ window N T b := iSup_le (by rintro k _ ⟨m, rfl⟩; exact mem_window k.2.1 (k.2.2.trans l) m)

theorem window_part {x} (h : x ∈ window N T a) (l : a < b) : totPart N b x = 0 :=
  window_induction h (fun k _ _ => totPart_of_ne (by omega)) (by simp) (by simp +contextual)

theorem window_sub {x} (h : x ∈ window N T b) (e : a + 1 = b) (z : totPart N b x = 0) : x ∈ window N T a := by
  suffices x - Tot.of N b (totPart N b x) ∈ window N T a by simpa [z]
  refine window_induction h (fun k t l m => ?_) (by simp) fun _ _ a b => by rw [map_add, map_add, add_sub_add_comm]; exact add_mem a b
  obtain rfl | l := l.eq_or_lt
  · simp
  · simpa [totPart_of_ne l.ne] using mem_window t (show k ≤ a by omega) m

variable (R) (stable : ∀ k, ∀ x ∈ 𝒜 k, ∀ e ∈ T, x = 0 ∨ k + e ∈ T)

abbrev windowF : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod (coneDeg 𝒜) (ModuleCat.{0} R) where
  obj N := filtMod _ (Rees.val _) (window N T) fun a b _ x _ m => below_induction (Rees.val_mem x)
    (fun k _ x h => window_induction m (fun e t _ m => (stable k x h e t).elim (by simp +contextual) fun t => by
      rw [Tot.smul_of _ h rfl]; exact mem_window t (by omega) _) (by simp) fun _ _ a b => by rw [smul_add]; exact add_mem a b)
    fun _ _ a b => by rw [add_smul]; exact add_mem a b
  map f := filtMap (Tot.map f) (Tot.map_smul f) fun _ _ m => window_induction m (fun _ t l _ => by rw [Tot.map_of]; exact mem_window t l _) (by simp)
    fun _ _ a b => by rw [map_add]; exact add_mem a b
  map_id _ := by ext _ m; exact congr($Tot.map_id m.1)
  map_comp f g := by ext _ m; exact congr($(Tot.map_comp f g) m.1)

instance : (windowF R stable).Additive := ⟨fun {_ _ f g} => by ext _ m; exact congr($(Tot.map_add' f g) m.1)⟩

variable {R} in
theorem windowF_act {x} (h : x ∈ coneDeg 𝒜 (b - a)) (m : window N T a) : (((windowF R stable).obj N).act a b x m).1 = Rees.val _ x • m.1 :=
  congr(Rees.val _ $(decompose_of_mem_same _ h) • m.1)

variable {R} (c : Coords 𝒜 r) (N)

theorem exists_isTop : ∃ p : (windowF R stable).obj N ⟶ (c.top.res R).obj N, (∀ a ≥ 0, a ∈ T) → IsTop (horizon 𝒜) p := by
  have act {a b : ℤ} (e : a + 1 = b) m : (((windowF R stable).obj N).act a b (horizon 𝒜) m).1 = m.1 := by
    rw [windowF_act _ (horizon_mem e), val_horizon, one_smul]
  refine ⟨GrMod.homMk (fun a => ModuleCat.ofHom (totPart N a ∘ₗ (window N T a).subtype)) fun a b x h => ?_, fun t =>
    ⟨fun e x y k => Subtype.ext (by rw [← act e, k, act e]), fun {a b} e m => ⟨fun z => ⟨⟨m.1, window_sub m.2 e z⟩, Subtype.ext (act e _)⟩, ?_⟩,
      fun l m => ⟨⟨_, mem_window (t _ l) le_rfl m⟩, totPart_of m⟩⟩⟩
  · rw [N.restrict_act _ _ c.top.mem h]
    refine ModuleCat.hom_ext <| LinearMap.ext fun m => (congrArg (totPart N b) (windowF_act stable h m)).trans
      (show _ = N.act a b (leading 𝒜 x) (totPart N a m.1) from ?_)
    rw [leading_eq h, N.act_decompose]
    refine window_induction m.2 (fun e _ l m => ?_) (by simp) (by simp +contextual)
    obtain rfl | l := l.eq_or_lt
    · simp [totPart_smul_of]
    rw [totPart_smul_of, totPart_of_ne l.ne, map_zero]
    exact below_induction (Rees.val_mem h) (fun k _ x h => by rw [N.act_of_ne h (by omega)]; rfl) (by simp +contextual)
  · rintro ⟨m, rfl⟩; exact (congrArg (totPart N b) (act e m)).trans (window_part m.2 (by omega))

theorem stable_univ : ∀ k, ∀ x ∈ 𝒜 k, ∀ e ∈ Set.univ, x = 0 ∨ k + e ∈ Set.univ := by simp

theorem exists_windowCounit : ∃ ε : GrMod.restrictF _ (.id ℤ) _ inCone_mem ⋙ windowF (𝒜 := 𝒜) R stable_univ ⟶ 𝟭 _,
    ∀ M, Epi (ε.app M) := by
  have mem {a b : ℤ} (l : a ≤ b) : horizon 𝒜 ^ (b - a).toNat ∈ coneDeg 𝒜 (b - a) := by
    simpa [l] using SetLike.pow_mem_graded (b - a).toNat (horizon_mem (𝒜 := 𝒜) (a := 0) rfl)
  have ex (M : GrMod (coneDeg 𝒜) (ModuleCat.{0} R)) (b : ℤ) : ∃ u : Tot (M.restrict (.id ℤ) _ inCone_mem) →ₗ[R] M.obj b,
    ∀ a m, u (Tot.of _ a m) = M.act a b (horizon 𝒜 ^ (b - a).toNat) m := ⟨Tot.desc _ fun a => (M.act a b _).hom, fun _ => Tot.desc_of _ _⟩
  choose u e using ex
  refine ⟨⟨fun M => GrMod.homMk (fun b => ModuleCat.ofHom (u M b ∘ₗ Submodule.subtype _)) fun a b x h => ?_, fun M N f => GrMod.hom_ext fun a => ?_⟩,
    fun M => (GrMod.epi_iff _).2 fun a => (ModuleCat.epi_iff_surjective _).2 fun m => ⟨⟨_, mem_window (Set.mem_univ a) le_rfl m⟩, (e ..).trans (by simp)⟩⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun m : window (M.restrict (.id ℤ) _ inCone_mem) .univ a => ?_)
    refine (congrArg (u M b) (windowF_act stable_univ h m)).trans (show _ = M.act a b x (u M a m.1) from ?_)
    refine cone_induction h (fun j k q y h => window_induction m.2 (fun i _ l m => ?_) (by simp) (by simp +contextual)) (by simp +contextual [add_smul])
    have w : y ∈ 𝒜 (k + i - i) := by simpa
    rw [map_mul, map_pow, val_horizon, val_inCone, one_pow, one_mul, Tot.smul_of _ h rfl, e, e, M.restrict_act _ _ _ w]
    refine congr($(M.act_comp (inCone_mem _ _ w) b _) m).trans (.trans ?_ congr($(M.act_comp (mem l) b _) m).symm)
    rw [mul_assoc, ← Rees.central (mem l) (by simp), ← mul_assoc, ← pow_add, show j + (a - i).toNat = (b - (k + i)).toNat by omega]
  · refine ModuleCat.hom_ext (LinearMap.ext fun m : window (M.restrict (.id ℤ) _ inCone_mem) .univ a =>
      show u N a (Tot.map ((GrMod.restrictF _ (.id ℤ) _ inCone_mem).map f) m.1) = f.app a (u M a m.1) from ?_)
    exact Tot.induction (fun b m => by rw [Tot.map_of, e, e]; exact congr($(f.comm b a _) m).symm) (by simp +contextual) m.1

variable [BigLength R] {N}

theorem moduleLength_eq_ker_add_map_totPart (W : Submodule R (Tot N)) (b) : moduleLength R W = moduleLength R ↥(W ⊓ (totPart N b).ker) + moduleLength R (W.map (totPart N b)) := by
  rw [moduleLength_eq_ker_add_range ((totPart N b).domRestrict W), LinearMap.range_domRestrict, ← Submodule.map_comap_subtype]
  exact congrArg (· + _) (moduleLength_congr (W.equivSubtypeMap _))

theorem window_neg (l : b < 0) : window N (.Ici 0) b = ⊥ := iSup_eq_bot.2 fun ⟨k, (_ : 0 ≤ k), _⟩ => by omega

variable (N) in
theorem moduleLength_window_le_add : moduleLength R (window N T n) ≤ moduleLength R (window N T (n - 1)) + elen (N.obj n) :=
  (moduleLength_eq_ker_add_map_totPart _ n).trans_le (add_le_add (moduleLength_mono fun _ m => window_sub m.1 (by omega) m.2) (moduleLength_le_of_injective _ (Submodule.subtype_injective _)))

theorem window_ne_top (h : ∀ a, elen (N.obj a) ≠ ⊤) (b) : moduleLength R (window N (.Ici 0) b) ≠ ⊤ := by
  induction b using Int.strongRec (m := 0) with
  | lt b l => rw [window_neg l]; simp
  | ge b _ ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih _ (sub_one_lt b), h b⟩) (moduleLength_window_le_add N)

theorem near_window (f : M ⟶ N) {η : ℝ≥0∞} (n : ℕ) (h : ∀ k < n, elen (M.obj k) + elen (N.obj k) ≤ 2 * erank (f.app k) + η) (e : b + 1 = n) :
    moduleLength R (window M (.Ici 0) b) + moduleLength R (window N (.Ici 0) b) ≤ 2 * moduleLength R ((window M (.Ici 0) b).map (Tot.map f)) + n * η := by
  induction n generalizing b with
  | zero =>
    rw [window_neg (by omega), window_neg (by omega)]; simp
  | succ n ih =>
    obtain rfl : b = n := by omega
    have lo : moduleLength R ((window M (.Ici 0) (n - 1)).map (Tot.map f)) + erank (f.app n) ≤ moduleLength R ((window M (.Ici 0) n).map (Tot.map f)) := by
      refine (add_le_add (moduleLength_mono ?_) (moduleLength_mono ?_)).trans_eq (moduleLength_eq_ker_add_map_totPart _ n).symm
      · rintro _ ⟨m, h, rfl⟩; exact ⟨⟨m, window_mono (by omega) h, rfl⟩, by simp [window_part h (sub_one_lt _)]⟩
      · rintro _ ⟨m, rfl⟩; exact ⟨_, ⟨_, mem_window (by simp) le_rfl m, rfl⟩, by simp⟩
    grw [moduleLength_window_le_add M, moduleLength_window_le_add N, ← lo, add_add_add_comm, ih (fun k _ => h k (by omega)) (by omega), h n (by omega)]
    exact le_of_eq (by push_cast; ring)

end Grand.GradedComplexes
