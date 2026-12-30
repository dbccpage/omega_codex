import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Premodule

open Matrix Filter

noncomputable section

def Filter.denseOpen (α : Type*) [TopologicalSpace α] : Filter α where
  sets := {S | ∃ V ⊆ S, IsOpen V ∧ Dense V}
  univ_sets := ⟨.univ, by simp⟩
  sets_of_superset := by grind
  inter_sets := fun ⟨V, _⟩ ⟨V', _⟩ => ⟨V ∩ V', by grind [IsOpen.inter, Dense.inter_of_isOpen_left]⟩

namespace ValuedModule

open Premodule

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}

variable (X) in
structure Cover where
  {ν : Type}
  [fintype : Fintype ν]
  obj : M.Obj ν
  map : Matrix μ ν R
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D

attribute [instance] Cover.fintype

variable (X A) in
theorem exists_cover_directSum [DecidableEq ι] :
    ∃ S : Cover X, ∃ a ∈ M.hom S.obj A, ∃ j ∈ M.hom A S.obj, a * j = 1 ∧ S.map * j = 0 := by
  classical
  let p : Matrix μ (μ ⊕ ι) R := fromCols 1 0
  let a : Matrix ι (μ ⊕ ι) R := fromCols 0 1
  let i : Matrix (μ ⊕ ι) μ R := fromRows 1 0
  let j : Matrix (μ ⊕ ι) ι R := fromRows 0 1
  obtain ⟨pi, pj, ai, aj⟩ : p * i = 1 ∧ p * j = 0 ∧ a * i = 0 ∧ a * j = 1 := by
    simp [p, a, i, j, fromCols_mul_fromRows]
  obtain ⟨S, ⟨hi, hp⟩, hj, ha⟩ :
      ∃ S, (i ∈ M.hom X S ∧ p ∈ M.hom S X) ∧ j ∈ M.hom A S ∧ a ∈ M.hom S A := by
    simpa using! exists_factorization_of_mul_mem_hom (μ := (cond · ι μ)) (A := Bool.rec X A)
      (i := Bool.rec i j) (p := Bool.rec p a) (by simp [M.one_mem, *])
  refine ⟨⟨S, p, fun hu => ?_, (M.mul_mem · hp)⟩, a, ha, j, hj, aj, pj⟩
  simpa [Matrix.mul_assoc, pi] using M.mul_mem hu hi

theorem exists_cover_sub_mem {s : Matrix κ μ R} (hs : s ∈ M.hom X (M.mapSup A t B)) :
    ∃ Y : Cover X, ∃ a ∈ M.hom Y.obj A, s * Y.map - t * a ∈ M.hom Y.obj B := by
  classical
  obtain ⟨⟨S, p, onto⟩, a, ha, j, hj, aj, pj⟩ := exists_cover_directSum A X
  let d := s * p - t * a
  let Y := M.infComap S d B
  obtain ⟨le, maps⟩ : 1 ∈ M.hom Y S ∧ d ∈ M.hom Y B := mem_infComap_self ..
  have image : 1 ∈ M.hom (M.mapSup S d B) (M.mapSup A t B) := by
    simpa [M.mem_mapSup, mem_mapSup_self] using
      sub_mem (onto.2 hs) (M.mul_mem (mem_mapSup_self ..).1 ha)
  have kernel : 1 ∈ M.hom (M.infComap A j Y) (M.infComap A t B) := by
    simpa [M.mem_infComap, mem_infComap_self, d, Matrix.sub_mul, Matrix.mul_assoc, aj, pj] using
      M.mul_mem maps (mem_infComap_self A j Y).2
  have all : M.mapSup A j Y = S := M.eq_of_val_le (by simp [M.mem_mapSup, hj, le]) <| by
    linarith [M.modular A j Y, M.modular S d B, M.modular A t B, M.val_mono image,
      M.val_mono kernel]
  refine ⟨⟨Y, p, ?_⟩, a, by simpa using M.mul_mem ha le, maps⟩
  intros
  rw [← onto, ← all, M.mem_mapSup, Matrix.mul_assoc, pj]
  simp

inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj

variable (M) in
structure Chain where
  {ν : Type}
  [fintype : Fintype ν]
  {obj : M.Obj ν}
  links : ChainTo obj

attribute [instance] Chain.fintype

abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩

instance : TopologicalSpace M.Chain where
  IsOpen U := ∀ σ ∈ U, ∀ c, σ.extend c ∈ U
  isOpen_univ := by simp
  isOpen_inter := by grind
  isOpen_sUnion := by grind

local notation "generic" => denseOpen (Chain M)

theorem eventually_of_extend {P : M.Chain → Prop}
    (h : ∀ᶠ σ in generic, (P σ → ∀ c, P (σ.extend c)) ∧ ∃ c, P (σ.extend c)) :
    ∀ᶠ σ in generic, P σ := by
  obtain ⟨V, h, isOpen, dense⟩ := h
  refine ⟨{σ ∈ V | P σ}, fun _ => And.right, fun σ ⟨mem, holds⟩ c => ?_,
    dense_iff_inter_open.2 fun U hU nonempty => ?_⟩
  · exact ⟨isOpen σ mem c, (h mem).1 holds c⟩
  · obtain ⟨σ, mem_U, mem⟩ := dense.inter_open_nonempty U hU nonempty
    obtain ⟨c, holds⟩ := (h mem).2
    exact ⟨σ.extend c, hU σ mem_U c, isOpen σ mem c, holds⟩

instance : (generic).NeBot :=
  have : Nonempty M.Chain := ⟨⟨.nil (M.nonempty Unit).some⟩⟩
  forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, le, _, dense⟩ => dense.nonempty.mono le

attribute [irreducible] denseOpen

variable (M) in
def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in generic, ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_vecMul]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, smul_vecMul]

def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι

omit [Fintype κ] in
theorem Chain.eval_onTuples (σ : M.Chain) (t : Matrix κ ι R) (x) :
    σ.eval (t.onTuples _ x) = t * σ.eval x := by
  ext
  simp [eval, onTuples_apply, Matrix.mul_apply]

omit [Fintype ι] in
theorem exists_eventually_eval {Q : ∀ σ : M.Chain, Matrix ι σ.ν R → Prop}
    (h : ∀ᶠ σ in generic,
      (∀ a c, Q σ a → Q (σ.extend c) (a * c.map)) ∧ ∃ c a, Q (σ.extend c) a) :
    ∃ x, ∀ᶠ σ in generic, Q σ (σ.eval x) := by
  classical
  obtain ⟨a, a_extend⟩ : ∃ a : ∀ σ : M.Chain, Matrix ι σ.ν R, ∀ (σ : M.Chain) c, a (σ.extend c) =
      if Q σ (a σ) then a σ * c.map else Classical.epsilon (Q (σ.extend c)) :=
    ⟨fun σ => σ.links.rec (motive := fun {ν} _ _ _ => Matrix ι ν R) 0 fun σ c a =>
      if Q ⟨σ⟩ a then a * c.map else Classical.epsilon (Q ⟨σ.cons c⟩), fun _ _ => rfl⟩
  have solved : ∀ᶠ σ in generic, Q σ (a σ) := by
    refine eventually_of_extend (h.mono fun σ ⟨persists, c, solvable⟩ => ⟨?kept, c, ?found⟩)
    case kept => simp +contextual [a_extend, persists]
    case found =>
      rw [a_extend]
      exact iteInduction (persists _ c) fun _ => Classical.epsilon_spec solvable
  have compatible (i) : (a · i) ∈ M.CompatibleRows :=
    solved.mono fun σ h c => by simp [a_extend, h, mul_apply_eq_vecMul]
  exact ⟨fun i => ⟨_, compatible i⟩, solved⟩

variable (A) in
def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_mem]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, Submodule.smul_mem]

variable (M) in
def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)
deriving AddCommGroup, Module R

def point : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _

omit [Fintype ι] in
theorem surjective_point : Function.Surjective fun x : ι → M.CompatibleRows => point ∘ x :=
  (Submodule.mkQ_surjective _).comp_left

theorem point_eq_zero {w} : point w = 0 ↔ ∀ U : M.Obj Unit, (fun _ => w) ∈ tuplesInto U :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)

@[irreducible] def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (point.compLeft ι)

theorem mem_points {x} : point ∘ x ∈ points A ↔ ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A := by
  classical
  have null (z) (zero : point ∘ z = 0) : z ∈ tuplesInto A := by
    let axis (i : ι) := single i () (1 : R)
    let U (i) := M.infComap (M.nonempty Unit).some (axis i) A
    have on_axis (i) : ((axis i).onTuples _ fun _ => z i) ∈ tuplesInto A :=
      (point_eq_zero.1 (congrFun zero i) (U i)).mono
        (by simp +contextual [U, M.mem_infComap, Chain.eval_onTuples])
    have sum_eq : z = ∑ i, (axis i).onTuples _ fun _ => z i := by
      simp [axis, funext_iff, onTuples_apply, single_apply]
    exact sum_eq ▸ sum_mem fun i _ => on_axis i
  rw [points]
  exact SetLike.ext_iff.1 (Submodule.comap_map_eq_self null) x

theorem mem_hom_iff_mapsTo_points :
    t ∈ M.hom A B ↔ ∀ x ∈ points A, t.onTuples M.Carrier x ∈ points B := by
  classical
  simp only [surjective_point.forall, onTuples_comp, mem_points, Chain.eval_onTuples]
  refine ⟨fun ht x hx => hx.mono fun _ => M.mul_mem ht, fun maps => ?_⟩
  let Tests (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ (t * a ∈ M.hom σ.obj B → t ∈ M.hom A B)
  obtain ⟨x, tests⟩ : ∃ x, ∀ᶠ σ in generic, Tests σ (σ.eval x) := by
    refine exists_eventually_eval (.of_forall fun σ => ⟨?persists, ?solvable⟩)
    case persists => simp [Tests, ← Matrix.mul_assoc, Cover.onto]
    obtain ⟨S, a, ha, j, hj, aj, -⟩ := exists_cover_directSum A σ.obj
    exact ⟨S, a, ha, fun mem => by simpa [Matrix.mul_assoc, aj] using M.mul_mem mem hj⟩
  have image : ∀ᶠ σ in generic, t * σ.eval x ∈ M.hom σ.obj B :=
    maps x (tests.mono fun _ => And.left)
  obtain ⟨σ, ⟨-, test⟩, mem⟩ := (tests.and image).exists
  exact test mem

theorem mem_points_infComap {x} :
    x ∈ points (M.infComap A t B) ↔ x ∈ points A ∧ t.onTuples M.Carrier x ∈ points B := by
  obtain ⟨x, rfl⟩ := surjective_point x
  simp only [onTuples_comp, mem_points, Chain.eval_onTuples, M.mem_infComap, eventually_and]

theorem mem_points_mapSup {y} :
    y ∈ points (M.mapSup A t B) ↔
      ∃ x ∈ points A, ∃ z ∈ points B, t.onTuples M.Carrier x + z = y := by
  classical
  obtain ⟨left, right⟩ :=
    (mem_mapSup_self A t B).imp mem_hom_iff_mapsTo_points.1 mem_hom_iff_mapsTo_points.1
  refine ⟨fun hy => ?_, fun ⟨x, hx, z, hz, eq⟩ =>
    eq ▸ add_mem (left x hx) (by simpa using right z hz)⟩
  obtain ⟨y, rfl⟩ := surjective_point y
  let Splits (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ σ.eval y - t * a ∈ M.hom σ.obj B
  obtain ⟨x, splits⟩ : ∃ x, ∀ᶠ σ in generic, Splits σ (σ.eval x) := by
    apply exists_eventually_eval
    filter_upwards [eventually_all.2 fun k => (y k).2, mem_points.1 hy] with σ rows mem
    have compatible (c) : (σ.extend c).eval y = σ.eval y * c.map := funext (rows · c)
    simp only [Splits, compatible]
    exact ⟨by simp [← Matrix.mul_assoc, ← Matrix.sub_mul, Cover.onto], exists_cover_sub_mem mem⟩
  obtain ⟨hx, hz⟩ : point ∘ x ∈ points A ∧ point ∘ (y - t.onTuples _ x) ∈ points B := by
    simpa only [mem_points, map_sub, Chain.eval_onTuples, ← eventually_and]
  exact ⟨_, hx, _, hz, by simp [onTuples_comp]⟩

theorem points_eq_bot (h : ∀ (U : M.Obj Unit) t, t ∈ M.hom A U) : points A = ⊥ := by
  refine bot_unique (surjective_point.forall.2 fun x hx =>
    funext fun i => point_eq_zero.2 fun U => ?_)
  exact (mem_points.1 hx).mono fun σ mem => by
    simpa [selectionMatrix_mul] using! M.mul_mem (h U (selectionMatrix R fun _ => i)) mem

theorem points_eq_top (h : ∀ {μ} [Fintype μ] (X : M.Obj μ) s, s ∈ M.hom X A) : points A = ⊤ :=
  top_unique (surjective_point.forall.2 fun _ _ => mem_points.2 (.of_forall fun _ => h ..))

end ValuedModule
