import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.RegularFiltration

namespace ArthurParameters.Spectator.Order

open RamanujanBound Variety Function Module

noncomputable section

variable {k V V' U U' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [CommRing U] [Algebra k U] [CommRing U'] [Algebra k U']
  {r δ : ℕ} {𝒜 : FAlg k r}

variable (𝒜 V) in
structure FSheaf where
  F : ℤ → Submodule k V
  act : Action 𝒜 F
  finite (j : ℤ) : Module.Finite k (F j)
  good (j : ℕ) : act.mod.Good (j : ℤ)

namespace FSheaf

variable (M : FSheaf V 𝒜) (N : FSheaf V' 𝒜) {i j : ℤ}

def sheaf : Sheaf 𝒜.alg where
  mod := M.act.mod
  smul_mem := M.act.op_mem M.act
  finite j := have := M.finite j; .equiv (M.act.isRees.equiv j).symm
  good := M.good

def val : M.sheaf.mod →ₗ[k] V := M.act.val

theorem bijOn (j : ℤ) : Set.BijOn M.val (M.sheaf.mod.deg j) (M.F j) := M.act.bijOn j

theorem eq {x y} (hx : x ∈ M.sheaf.mod.deg j) (hy : y ∈ M.sheaf.mod.deg i) (h : M.val x = M.val y) (e : i = j := by omega) : x = y := M.act.ext j hx hy e h

theorem finrank_eq (j : ℤ) : finrank k (M.sheaf.mod.deg j) = finrank k (M.F j) := (M.act.isRees.equiv j).finrank_eq

theorem exists_map (f : V →ₗ[k] V') (d : ℤ) (h : ∀ j, ∀ x ∈ M.F j, f x ∈ N.F (j + d)) (e : ∀ a j, ∀ x ∈ M.F j, f (M.act.ρ a x) = N.act.ρ a (f x)) :
    ∃ u : M.sheaf.Map N.sheaf d, ∀ x, N.val (u x) = f (M.val x) := let ⟨u, a, b⟩ := M.act.exists_map N.act f d h e; ⟨⟨u, a⟩, b⟩

def point [Module.Finite k U] (f : 𝒜.A →ₐ[k] U) (one : f (𝒜.t 0) = 1) : FSheaf U 𝒜 :=
  let M : Action 𝒜 fun _ => (⊤ : Submodule k U) := ⟨(Algebra.lmul k U).comp f, fun _ _ _ _ => trivial⟩
  ⟨_, M, fun _ => inferInstance, fun _ =>
    have R : IsRees M.mod (fun _ => ⊤) fun i x => f (𝒜.t i) * x := M.isRees
    good_of_var 0 (fun _ _ m h z => R.eq_zero h (by simpa [one, z] using (R.smul 0 m).symm)) fun j _ n h =>
      let ⟨m, a, b⟩ := R.lift (j := j) (v := R.hom n) trivial; ⟨m, a, R.eq (var_smul 0 a) h (by simp [R.smul, one, b])⟩⟩

end FSheaf

variable (k r δ) in
structure Setup where
  (S N C : CommAlgCat.{0} k)
  FS : Filt k S
  FN : Filt k N
  FC : Filt k C
  π : S →ₐ[k] N
  φ : C →ₐ[k] N
  t : Fin (r + 1) → S
  t' : Fin (r + 1) → C
  mem (i) : t i ∈ FS 1
  mem' (i) : t' i ∈ FC 1
  zero : t' 0 = 1
  φ_t (i) : φ (t' i) = π (t i)
  π_mem (j) : ∀ f ∈ FS j, π f ∈ FN j
  φ_mem (j) : ∀ f ∈ FC j, φ f ∈ FN j
  surj : ∀ j ≥ δ, FN j ≤ FS.map π j
  finite (j) : Module.Finite k (FS j)
  reg : FS.Reg t δ
  reg' : FN.Reg (π ∘ t) δ
  fg : ∃ (M : (base k r).Mod) (_ : IsRees M FN.int fun i x => π (t i) * x), Module.Finite (base k r).A M

theorem finite_int {F : Filt k U} (h : ∀ j, Module.Finite k (F j)) : ∀ j, Module.Finite k (F.int j)
  | (j : ℕ) => h j
  | .negSucc _ => Module.Finite.bot ..

namespace Setup

variable (X : Setup k r δ)

theorem π_zero : X.π (X.t 0) = 1 := by rw [← X.φ_t, X.zero, map_one]

def matrices : Subalgebra k (Matrix (Fin 2) (Fin 2) X.S) where
  carrier := {x | X.π (x 1 0) = 0}
  mul_mem' := by simp +contextual [Matrix.mul_apply]
  add_mem' := by simp +contextual
  algebraMap_mem' := by simp [Matrix.algebraMap_matrix_apply]

@[simp] theorem π_lower (x : X.matrices) : X.π (x.1 1 0) = 0 := x.2

abbrev order : FAlg k r where
  A := X.matrices
  F j := ⟨⟨⟨{x | ∀ a b, x.1 a b ∈ X.FS.int j}, fun x y a b => add_mem (x a b) (y a b)⟩, fun _ _ => zero_mem _⟩, fun c _ x a b => Submodule.smul_mem _ c (x a b)⟩
  graded :=
  { one_mem a b := by rw [OneMemClass.coe_one, Matrix.one_apply]; split; exacts [X.FS.one 0, zero_mem _]
    mul_mem _ _ _ _ x y a b := by rw [MulMemClass.coe_mul, Matrix.mul_apply]; exact sum_mem fun c _ => SetLike.mul_mem_graded (x a c) (y c b) }
  t i := ⟨.diagonal fun _ => X.t i, map_zero X.π⟩
  mem i a b := by simp only [Matrix.diagonal_apply]; split; exacts [X.mem i, zero_mem _]
  comm i x := by ext; simp [mul_comm]

abbrev curve : FAlg k r := X.FC.toFAlg X.mem'

theorem reg_ker {F : Filt k U} {F' : Filt k U'} {t : Fin (r + 1) → U} {π : U →ₐ[k] U'} (h : F.Reg t δ) (h' : F'.Reg (π ∘ t) δ)
    (mem : ∀ j, ∀ f ∈ F j, π f ∈ F' j) (surj : ∀ j ≥ δ, F' j ≤ F.map π j) (a) :
    Reg (F.int · ⊓ (![⊤, RingHom.ker π] a).restrictScalars k) (t · * ·) δ := by
  fin_cases a
  · simpa using! h
  exact Reg.ker h h' π.toLinearMap (Filt.int_maps _ mem) (by simp) fun j l => by lift j to ℕ using (by omega); exact surj j (by omega)

theorem bounded {c : ℕ} (l : δ ≤ c) : Bounded X.order.alg c := by
  let R := X.order.isRees
  refine ⟨fun j l => eq_bot_iff.2 fun x h => R.eq_zero h (Subtype.ext (Matrix.ext fun a b => (X.FS.int_neg l).le (R.mem h a b))), fun j _ => ?_⟩
  refine (Reg.pi fun a : Fin 2 => Reg.pi fun b : Fin 2 => reg_ker X.reg X.reg' X.π_mem X.surj (a * (1 - b))).good
    ⟨X.matrices.val.toLinearMap ∘ₗ R.hom, fun j => ⟨fun x h a _ b _ => ⟨R.mem h a b, ?_⟩, fun x a y b e => R.eq a b (Subtype.ext e), fun x h => ?_⟩,
      fun i x => funext₂ fun a b => congr(($(R.smul i x)).1 a b).trans (Matrix.diagonal_mul ..)⟩ (by omega)
  · fin_cases a <;> fin_cases b
    exacts [trivial, trivial, (R.hom x).2, trivial]
  obtain ⟨m, a, e⟩ := R.lift (v := ⟨x, (h 1 trivial 0 trivial).2⟩) fun a b => (h a trivial b trivial).1
  exact ⟨m, a, congrArg Subtype.val e⟩

structure Piece (f : X.S →ₐ[k] U) (F : Filt k U) (I : Fin 2 → Ideal U) : Prop where
  mem (j) : ∀ x ∈ X.FS j, f x ∈ F j
  le : I 1 ≤ I 0
  ker (x) : X.π x = 0 → f x ∈ I 1
  finite (j) : Module.Finite k (F j)
  reg (a) : Reg (F.int · ⊓ (I a).restrictScalars k) (fun i x => f (X.t i) * x) δ

def mulVec (f : X.S →ₐ[k] U) : X.matrices →ₐ[k] Module.End k (Fin 2 → U) := .ofLinearMap
  (.mk₂ k (fun x v a => f (x.1 a 0) * v 0 + f (x.1 a 1) * v 1) (fun _ _ _ => by ext; simp; ring) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp; ring)
    fun _ _ _ => by ext; simp)
  (LinearMap.ext fun v => by ext a; fin_cases a <;> simp) fun x y => LinearMap.ext fun v => by ext; simp [Matrix.mul_apply]; ring

theorem mulVec_apply (f : X.S →ₐ[k] U) (x v a) : X.mulVec f x v a = f (x.1 a 0) * v 0 + f (x.1 a 1) * v 1 := rfl

namespace Piece

variable {X} {f : X.S →ₐ[k] U} {f' : X.S →ₐ[k] U'} {F : Filt k U} {F' : Filt k U'} {I : Fin 2 → Ideal U} {I' : Fin 2 → Ideal U'} (P : X.Piece f F I)
  (P' : X.Piece f' F' I') {j : ℕ}

def act : Action X.order fun j => .pi .univ fun a => F.int (j + δ) ⊓ (I a).restrictScalars k := ⟨X.mulVec f, fun {i x} h j v m a _ => by
  have this (b) : f (x.1 a b) * v b ∈ F.int (j + i + δ) := by
    rw [add_comm j, add_assoc]
    exact SetLike.mul_mem_graded (Filt.int_maps f.toLinearMap P.mem _ _ (h a b)) (m b trivial).1
  refine ⟨add_mem (this 0) (this 1), ?_⟩
  fin_cases a
  · exact (I 0).add_mem (Ideal.mul_mem_left _ _ (m 0 trivial).2) (Ideal.mul_mem_left _ _ (P.le (m 1 trivial).2))
  · exact (I 1).add_mem (Ideal.mul_mem_right _ _ (P.ker _ x.2)) (Ideal.mul_mem_left _ _ (m 1 trivial).2)⟩

def col : FSheaf (Fin 2 → U) X.order := ⟨_, P.act, fun j => ((Dim.pi (ι := Fin 2) ⟨finite_int P.finite (j + δ), le_rfl⟩).of_le (Submodule.pi_mono fun _ _ => inf_le_left)).1,
  fun j => (Reg.pi P.reg).twist.good ⟨P.act.val, P.act.bijOn, fun i m => (P.act.isRees.smul i m).trans
    (funext fun a => (X.mulVec_apply f _ (P.act.val m) a).trans (by fin_cases a <;> simp))⟩ (by omega)⟩

theorem val_mem {x} (h : x ∈ P.col.sheaf.mod.deg (j : ℤ)) (a) : P.col.val x a ∈ F (j + δ) ∧ P.col.val x a ∈ I a := (P.col.bijOn j).1 h a trivial

theorem lift {v : Fin 2 → U} (h : ∀ a, v a ∈ F (j + δ)) (h' : ∀ a, v a ∈ I a) : ∃ x ∈ P.col.sheaf.mod.deg (j : ℤ), P.col.val x = v :=
  (P.col.bijOn j).surjOn fun a _ => ⟨h a, h' a⟩

theorem finrank_le {b s} (h : Dim (F (b + δ)) s) (l : j ≤ b) : finrank k (P.col.sheaf.mod.deg (j : ℤ)) ≤ 2 * s :=
  (P.col.finrank_eq j).trans_le ((h.pi (ι := Fin 2)).of_le (W' := P.col.F j) fun _ m a t => F.mono (i := j + δ) (m a t).1 (by omega)).2

theorem exists_map (g : U →ₗ[k] U') (mul : ∀ x u, g (f x * u) = f' x * g u) (mem : ∀ j, ∀ u ∈ F j, g u ∈ F' j) (ideal : ∀ a, ∀ u ∈ I a, g u ∈ I' a) :
    ∃ u : P.col.sheaf.Map P'.col.sheaf 0, ∀ x a, P'.col.val (u x) a = g (P.col.val x a) :=
  (P.col.exists_map P'.col (g.compLeft _) 0 (fun j v h => (add_zero j).symm ▸ fun a t => ⟨Filt.int_maps g mem _ _ (h a t).1, ideal a _ (h a t).2⟩)
    fun x _ v _ => funext fun a => (map_add g ..).trans congr($(mul ..) + $(mul ..))).imp fun _ h x => congrFun (h x)

end Piece

variable (𝒜) in
structure Over where
  f : 𝒜.A →ₐ[k] X.N
  mem (j) : ∀ x ∈ 𝒜.F j, f x ∈ X.FN.int j
  coord (i) : f (𝒜.t i) = X.π (X.t i)

def corner : X.Over X.order := ⟨.ofLinearMap ⟨⟨fun x => X.π (x.1 0 0), by simp⟩, by simp⟩ (by simp) (by simp [Matrix.mul_apply, -Subtype.forall]),
  fun j _ h => Filt.int_maps X.π.toLinearMap X.π_mem j _ (h 0 0), fun _ => rfl⟩

def right : X.Over X.curve := ⟨X.φ, Filt.int_maps X.φ.toLinearMap X.φ_mem, X.φ_t⟩

namespace Over

variable {X} (P : X.Over 𝒜)

def act : Action 𝒜 fun j => X.FN.int (j + δ) :=
  ⟨(Algebra.lmul k _).comp P.f, fun h j _ m => by rw [add_comm j, add_assoc]; exact SetLike.mul_mem_graded (P.mem _ _ h) m⟩

@[simp] theorem ρ_apply (a x) : P.act.ρ a x = P.f a * x := rfl

def isRees : IsRees P.act.mod (fun j => X.FN.int (j + δ)) fun i x => X.π (X.t i) * x :=
  ⟨P.act.val, P.act.bijOn, fun i m => P.coord i ▸ P.act.isRees.smul i m⟩

def quot : FSheaf X.N 𝒜 := ⟨_, P.act, fun _ => finite_int (fun j => ((Dim.map ⟨X.finite (j + δ), le_rfl⟩ X.π.toLinearMap).of_le
  fun _ h => X.surj _ (by omega) (X.FN.mono h (by omega))).1) _, fun _ => (Reg.twist X.reg').good P.isRees (by omega)⟩

theorem comm (y) (a : 𝒜.alg.B) (x) : P.act.op X.right.act y (a • x) = a • P.act.op X.right.act y x := by
  refine X.curve.alg.mod.induction (fun (l : ℤ) y hy => ?_) (by simp +contextual) y
  refine 𝒜.alg.mod.induction (fun (i : ℤ) a ha => P.act.mod.induction (fun (j : ℤ) x hx => ?_) (by simp +contextual) x) (by simp +contextual [add_smul]) a
  exact P.act.ext _ (P.act.op_mem _ hy (P.act.op_mem P.act ha hx)) (P.act.op_mem P.act ha (P.act.op_mem _ hy hx)) (by omega) (by simp [X.right.ρ_apply, mul_left_comm])

def bisheaf : BimoduleSheaf 𝒜.alg X.curve.alg where
  toSheaf := P.quot.sheaf
  fg := by
    obtain ⟨M, R, _⟩ := X.fg
    obtain ⟨u, b⟩ := IsRees.exists_iso (M := M.twist (δ : ℤ)) ⟨R.hom, fun j => R.bijOn (j + δ), R.smul⟩ P.isRees
    exact .of_surjective u.hom b.2
  right :=
  { toFun y := ⟨(P.act.op X.right.act y).toAddHom, P.comm y⟩
    map_one' := by simp only [map_one]; rfl
    map_mul' a b := by simp only [map_mul]; rfl
    map_zero' := by simp only [map_zero]; rfl
    map_add' a b := by simp only [map_add]; rfl }
  right_algebraMap a := show ∀ m : P.act.mod, P.act.op X.right.act (algebraMap _ _ a) m = a • m by
    induction a using var_induction with
    | const c => simp [← IsScalarTower.algebraMap_apply]
    | add _ _ a b => simp [add_smul, a, b]
    | mul _ i a =>
      refine P.act.mod.induction (fun (j : ℤ) m h => ?_) (by simp +contextual [-map_mul])
      rw [map_mul, map_mul, Module.End.mul_apply, a, mul_smul]
      congr 1
      refine P.act.ext _ (P.act.op_mem _ (X.curve.coord_mem i) h) (var_smul i h) (by omega) (.trans ?_ (P.isRees.smul i m).symm)
      exact (P.act.val_op ..).trans congr($((congrArg X.φ (X.curve.val_coord i)).trans (X.φ_t i)) * P.act.val m)
  right_mem := P.act.op_mem X.right.act

end Over

end Setup

end

end ArthurParameters.Spectator.Order
