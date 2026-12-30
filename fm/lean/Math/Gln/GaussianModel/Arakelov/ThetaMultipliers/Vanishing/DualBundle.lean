import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ModuleCohomology

noncomputable section
namespace Arakelov.Theta.Core
open Finset GaussianVarieties.Jets MulOpposite Filter Arakelov.Theta.Core.Right
open Fintype (card)

variable {A B σ ι κ μ I L M M' : Type} [Ring A] [Ring B] [Fintype σ] [LinearOrder σ] [AddCommGroup L] [AddCommGroup M] [AddCommGroup M']
  {s : Scale A σ} {c k : ℕ} {a b e g : ℤ}

structure Both (s : Scale A σ) (M : Type) [AddCommGroup M] extends Right s M where
  left : A →+* Module.End ℤ M
  left_mem : ∀ {a b f v}, f ∈ s.deg (b - a) → v ∈ deg a → left f v ∈ deg b
  comm (f t v) : left f (act t v) = act t (left f v)
  left_axis (j) : left (s.axis j) = act (op (s.axis j))

namespace Both

def ofRing (ψ : A →+* B) (central : ∀ j f, Commute (ψ (s.axis j)) f) (D : ℤ → AddSubgroup B)
    (mem : ∀ {a b f v}, f ∈ s.deg (b - a) → v ∈ D a → ψ f * v ∈ D b ∧ v * ψ f ∈ D b) : Both s B where
  act := (Module.toModuleEnd ℤ B).comp ψ.op
  deg a := (D a).toIntSubmodule
  mem h k := (mem h k).2
  left := (Module.toModuleEnd ℤ B).comp ψ
  left_mem h k := (mem h k).1
  comm _ _ _ := (mul_assoc ..).symm
  left_axis j := LinearMap.ext (central j)

variable (N : Both s M) {N₁ : Both s L} {N₃ : Both s M'}

structure Hom (N : Both s M) (N' : Both s M') (f : M →ₗ[ℤ] M') : Prop extends right : N.toRight.Hom N'.toRight f where
  left (t v) : f (N.left t v) = N'.left t (f v)

variable {N} in
def Hom.ker {f} (h : N.Hom N₃ f) : Both s M :=
  ⟨h.right.ker, N.left, fun p ⟨q, (z : _ = _)⟩ => ⟨N.left_mem p q, by simp [h.left, z]⟩, N.comm, N.left_axis⟩

variable (I M) in
def every : Module.End ℤ M →+* Module.End ℤ (I →₀ M) where
  toFun := Finsupp.mapRange.linearMap
  map_one' := Finsupp.mapRange.linearMap_id
  map_mul' := Finsupp.mapRange.linearMap_comp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem every_apply (f v i) : every I M f v i = f (v i) := rfl

variable (I) in
def sum : Both s (I →₀ M) where
  act := (every I M).comp N.act
  deg g := ((N.pi I 0).deg g).comap Finsupp.lcoeFun
  mem h k := (N.pi I 0).mem h k
  left := (every I M).comp N.left
  left_mem h k i t := N.left_mem (by simpa) (k i t)
  comm _ _ _ := Finsupp.ext fun _ => N.comm ..
  left_axis j := congrArg (every I M) (N.left_axis j)

@[simp] theorem mem_sum {v} : v ∈ (N.sum I).deg g ↔ ∀ i, v i ∈ N.deg g := by simp [sum]

theorem hom_single (i : I) : N.Hom (N.sum I) (Finsupp.lsingle i) :=
  ⟨⟨fun h => (N.mem_sum).2 fun j => by obtain rfl | n := eq_or_ne i j <;> simp [*], by simp [sum, every]⟩, by simp [sum, every]⟩

theorem hom_apply (i : I) : (N.sum I).Hom N (Finsupp.lapply i) := ⟨⟨(N.mem_sum.1 · i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem total (v : I →₀ M) : ∀ᶠ t in atTop, ∑ i ∈ t, Finsupp.single i (v i) = v :=
  (eventually_ge_atTop v.support).mono fun _ h => (Finsupp.sum_of_support_subset v h _ (by simp)).symm.trans v.sum_single

theorem reg_sum (h : Reg N.axial b) : Reg (N.sum I).axial b :=
  fun g l => (Right.sound_iff _).2 (((Right.sound_iff _).1 (h g l)).sum (N.hom_single · |>.right) (N.hom_apply · |>.right) total)

variable [Fintype κ] [Fintype μ] {m : Matrix ι κ A} {n : Matrix κ μ A}

def col (m : Matrix ι κ A) : (κ → M) →ₗ[ℤ] ι → M := .pi fun i => ∑ j, N.left (m i j) ∘ₗ .proj j

theorem col_apply (v i) : N.col m v i = ∑ j, N.left (m i j) (v j) := by simp [col]

theorem col_col (v) : N.col m (N.col n v) = N.col (m * n) v := by ext; simpa [col_apply, Matrix.mul_apply] using sum_comm

@[simp] theorem col_zero (v) : N.col (0 : Matrix ι κ A) v = 0 := by ext; simp [col_apply]

theorem col_add (m n : Matrix ι κ A) (v) : N.col (m + n) v = N.col m v + N.col n v := by ext; simp [col_apply, sum_add_distrib]

theorem col_pow [DecidableEq κ] (j v) : N.col (s.pow κ j c) v = ((N.axial.pi κ e).axis j ^ c) v := by
  ext i; rw [pi_pow, col_apply, Fintype.sum_eq_single i] <;> simp +contextual [Scale.pow, N.left_axis, Matrix.diagonal_apply_ne']

theorem hom_col (h : s.Maps a b m) : (N.pi κ (-b)).Hom (N.pi ι (-a)) (N.col m) :=
  ⟨fun k i _ => N.col_apply (m := m) _ i ▸ sum_mem fun j _ => N.left_mem ((h.cast : s.Maps (_ + -b) (_ + -a) m) i j) (k j trivial), fun _ _ => by ext; simp [col_apply, N.comm]⟩

variable {N} in
theorem Hom.col {f} (h : N.Hom N₃ f) (v i) : f (N.col m v i) = N₃.col m (f <| v ·) i := by simp [col_apply, h.left]

variable {tw : ℕ → ℤ} (K : Cx s tw)

def dual (p : ℕ) := (N.hom_col (K.maps p)).ker

theorem mem_dual {p v} : v ∈ (N.dual K p).deg g ↔ (∀ i, v i ∈ N.deg (g + -tw p)) ∧ N.col (K.d p) v = 0 := by simp [dual]

variable {N} in
theorem Hom.dual {f} (h : N.Hom N₃ f) (p) : (N.dual K p).Hom (N₃.dual K p) (f.compLeft _) :=
  ⟨fun {_ v} ⟨m, (e : _ = _)⟩ => ⟨fun i t => h.mem (m i t), funext fun i => (h.col v i).symm.trans (by simp [e])⟩, fun _ _ => funext fun _ => h.comm ..⟩

variable (c) in
structure _root_.Arakelov.Theta.Core.Resolves (n : ℕ) : Prop where
  pos : 0 < c
  splits : Local c K
  le (p) : tw p ≤ 0
  finite : ∀ p ≥ n, IsEmpty (K.V p)

variable {N K} {n : ℕ} (R : Resolves c K n)
include R

theorem onto_dual {p} (h : Reg (N.dual K (p + 1)).axial b) (l : b + card σ * c ≤ g) :
    (N.dual K (p + 1)).deg g ≤ ((N.pi _ (-tw p)).deg g).map (N.col (K.d p)) := fun v k => by
  obtain ⟨y, m, rfl⟩ := h.generate k R.pos l
  refine sum_mem fun j _ => ?_
  obtain ⟨u, v, q, -, e⟩ := (R.splits p).out j
  refine ⟨N.col u (y j), (N.hom_col q).mem fun i t => by convert (m j).1 i t using 2; ring, .trans ?_ (N.col_pow (e := -tw (p + 1)) j _)⟩
  rw [← e, col_add, ← col_col, ← col_col, (m j).2, map_zero, add_zero]

theorem reg_dual (h : Reg N.axial b) (k : ℕ) : ∀ p, n ≤ p + k → Reg (N.dual K p).axial (b + k * (card σ * c)) := by
  induction k with
  | zero => exact fun p l _ _ _ _ _ => have := R.finite p l; ⟨0, fun _ => zero_mem _, Subsingleton.elim ..⟩
  | succ k ih =>
    intro p l
    have o := (N.hom_col (K.maps p)).axial
    have u : (N.pi _ (-tw p)).axial.Hom (N.dual K (p + 1)).axial 0 (N.col (K.d p)) := ⟨fun m => ⟨o.mem m, by simp [col_col, K.d_d]⟩, o.comm⟩
    have v := ih (p + 1) (by omega)
    have := R.le p
    have : 0 ≤ (card σ * c : ℤ) := by positivity
    intro g w
    exact (sound_three u).2.1 (h.pi (b := g) (by nlinarith) g le_rfl) ((reg_image u fun _ _ => onto_dual R v (by grind)).2 (v.mono (by grind)) g le_rfl)

theorem short_dual {i p} (h : Short b N.toRight N₁.toRight N₃.toRight i p) (hi : N₁.Hom N i) (hp : N.Hom N₃ p) (reg : Reg N₁.axial b) :
    Short (b + (n + 1) * (card σ * c)) (N.dual K 0) (N₁.dual K 0) (N₃.dual K 0) (i.compLeft _) (p.compLeft _) := by
  have : 0 ≤ ((n + 1) * (card σ * c) : ℤ) := by positivity
  have lift (q g) (l : b ≤ g) (v) (m : v ∈ (N.dual K q).deg g) (z : ∀ j, p (v j) = 0) : v ∈ ((N₁.dual K q).deg g).map (i.compLeft _) := by
    have := R.le q; have := R.le (q + 1)
    choose w u e using fun j => h.exact _ (by omega) ⟨m.1 j trivial, z j⟩
    have u : w ∈ (N₁.pi _ (-tw q)).deg g := fun j _ => u j
    exact ⟨w, ⟨u, funext fun j => h.inj _ (by omega) _ ((N₁.hom_col (K.maps q)).mem u j trivial) (by rw [hi.col, funext e, m.2]; rfl)⟩, funext e⟩
  have := R.le 0
  refine ⟨hi.dual K 0, hp.dual K 0, fun g _ v m z => funext fun j => h.inj _ (by omega) _ (m.1 j trivial) (congrFun z j),
    fun g v m => funext fun j => h.zero _ _ (m.1 j trivial), fun g _ v m => lift 0 g (by omega) v m.1 (congrFun m.2), fun g l v m => ?_⟩
  choose y u e using fun j => h.onto _ (by omega) (m.1 j trivial)
  have u : y ∈ (N.pi _ (-tw 0)).deg g := fun j _ => u j
  obtain ⟨w, mw, ew⟩ := lift 1 g (by omega) (N.col (K.d 0) y) ⟨(N.hom_col (K.maps 0)).mem u, by simp [col_col, K.d_d]⟩ fun j => by rw [hp.col, funext e, m.2]; rfl
  obtain ⟨x, mx, rfl⟩ := onto_dual R (p := 0) (reg_dual R reg n 1 (by omega)) (by grind) mw
  refine ⟨y - (i <| x ·), ⟨sub_mem u fun j t => hi.mem (mx j t), funext fun j => ?_⟩, funext fun j => by simp [e, h.zero _ _ (mx j trivial)]⟩
  simpa [← hi.col, sub_eq_zero] using (congrFun ew j).symm

omit R in
theorem fine_sum {c} {T : Ray s c} (h : (N.dual K 0).Fine k b T) : ((N.sum I).dual K 0).Fine k b T := by
  have this {ι κ μ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ A} {n : Matrix κ μ A} {a b} (h : (N.dual K 0).Exact m n a b) :=
    h.sum (N.hom_single (I := I) · |>.dual K 0) (N.hom_apply · |>.dual K 0) fun v => (eventually_all.2 (total <| v ·)).mono fun t e => funext fun j => by simpa using e j
  exact ⟨fun g l => (Right.sound_iff _).2 (this ((Right.sound_iff _).1 (h.reg g l))), fun q p g l => this (h.exact q p g l)⟩

end Both
end Arakelov.Theta.Core
