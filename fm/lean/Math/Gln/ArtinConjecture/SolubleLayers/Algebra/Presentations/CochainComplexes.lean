import Mathlib
noncomputable section
namespace ArtinSoluble
open Function

structure Cx (R : Type) [Ring R] where
  X : ℕ → Type
  [grp : ∀ n, AddCommGroup (X n)]
  [mod : ∀ n, Module R (X n)]
  d : ∀ n, X n →ₗ[R] X (n + 1)
  dd : ∀ n x, d (n + 1) (d n x) = 0
attribute [instance] Cx.grp Cx.mod

namespace Cx
variable {R : Type} [Ring R] (C : Cx R) {n : ℕ}

def B : ∀ n, Submodule R (C.X n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (C.d n)

@[simp] theorem mem_B_zero {x : C.X 0} : x ∈ C.B 0 ↔ x = 0 := Iff.rfl
@[simp] theorem mem_B_succ {x : C.X (n + 1)} : x ∈ C.B (n + 1) ↔ ∃ y, C.d n y = x := Iff.rfl

theorem d_of_mem_B {x : C.X n} (h : x ∈ C.B n) : C.d n x = 0 := by
  cases n with
  | zero => rw [C.mem_B_zero.1 h, map_zero]
  | succ n => obtain ⟨y, rfl⟩ := h; exact C.dd n y

def H (n : ℕ) : Type := LinearMap.ker (C.d n) ⧸ (C.B n).comap (LinearMap.ker (C.d n)).subtype
instance : AddCommGroup (C.H n) := Submodule.Quotient.addCommGroup _
instance : Module R (C.H n) := Submodule.Quotient.module _

def mkH (n : ℕ) : LinearMap.ker (C.d n) →ₗ[R] C.H n := Submodule.mkQ _
def cls (x : C.X n) (hx : C.d n x = 0) : C.H n := C.mkH n ⟨x, hx⟩

theorem cls_surj (c : C.H n) : ∃ x hx, C.cls x hx = c := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c; exact ⟨x.1, x.2, rfl⟩
theorem cls_eq_zero {x : C.X n} {hx} : C.cls x hx = 0 ↔ x ∈ C.B n := Submodule.Quotient.mk_eq_zero _
theorem cls_eq_cls {x y : C.X n} {hx hy} : C.cls x hx = C.cls y hy ↔ x - y ∈ C.B n :=
  Submodule.Quotient.eq _
theorem cls_congr {x y : C.X n} {hx hy} (h : x = y) : C.cls x hx = C.cls y hy := by subst h; rfl
theorem cls_add {x y : C.X n} (hx hy) : C.cls x hx + C.cls y hy = C.cls (x + y) (by simp [hx, hy]) := rfl
theorem cls_sub {x y : C.X n} (hx hy) : C.cls x hx - C.cls y hy = C.cls (x - y) (by simp [hx, hy]) := rfl
theorem cls_neg {x : C.X n} (hx) : -C.cls x hx = C.cls (-x) (by simp [hx]) := rfl
theorem cls_smul (r : R) {x : C.X n} (hx) : r • C.cls x hx = C.cls (r • x) (by simp [hx]) := rfl
@[simp] theorem cls_zero (h) : C.cls (0 : C.X n) h = 0 := rfl

def desc {N : Type} [AddCommGroup N] [Module R N] (φ : LinearMap.ker (C.d n) →ₗ[R] N)
    (h : ∀ x, x.1 ∈ C.B n → φ x = 0) : C.H n →ₗ[R] N := Submodule.liftQ _ φ h
@[simp] theorem desc_cls {N : Type} [AddCommGroup N] [Module R N] (φ : LinearMap.ker (C.d n) →ₗ[R] N)
    (h x hx) : C.desc φ h (C.cls x hx) = φ ⟨x, hx⟩ := rfl

structure Hom (C D : Cx R) where
  f : ∀ n, C.X n →ₗ[R] D.X n
  comm : ∀ n x, D.d n (f n x) = f (n + 1) (C.d n x)

variable {C} {D E C' D' E' : Cx R}

@[ext] theorem Hom.ext {φ ψ : Hom C D} (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  cases φ; cases ψ; congr; ext n x; exact h n x

def Hom.id (C : Cx R) : Hom C C := ⟨fun _ => .id, fun _ _ => rfl⟩
def Hom.comp (ψ : Hom D E) (φ : Hom C D) : Hom C E :=
  ⟨fun n => ψ.f n ∘ₗ φ.f n, fun n x => by simp [ψ.comm, φ.comm]⟩
@[simp] theorem Hom.comp_f (ψ : Hom D E) (φ : Hom C D) (x) : (ψ.comp φ).f n x = ψ.f n (φ.f n x) := rfl

theorem Hom.mem_B (φ : Hom C D) {x : C.X n} (h : x ∈ C.B n) : φ.f n x ∈ D.B n := by
  cases n with
  | zero => simp [C.mem_B_zero.1 h]
  | succ n => obtain ⟨y, rfl⟩ := h; exact ⟨_, φ.comm n y⟩

theorem Hom.closed (φ : Hom C D) {x : C.X n} (h : C.d n x = 0) : D.d n (φ.f n x) = 0 := by
  rw [φ.comm, h, map_zero]

theorem Hom.lift_B (φ : Hom C D) (hφ : ∀ n, Surjective (φ.f n)) {y : D.X n} (h : y ∈ D.B n) :
    ∃ x ∈ C.B n, φ.f n x = y := by
  cases n with
  | zero => exact ⟨0, zero_mem _, by simp [D.mem_B_zero.1 h]⟩
  | succ n =>
    obtain ⟨y, rfl⟩ := h; obtain ⟨x, rfl⟩ := hφ n y
    exact ⟨_, ⟨x, rfl⟩, (φ.comm n x).symm⟩

def Hom.H (φ : Hom C D) (n : ℕ) : C.H n →ₗ[R] D.H n :=
  C.desc (D.mkH n ∘ₗ (φ.f n).restrict fun _ h => φ.closed h) fun _ h => D.cls_eq_zero.2 (φ.mem_B h)

@[simp] theorem Hom.H_cls (φ : Hom C D) (x : C.X n) (hx) :
    φ.H n (C.cls x hx) = D.cls (φ.f n x) (φ.closed hx) := rfl

theorem H_tri {φ : Hom C D} {ψ : Hom D E} {χ : Hom C E} (h : ∀ x, ψ.f n (φ.f n x) = χ.f n x) (c) :
    ψ.H n (φ.H n c) = χ.H n c := by
  obtain ⟨x, hx, rfl⟩ := C.cls_surj c; exact E.cls_congr (h x)
theorem Hom.H_comp (ψ : Hom D E) (φ : Hom C D) (c) : (ψ.comp φ).H n c = ψ.H n (φ.H n c) :=
  (H_tri (fun _ => rfl) c).symm
theorem H_sq {φ : Hom C D} {ψ : Hom D E} {φ' : Hom C D'} {ψ' : Hom D' E}
    (h : ∀ x, ψ.f n (φ.f n x) = ψ'.f n (φ'.f n x)) (c) : ψ.H n (φ.H n c) = ψ'.H n (φ'.H n c) := by
  obtain ⟨x, hx, rfl⟩ := C.cls_surj c; exact E.cls_congr (h x)
theorem H_id {φ : Hom C C} (h : ∀ x, φ.f n x = x) (c) : φ.H n c = c := by
  obtain ⟨x, hx, rfl⟩ := C.cls_surj c; exact C.cls_congr (h x)

def Hom.IsIso (φ : Hom C D) : Prop := ∀ n, Bijective (φ.f n)

def Hom.IsIso.inv {φ : Hom C D} (h : φ.IsIso) : Hom D C where
  f n := (LinearEquiv.ofBijective _ (h n)).symm
  comm n x := (h (n + 1)).1 (by rw [← φ.comm]; simp)
@[simp] theorem Hom.IsIso.f_inv {φ : Hom C D} (h : φ.IsIso) (x) : φ.f n (h.inv.f n x) = x :=
  (LinearEquiv.ofBijective _ (h n)).apply_symm_apply x
@[simp] theorem Hom.IsIso.inv_f {φ : Hom C D} (h : φ.IsIso) (x) : h.inv.f n (φ.f n x) = x :=
  (LinearEquiv.ofBijective _ (h n)).symm_apply_apply x

theorem Hom.IsIso.H {φ : Hom C D} (h : φ.IsIso) (n : ℕ) : Bijective (φ.H n) :=
  bijective_iff_has_inverse.2 ⟨h.inv.H n, fun c => by rw [← Hom.H_comp]; exact H_id h.inv_f c,
    fun c => by rw [← Hom.H_comp]; exact H_id h.f_inv c⟩

structure ShortExactComplexes (i : Hom C D) (q : Hom D E) : Prop where
  inj : ∀ n, Injective (i.f n)
  exact : ∀ n, Exact (i.f n) (q.f n)
  surj : ∀ n, Surjective (q.f n)

namespace ShortExactComplexes
variable {i : Hom C D} {q : Hom D E} (h : ShortExactComplexes i q)
include h

theorem closed {a : C.X (n + 1)} {b : D.X n} (e : i.f _ a = D.d n b) : C.d _ a = 0 :=
  h.inj _ (by rw [← i.comm, e, D.dd, map_zero])

theorem lift {x : E.X n} (hx : E.d n x = 0) : ∃ b a, q.f n b = x ∧ i.f _ a = D.d n b := by
  obtain ⟨b, rfl⟩ := h.surj n x
  obtain ⟨a, ha⟩ := (h.exact _ (D.d n b)).1 (by rw [← q.comm, hx])
  exact ⟨b, a, rfl, ha⟩

theorem exists_δ (n : ℕ) : ∃ δ : E.H n →ₗ[R] C.H (n + 1), ∀ x hx b a (_ : q.f n b = x)
    (e : i.f _ a = D.d n b), δ (E.cls x hx) = C.cls a (h.closed e) := by
  have key : ∀ c : E.H n, ∃ t, ∀ x hx b a (_ : q.f n b = x) (e : i.f _ a = D.d n b),
      E.cls x hx = c → t = C.cls a (h.closed e) := by
    intro c
    obtain ⟨x, hx, rfl⟩ := E.cls_surj c
    obtain ⟨b, a, hb, e⟩ := h.lift hx
    refine ⟨C.cls a (h.closed e), fun x' hx' b' a' hb' e' hc => C.cls_eq_cls.2 ?_⟩
    obtain ⟨y, hy, ey⟩ := q.lift_B h.surj (E.cls_eq_cls.1 hc.symm)
    obtain ⟨z, hz⟩ := (h.exact _ (b - b' - y)).1 (by simp [hb, hb', ey])
    exact ⟨z, h.inj _ (by rw [← i.comm, hz]; simp [e, e', D.d_of_mem_B hy])⟩
  choose t ht using key
  replace ht := fun x hx b a hb e => ht _ x hx b a hb e rfl
  refine ⟨⟨⟨t, fun c c' => ?_⟩, fun r c => ?_⟩, ht⟩
  · obtain ⟨x, hx, rfl⟩ := E.cls_surj c; obtain ⟨b, a, hb, e⟩ := h.lift hx
    obtain ⟨x', hx', rfl⟩ := E.cls_surj c'; obtain ⟨b', a', hb', e'⟩ := h.lift hx'
    rw [ht x hx b a hb e, ht x' hx' b' a' hb' e', cls_add, cls_add]
    exact ht _ _ (b + b') _ (by simp [hb, hb']) (by simp [e, e'])
  · obtain ⟨x, hx, rfl⟩ := E.cls_surj c; obtain ⟨b, a, hb, e⟩ := h.lift hx
    show t _ = r • t _
    rw [ht x hx b a hb e, cls_smul, cls_smul]
    exact ht _ _ (r • b) _ (by simp [hb]) (by simp [e])

def δ (n : ℕ) : E.H n →ₗ[R] C.H (n + 1) := (h.exists_δ n).choose

theorem δ_cls {x : E.X n} {hx} {b a} (hb : q.f n b = x) (e : i.f _ a = D.d n b) :
    h.δ n (E.cls x hx) = C.cls a (h.closed e) := (h.exists_δ n).choose_spec x hx b a hb e

theorem inj₀ : Injective (i.H 0) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := C.cls_surj c
  exact C.cls_eq_zero.2 (C.mem_B_zero.2 (h.inj 0 (by simpa [cls_eq_zero] using hc)))

theorem exact₁ (n : ℕ) : Exact (i.H n) (q.H n) := by
  intro c
  constructor
  · obtain ⟨b, hb, rfl⟩ := D.cls_surj c
    intro hc
    rw [Hom.H_cls] at hc
    obtain ⟨y, hy, ey⟩ := q.lift_B h.surj (E.cls_eq_zero.1 hc)
    obtain ⟨z, hz⟩ := (h.exact _ (b - y)).1 (by simp [ey])
    refine ⟨C.cls z (h.inj _ (by rw [← i.comm, hz]; simp [hb, D.d_of_mem_B hy])), ?_⟩
    simpa [cls_eq_cls, hz] using hy
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ha, rfl⟩ := C.cls_surj c
    simp [(h.exact n).apply_apply_eq_zero]

theorem exact₂ (n : ℕ) : Exact (q.H n) (h.δ n) := by
  intro c
  constructor
  · obtain ⟨x, hx, rfl⟩ := E.cls_surj c; obtain ⟨b, a, hb, e⟩ := h.lift hx
    rw [h.δ_cls hb e, cls_eq_zero]
    rintro ⟨z, rfl⟩
    refine ⟨D.cls (b - i.f n z) (by simp [i.comm, e]), ?_⟩
    simp [(h.exact n).apply_apply_eq_zero, hb]
  · rintro ⟨c, rfl⟩
    obtain ⟨b, hb, rfl⟩ := D.cls_surj c
    rw [Hom.H_cls, h.δ_cls (a := 0) rfl (by simp [hb])]; rfl

theorem exact₃ (n : ℕ) : Exact (h.δ n) (i.H (n + 1)) := by
  intro c
  constructor
  · obtain ⟨a, ha, rfl⟩ := C.cls_surj c
    rw [Hom.H_cls, cls_eq_zero]
    rintro ⟨b, hb⟩
    exact ⟨E.cls (q.f n b) (by rw [q.comm, hb, (h.exact _).apply_apply_eq_zero]), h.δ_cls rfl hb.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx, rfl⟩ := E.cls_surj c; obtain ⟨b, a, hb, e⟩ := h.lift hx
    rw [h.δ_cls hb e, Hom.H_cls, cls_eq_zero]; exact ⟨b, e.symm⟩

theorem δ_natural {i' : Hom C' D'} {q' : Hom D' E'} (h' : ShortExactComplexes i' q') (α : Hom C C') (β : Hom D D')
    (γ : Hom E E') (hi : ∀ n x, i'.f n (α.f n x) = β.f n (i.f n x))
    (hq : ∀ n x, q'.f n (β.f n x) = γ.f n (q.f n x)) (c : E.H n) :
    h'.δ n (γ.H n c) = α.H (n + 1) (h.δ n c) := by
  obtain ⟨x, hx, rfl⟩ := E.cls_surj c; obtain ⟨b, a, hb, e⟩ := h.lift hx
  rw [h.δ_cls hb e, Hom.H_cls, Hom.H_cls]
  exact h'.δ_cls (b := β.f n b) (by rw [hq, hb]) (by rw [hi, e, β.comm])

end ShortExactComplexes

variable {ι : Type} (F : ι → Cx R)

abbrev pi : Cx R where
  X n := ∀ j, (F j).X n
  d n := LinearMap.pi fun j => (F j).d n ∘ₗ LinearMap.proj j
  dd n x := funext fun j => (F j).dd n (x j)

def proj (j : ι) : Hom (pi F) (F j) := ⟨fun _ => LinearMap.proj j, fun _ _ => rfl⟩

variable {F} in
def Hom.pi (φ : ∀ j, Hom C (F j)) : Hom C (Cx.pi F) :=
  ⟨fun n => LinearMap.pi fun j => (φ j).f n, fun n x => funext fun j => (φ j).comm n x⟩

theorem mem_B_pi {x : (pi F).X n} : x ∈ (pi F).B n ↔ ∀ j, x j ∈ (F j).B n := by
  refine ⟨fun h j => (proj F j).mem_B h, fun h => ?_⟩
  cases n with
  | zero => exact funext h
  | succ n => choose y hy using h; exact ⟨y, funext hy⟩

def piH (n : ℕ) : (pi F).H n ≃ₗ[R] ∀ j, (F j).H n :=
  .ofBijective (LinearMap.pi fun j => (proj F j).H n) (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := cls_surj _ c
      exact (cls_eq_zero _).2 ((mem_B_pi F).2 fun j => (F j).cls_eq_zero.1 (congrFun hc j))
    · choose x hx e using fun j => (F j).cls_surj (c j)
      exact ⟨(pi F).cls x (funext hx), funext e⟩)

theorem piCohomology_apply (c) (j) : piH F n c j = (proj F j).H n c := rfl
@[simp] theorem piCohomology_pi (φ : ∀ j, Hom C (F j)) (c) (j) : piH F n ((Hom.pi φ).H n c) j = (φ j).H n c :=
  H_tri (ψ := proj F j) (fun _ => rfl) c

end Cx
end ArtinSoluble
