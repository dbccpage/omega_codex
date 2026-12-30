import Gln.GaussianModel.Arakelov.MatrixModules.MatrixReindexing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Legs
open Maass (Scale)
open GaussianFoundations (Site)

namespace Graded
variable {G G' A A' Λ ι κ μ : Type} [AddCommGroup G] [AddCommGroup G'] [Ring A] [Ring A'] [Ring Λ] {𝒜 : Graded G A} {𝒜' : Graded G' A'} {a b c : G}

variable (𝒜) in
def Maps (a b : G) (f : Matrix ι κ A) : Prop := ∀ j k, f j k ∈ 𝒜.deg (b - a)

variable {f f' : Matrix ι κ A} {g : Matrix κ μ A}
theorem Maps.mul [Fintype κ] (h : 𝒜.Maps a b f) (k : 𝒜.Maps b c g) : 𝒜.Maps a c (f * g) := fun _ _ => sum_mem fun _ _ => mul_mem (h ..) (k ..)
theorem Maps.add (h : 𝒜.Maps a b f) (k : 𝒜.Maps a b f') : 𝒜.Maps a b (f + f') := fun _ _ => add_mem (h ..) (k ..)
theorem Maps.neg (h : 𝒜.Maps a b f) : 𝒜.Maps a b (-f) := fun _ _ => neg_mem (h ..)
theorem Maps.sub (h : 𝒜.Maps a b f) (k : 𝒜.Maps a b f') : 𝒜.Maps a b (f - f') := fun _ _ => sub_mem (h ..) (k ..)
theorem Maps.zero : 𝒜.Maps a b (0 : Matrix ι κ A) := fun _ _ => zero_mem _
theorem Maps.cast {a' b'} (h : 𝒜.Maps a b f) (e : b - a = b' - a' := by degrees) : 𝒜.Maps a' b' f := fun _ _ => e ▸ h ..

namespace Mod
variable (T : 𝒜.Mod Λ) {S : 𝒜.Mod Λ} [Fintype ι]

@[simp] theorem act_zero' (m) : T.act a b 0 m = 0 := by simpa using T.act_add (a := a) (b := b) (zero_mem _) (zero_mem _) m

theorem act_finsum {s : Finset κ} {f : κ → A} (h : ∀ j ∈ s, f j ∈ 𝒜.deg (b - a)) (m) : T.act a b (∑ j ∈ s, f j) m = ∑ j ∈ s, T.act a b (f j) m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n k => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, T.act_add h.1 (sum_mem h.2), k h.2]

def mat (a b : G) (f : Matrix ι κ A) : (ι → T a) →ₗ[Λ] κ → T b := .pi fun k => ∑ j, T.act a b (f j k) ∘ₗ .proj j

theorem mat_apply (m k) : T.mat a b f m k = ∑ j, T.act a b (f j k) (m j) := by simp [mat]
@[simp] theorem mat_zero : T.mat a b (0 : Matrix ι κ A) = 0 := LinearMap.ext fun _ => funext (by simp [mat_apply])
@[simp] theorem mat_one [DecidableEq ι] (m) : T.mat a a (1 : Matrix ι ι A) m = m :=
  funext fun k => by rw [mat_apply, Fintype.sum_eq_single k] <;> simp +contextual

theorem mat_add (h : 𝒜.Maps a b f) (k : 𝒜.Maps a b f') (m) : T.mat a b (f + f') m = T.mat a b f m + T.mat a b f' m :=
  funext fun _ => by simp [mat_apply, T.act_add (h ..) (k ..), Finset.sum_add_distrib]

theorem mat_mat [Fintype κ] (h : 𝒜.Maps a b f) (k : 𝒜.Maps b c g) (m) : T.mat b c g (T.mat a b f m) = T.mat a c (f * g) m := funext fun n => by
  simp only [mat_apply, map_sum, T.act_act (h ..) (k ..), Matrix.mul_apply]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (T.act_finsum (fun p _ => mul_mem (h j p) (k p n)) _).symm

variable {T} in
theorem Hom.map_mat (φ : S.Hom T) (m : ι → S a) : φ b ∘ S.mat a b f m = T.mat a b f (φ a ∘ m) := funext (by simp [mat_apply, φ.comm])

end Mod

variable (𝒜 𝒜') in
structure Rep where
  κ : G' → Type
  [fintype (a : G') : Fintype (κ a)]
  deg : G' → G
  mat (a b : G') : A' →+ Matrix (κ a) (κ b) A
  maps {a b : G'} {f : A'} : f ∈ 𝒜'.deg (b - a) → 𝒜.Maps (deg a) (deg b) (mat a b f)
  mul {a b c : G'} {f g : A'} : f ∈ 𝒜'.deg (b - a) → g ∈ 𝒜'.deg (c - b) → mat a b f * mat b c g = mat a c (f * g)

attribute [instance] Rep.fintype

namespace Rep
variable (ρ : 𝒜.Rep 𝒜') (T : 𝒜.Mod Λ) {S : 𝒜.Mod Λ} {a b c : G'} {f g : A'}

theorem one_mem (a : G') : 1 ∈ 𝒜'.deg (a - a) := by simpa using 𝒜'.one_mem

theorem mat_mat (h : f ∈ 𝒜'.deg (b - a)) (k : g ∈ 𝒜'.deg (c - b)) (m) :
    T.mat _ (ρ.deg c) (ρ.mat b c g) (T.mat (ρ.deg a) (ρ.deg b) (ρ.mat a b f) m) = T.mat _ _ (ρ.mat a c (f * g)) m := by
  rw [T.mat_mat (ρ.maps h) (ρ.maps k), ρ.mul h k]

def rows (a : G') : Submodule Λ (ρ.κ a → T (ρ.deg a)) := LinearMap.eqLocus (T.mat _ _ (ρ.mat a a 1)) .id

theorem mem_rows {m} : m ∈ ρ.rows T a ↔ T.mat _ _ (ρ.mat a a 1) m = m := .rfl
theorem mat_mem (h : f ∈ 𝒜'.deg (b - a)) (m) : T.mat (ρ.deg a) _ (ρ.mat a b f) m ∈ ρ.rows T b := by rw [mem_rows, ρ.mat_mat T h (one_mem b), mul_one]

abbrev obj : 𝒜'.Mod Λ := .of (ρ.rows T ·) (fun a b f h => (T.mat _ _ (ρ.mat a b f)).restrict fun m _ => ρ.mat_mem T h m) (fun _ _ m => Subtype.ext m.2)
  (fun _ _ _ _ h k m => Subtype.ext (by simpa using T.mat_add (ρ.maps h) (ρ.maps k) m)) fun _ _ _ _ _ h k _ m => Subtype.ext (ρ.mat_mat T h k m)

theorem coe_act (h : f ∈ 𝒜'.deg (b - a)) (m) : ((ρ.obj T).act a b f m).1 = T.mat _ _ (ρ.mat a b f) m.1 := by simp [h]

variable {T} in
def map (φ : S.Hom T) : (ρ.obj S).Hom (ρ.obj T) :=
  .of (fun a => ((φ _).compLeft _).restrict fun m (h : _ = _) => (φ.map_mat m).symm.trans (congrArg _ h)) fun a b f h m =>
    Subtype.ext (by rw [coe_act ρ T h]; exact (congrArg _ (coe_act ρ S h m)).trans (φ.map_mat _))

end Rep
end Graded

variable {τ : Scale} {G G' A B Λ K 𝔽 : Type} [AddCommGroup G] [AddCommGroup G'] [CommRing A] [CommRing B] [Ring K] [Ring 𝔽]

structure Forms.Expansion (C : Forms τ A G) (C' : Forms τ B G') (Λ : Type) where
  Γ : G' → τ → Type
  [fintype (a i) : Fintype (Γ a i)]
  place (a) : Place Λ (Γ a)
  deg : G' → G
  mat (a b i) : B →+ Matrix (Γ a i) (Γ b i) A
  entries {a b x} : C'.deg (b - a) x → Entries (C.deg (deg b - deg a)) fun i => mat a b i (x i)
  mul {a b c x y} : C'.deg (b - a) x → C'.deg (c - b) y → ∀ᶠ i in τ.𝒰, mat a b i (x i) * mat b c i (y i) = mat a c i (x i * y i)

attribute [instance] Forms.Expansion.fintype

structure Layout (Λ : Type) where
  legs : Λ ↪ Site
  spare : Site ↪ Site
  ne (j s) : legs j ≠ spare s

abbrev Forms.Expansion.rep [Fintype Λ] {C : Forms τ A G} {C' : Forms τ B G'} (E : C.Expansion C' Λ) (L : Layout Λ) : C.graded.Rep C'.graded where
  κ a := (E.place a).κ
  deg := E.deg
  mat a b := (Place.expand L.legs _ _ (E.mat a b)).comp (shift L.spare).toAddMonoidHom
  maps h _ _ := Place.expand_mem _ _ (shift_mem h _) E.entries ..
  mul {a b c f g} h k := (Place.expand_mul _ _ _ (shift_mem h _ (by simp [L.ne])) (shift_mem (T := .univ) k _) E.mul).trans (congrArg _ (map_mul ..).symm)

variable (P : (τ → A) → Prop) [RingClosed P]

abbrev Forms.numbers : Forms τ A Unit := ⟨fun _ => P, RingClosed.one, RingClosed.mul⟩

variable (𝔽) in
def Action := Legs.ring P →+* 𝔽

namespace Action
variable {P} (ρ : Action 𝔽 P) {x y : Legs τ A}

def hom : Legs.ring P →+* 𝔽 := ρ
def map {𝔽' : Type} [Ring 𝔽'] (φ : 𝔽 →+* 𝔽') : Action 𝔽' P := φ.comp ρ.hom
def shift (e : Site ↪ Site) : Action 𝔽 P := ρ.hom.comp ((Legs.shift e).restrict _ _ fun _ h => shift_mem (T := .univ) h e)

open scoped Classical in
def op (x : Legs τ A) : 𝔽 := if h : x ∈ sized P then ρ.hom ⟨x, h⟩ else 0

theorem op_eq (h : x ∈ sized P) : ρ.op x = ρ.hom ⟨x, h⟩ := dite_eq_left h
@[simp] theorem op_one : ρ.op 1 = 1 := (ρ.op_eq (Legs.ring P).one_mem).trans (map_one _)
@[simp] theorem op_zero : ρ.op 0 = 0 := (ρ.op_eq (zero_mem _)).trans (map_zero _)
theorem op_add (h : x ∈ sized P) (k : y ∈ sized P) : ρ.op (x + y) = ρ.op x + ρ.op y := by rw [ρ.op_eq h, ρ.op_eq k, ← map_add]; exact ρ.op_eq _
theorem op_mul (h : x ∈ sized P) (k : y ∈ sized P) : ρ.op (x * y) = ρ.op x * ρ.op y := by rw [ρ.op_eq h, ρ.op_eq k, ← map_mul]; exact ρ.op_eq _
@[simp] theorem op_map {𝔽' : Type} [Ring 𝔽'] (φ : 𝔽 →+* 𝔽') : (ρ.map φ).op x = φ (ρ.op x) := by unfold op; split_ifs; exacts [rfl, by simp]
theorem op_sum {ι : Type} {s : Finset ι} {x : ι → Legs τ A} (h : ∀ j ∈ s, x j ∈ sized P) : ρ.op (∑ j ∈ s, x j) = ∑ j ∈ s, ρ.op (x j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n k => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, ρ.op_add h.1 (sum_mem h.2), k h.2]
theorem op_shift (h : x ∈ sized P) (e) : (ρ.shift e).op x = ρ.op (Legs.shift e x) := (op_eq _ h).trans (ρ.op_eq _).symm

theorem map_mul {ι κ μ : Type} [Fintype κ] {f : Matrix ι κ (Legs τ A)} {g : Matrix κ μ _} (h : ∀ j k, f j k ∈ sized P) (k : ∀ j k, g j k ∈ sized P) :
    (f * g).map ρ.op = f.map ρ.op * g.map ρ.op := by
  ext j n
  simp only [Matrix.map_apply, Matrix.mul_apply, ρ.op_sum fun p _ => (Legs.ring P).mul_mem (h j p) (k p n), ρ.op_mul (h ..) (k ..)]

section
variable [Fintype Λ] {U V W : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ Site) (O : Place Λ U) (Q : Place Λ V) (R : Place Λ W)

def mat (f : ∀ i, Matrix (V i) (W i) A) : Matrix Q.κ R.κ 𝔽 := (Place.mat l Q R f).map ρ.op

variable {l} {f f' : ∀ i, Matrix (V i) (W i) A} {g : ∀ i, Matrix (U i) (V i) A}
theorem mat_congr (h : ∀ᶠ i in τ.𝒰, f i = f' i) : ρ.mat l Q R f = ρ.mat l Q R f' := by rw [mat, Place.mat_congr Q R h, mat]
@[simp] theorem mat_zero : ρ.mat l Q R (fun _ => 0) = 0 := by simp [mat]
theorem mat_add (h : Entries P f) (k : Entries P f') : ρ.mat l Q R (fun i => f i + f' i) = ρ.mat l Q R f + ρ.mat l Q R f' := by
  rw [mat, Place.mat_add]; exact Matrix.ext fun _ _ => ρ.op_add (Place.mat_mem Q R h ..) (Place.mat_mem Q R k ..)
theorem mat_mul (h : Entries P g) (k : Entries P f) : ρ.mat l O Q g * ρ.mat l Q R f = ρ.mat l O R fun i => g i * f i := by
  rw [mat, mat, ← ρ.map_mul (Place.mat_mem O Q h · ·) (Place.mat_mem Q R k · ·), Place.mat_mul, mat]
theorem mat_shift (h : Entries P f) (e) : (ρ.shift e).mat l Q R f = ρ.mat (l.trans e) Q R f := by
  rw [mat, mat, ← Place.mat_shift]; exact Matrix.ext fun _ _ => ρ.op_shift (Place.mat_mem Q R h ..) e
end

abbrev value {M : Type} [AddCommGroup M] [Module K M] (φ : 𝔽ᵐᵒᵖ →+* Module.End K M) : (Forms.numbers P).graded.Mod K :=
  .of (fun _ => M) (fun _ _ f _ => φ (.op (ρ.op f))) (by simp) (fun _ _ _ _ h k _ => by simp [ρ.op_add h k]) fun _ _ _ _ _ h k _ _ => by simp [ρ.op_mul h k]

end Action
end Arakelov
