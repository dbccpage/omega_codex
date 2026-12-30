import Gln.GaussianModel.Arakelov.GradedModules.Basic
import Gln.GaussianModel.Varieties.Heart.Defs

noncomputable section
namespace Arakelov.Theta
open Finset Arakelov.Graded GaussianVarieties
open GaussianVarieties.Heart (Toric toric Bundle)

variable {G A A' Λ R ι κ μ : Type} [AddCommGroup G] [Ring A] [Ring A'] [Ring Λ] [Ring R] [Algebra Qbar R] {𝒜 : Graded G A} {r : ℕ}

variable (𝒜) in
def Maps (a : ι → G) (b : κ → G) (m : Matrix ι κ A) : Prop := ∀ i j, m i j ∈ 𝒜.deg (b j - a i)

variable (𝒜) in
def Has (e : G) (m : Matrix ι κ A) : Prop := ∀ i j, m i j ∈ 𝒜.deg e

section
variable {a a' : ι → G} {b b' : κ → G} {c : μ → G} {m m' : Matrix ι κ A} {n : Matrix κ μ A} {e e' e'' : G}

theorem Maps.cast (h : Maps 𝒜 a b m) (e : ∀ i j, b j - a i = b' j - a' i := by intros; degrees) : Maps 𝒜 a' b' m := fun i j => e i j ▸ h i j
theorem Maps.zero : Maps 𝒜 a b 0 := fun _ _ => zero_mem _
theorem Maps.add (h : Maps 𝒜 a b m) (k : Maps 𝒜 a b m') : Maps 𝒜 a b (m + m') := fun i j => add_mem (h i j) (k i j)
theorem Maps.neg (h : Maps 𝒜 a b m) : Maps 𝒜 a b (-m) := fun i j => neg_mem (h i j)
theorem Maps.sub (h : Maps 𝒜 a b m) (k : Maps 𝒜 a b m') : Maps 𝒜 a b (m - m') := fun i j => sub_mem (h i j) (k i j)
theorem Maps.mul [Fintype κ] (h : Maps 𝒜 a b m) (k : Maps 𝒜 b c n) : Maps 𝒜 a c (m * n) :=
  fun i l => sum_mem fun j _ => Graded.mul_mem (h i j) (k j l)
theorem Maps.one [DecidableEq ι] : Maps 𝒜 a a 1 := fun i j => by
  obtain rfl | h := eq_or_ne i j <;> simp [*, 𝒜.one_mem]

theorem Has.maps (h : Has 𝒜 e m) (k : ∀ i j, e = b j - a i := by intros; degrees) : Maps 𝒜 a b m := fun i j => k i j ▸ h i j
theorem Has.cast (h : Has 𝒜 e m) (k : e = e' := by degrees) : Has 𝒜 e' m := k ▸ h
theorem Has.zero : Has 𝒜 e (0 : Matrix ι κ A) := fun _ _ => zero_mem _
theorem Has.add (h : Has 𝒜 e m) (k : Has 𝒜 e m') : Has 𝒜 e (m + m') := fun i j => add_mem (h i j) (k i j)
theorem Has.neg (h : Has 𝒜 e m) : Has 𝒜 e (-m) := fun i j => neg_mem (h i j)
theorem Has.sub (h : Has 𝒜 e m) (k : Has 𝒜 e m') : Has 𝒜 e (m - m') := fun i j => sub_mem (h i j) (k i j)
theorem Has.mul [Fintype κ] (h : Has 𝒜 e m) (k : Has 𝒜 e' n) (l : e + e' = e'' := by degrees) : Has 𝒜 e'' (m * n) :=
  fun i t => sum_mem fun j _ => Graded.mul_mem (h i j) (k j t) l
theorem Has.diagonal [DecidableEq ι] {f : A} (h : f ∈ 𝒜.deg e) : Has 𝒜 e (.diagonal fun _ : ι => f) := fun i j => by
  obtain rfl | h := eq_or_ne i j <;> simp [*]

variable [Fintype ι] (T : 𝒜.Mod Λ)

def mat (a : ι → G) (b : κ → G) (m : Matrix ι κ A) : (∀ i, T (a i)) →ₗ[Λ] ∀ j, T (b j) := .pi fun j => ∑ i, T.act _ _ (m i j) ∘ₗ .proj i

theorem mat_apply (v j) : mat T a b m v j = ∑ i, T.act _ _ (m i j) (v i) := by simp [mat]

@[simp] theorem mat_zero (v) : mat T a b 0 v = 0 := by ext; simp [mat_apply]

@[simp] theorem mat_one [DecidableEq ι] (v) : mat T a a 1 v = v := by
  ext j; rw [mat_apply, Fintype.sum_eq_single j] <;> simp +contextual

theorem mat_add (h : Maps 𝒜 a b m) (k : Maps 𝒜 a b m') (v) : mat T a b (m + m') v = mat T a b m v + mat T a b m' v := by
  ext; simp [mat_apply, T.act_add (h _ _) (k _ _), sum_add_distrib]

theorem mat_sub (h : Maps 𝒜 a b m) (k : Maps 𝒜 a b m') (v) : mat T a b (m - m') v = mat T a b m v - mat T a b m' v := by
  rw [eq_sub_iff_add_eq, ← mat_add T (h.sub k) k, sub_add_cancel]

theorem mat_mat [Fintype κ] (h : Maps 𝒜 a b m) (k : Maps 𝒜 b c n) (v) : mat T b c n (mat T a b m v) = mat T a c (m * n) v := by
  ext l
  simp only [mat_apply, map_sum, T.act_act (h _ _) (k _ _), Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (T.act_sum (fun j _ => Graded.mul_mem (h i j) (k j l)) _).symm

theorem hom_mat {T U : 𝒜.Mod Λ} (φ : T.Hom U) (v j) : φ _ (mat T a b m v j) = mat U a b m (fun i => φ _ (v i)) j := by
  simp [mat_apply, φ.comm]
end

theorem exists_eval (c : R →+* A) (y : Fin (r + 1) → A) (h : ∀ i j, Commute (y i) (y j)) (k : ∀ t j, Commute (c t) (y j)) :
    ∃ φ : Toric R r →+* A, (∀ t, φ (t ⊗ₜ 1) = c t) ∧ ∀ j, φ (1 ⊗ₜ .X j) = y j := by
  let S := Subring.centralizer (Set.range fun z : Qbar => c (algebraMap _ _ z))
  let d : R →+* S := c.codRestrict S (by rintro t _ ⟨z, rfl⟩; exact (Algebra.commute_algebraMap_left z t).map c)
  let : Algebra Qbar S := (d.comp (algebraMap _ _)).toAlgebra' fun z s => Subtype.ext (s.2 _ ⟨z, rfl⟩)
  obtain ⟨φ, p, q⟩ := Heart.exists_toric (B := S) ⟨d, fun _ => rfl⟩ (fun j => ⟨y j, by rintro _ ⟨z, rfl⟩; exact k ..⟩)
    (fun i j => Subtype.ext (h i j)) fun t j => Subtype.ext (k t j)
  exact ⟨S.subtype.comp φ, fun t => congr($(p t).1), fun j => congr($(q j).1)⟩

variable (x : 𝒜.Axes r) (c : R →+* A)

theorem exists_eval_axes : ∃ φ : Toric R r →+* A, (∀ t, φ (t ⊗ₜ 1) = c t) ∧ ∀ j, φ (1 ⊗ₜ .X j) = x.form j :=
  exists_eval c x.form (x.central · <| x.form ·) fun _ j => (x.central j _).symm

def eval : Toric R r →+* A := (exists_eval_axes x c).choose

@[simp] theorem eval_const (t) : eval x c (t ⊗ₜ 1) = c t := (exists_eval_axes x c).choose_spec.1 t
@[simp] theorem eval_axis (j) : eval x c (1 ⊗ₜ .X j) = x.form j := (exists_eval_axes x c).choose_spec.2 j

theorem toric_induction {C : ℤ → Toric R r → Prop} (zero : ∀ a, C a 0) (const : ∀ t, C 0 (t ⊗ₜ 1)) (add : ∀ a f g, C a f → C a g → C a (f + g))
    (mul : ∀ a j f, C a f → C (a + 1) (f * 1 ⊗ₜ .X j)) {a f} (h : f ∈ (toric R r).deg a) : C a f := by
  obtain ⟨v, rfl⟩ := h
  induction v using TensorProduct.inductionOn with
  | add _ _ p q => rw [map_add]; exact add _ _ _ p q
  | tmul t p =>
    obtain ⟨p, h⟩ := p
    change C a (t ⊗ₜ p)
    induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simpa using zero a
    | add _ _ _ _ p q => rw [TensorProduct.tmul_add]; exact add _ _ _ p q
    | monomial m z e =>
      subst e
      obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
      induction s using Multiset.induction with
      | empty => simpa [MvPolynomial.C_eq_smul_one, TensorProduct.smul_tmul'] using const (z • t)
      | cons j s h =>
        have := mul _ j _ h
        rw [← Multiset.singleton_add, add_comm _ s, map_add, Multiset.toFinsupp_singleton, map_add, MvPolynomial.monomial_add_single]
        simpa [Finsupp.weight_single] using this

theorem toric_ext {φ ψ : Toric R r →+* A} (h : ∀ t, φ (t ⊗ₜ 1) = ψ (t ⊗ₜ 1)) (k : ∀ j, φ (1 ⊗ₜ .X j) = ψ (1 ⊗ₜ .X j)) : φ = ψ :=
  RingHom.ext <| Heart.toric_induction h (fun _ _ p q => by rw [map_add, map_add, p, q]) fun _ j p => by rw [map_mul, map_mul, p]; exact congrArg _ (k j)

variable {c} in
theorem eval_mem (k : ∀ t, c t ∈ 𝒜.deg 0) {a : ℤ} {f} (h : f ∈ (toric R r).deg a) : eval x c f ∈ 𝒜.deg (a • x.unit) :=
  toric_induction (C := fun a f => eval x c f ∈ 𝒜.deg (a • x.unit)) (by simp) (by simpa) (fun _ _ _ p q => by rw [map_add]; exact add_mem p q)
    (fun _ j _ p => by rw [map_mul, eval_axis]; exact Graded.mul_mem p (x.mem j)) h

variable (K : Bundle R r) {x} (ρ : x.Room R)

def diff (p : ℕ) : Matrix (K.cx.V (p + 1)) (K.cx.V p) A := (K.cx.d p).map (eval x ρ.const)

variable (x) in
abbrev term (a : G) (p : ℕ) (_ : K.cx.V p) : G := a + K.tw p • x.unit

theorem maps_diff (a p) : Maps 𝒜 (term x K a (p + 1)) (term x K a p) (diff K ρ p) :=
  fun i j => Graded.cast (eval_mem x ρ.const_mem (K.cx.maps p i j))

def image (T : 𝒜.Mod Λ) (a : G) : Submodule Λ (∀ i, T (term x K a 1 i)) := (mat T (term x K a 2) _ (diff K ρ 1)).range

structure Ends where
  {B : Type}
  [ring : Ring B]
  graded : Graded G B
  incl : A →+* B
  incl_mem {e f} : f ∈ 𝒜.deg e → incl f ∈ graded.deg e
  central {f} : (∀ g, Commute f g) → ∀ b, Commute (incl f) b
  val : B →+ Matrix (K.cx.V 2) (K.cx.V 1) A
  val_incl (f) : val (incl f) = diff K ρ 1 * Matrix.diagonal fun _ : K.cx.V 1 => ρ.copy f
  val_mul {f g} {u : Matrix (K.cx.V 2) (K.cx.V 2) A} : val f = u * diff K ρ 1 → val (f * g) = u * val g
  left {e f} : f ∈ graded.deg e → ∃ u : Matrix (K.cx.V 2) (K.cx.V 2) A, Has 𝒜 e u ∧ val f = u * diff K ρ 1
  right {e f} : f ∈ graded.deg e → ∃ v : Matrix (K.cx.V 1) (K.cx.V 1) A, Has 𝒜 e v ∧ val f = diff K ρ 1 * v

attribute [instance] Ends.ring

namespace Ends
variable {K ρ} (H : Ends K ρ) (T : 𝒜.Mod Λ) {a b : G} {f : H.B}

@[simps] def axes : H.graded.Axes r := ⟨x.cone, x.unit, x.unit_mem, (H.incl <| x.form ·), (H.incl_mem <| x.mem ·),
  fun j => H.central (x.central j)⟩

@[simps] def map : 𝒜.Map H.graded := ⟨H.incl, .id G, H.incl_mem⟩

theorem exists_act (h : f ∈ H.graded.deg (b - a)) : ∃ φ : image K ρ T a →ₗ[Λ] image K ρ T b,
    ∀ m k, mat T (term x K a 2) _ (diff K ρ 1) k = m.1 → (φ m).1 = mat T _ _ (H.val f) k := by
  obtain ⟨u, p, e⟩ := H.left h
  obtain ⟨v, q, e'⟩ := H.right h
  have this (k) : mat T _ (term x K b 1) v (mat T _ (term x K a 1) (diff K ρ 1) k) = mat T (term x K a 2) _ (H.val f) k := by
    rw [mat_mat T (maps_diff K ρ a 1) q.maps, e']
  have mem : ∀ m ∈ image K ρ T a, mat T _ (term x K b 1) v m ∈ image K ρ T b := by
    rintro _ ⟨k, rfl⟩
    exact ⟨mat T _ _ u k, by rw [this, mat_mat T p.maps (maps_diff K ρ b 1), e]⟩
  exact ⟨(mat T _ _ v).restrict mem, fun m k e => (congrArg (mat T _ _ v) e).symm.trans (this k)⟩

theorem maps_val (h : f ∈ H.graded.deg (b - a)) : Maps 𝒜 (term x K a 2) (term x K b 1) (H.val f) :=
  have ⟨_, q, e⟩ := H.right h; e ▸ (maps_diff K ρ a 1).mul q.maps

theorem val_one : H.val 1 = diff K ρ 1 := by rw [← H.incl.map_one, H.val_incl, map_one]; exact Matrix.mul_one _

def mod : H.graded.Mod Λ := .of (image K ρ T ·) (fun _ _ _ h => (H.exists_act T h).choose)
  (fun _ h ⟨m, k, e⟩ => Subtype.ext <| by rw [(H.exists_act T h).choose_spec _ k e, val_one, e])
  (fun _ _ _ _ p q ⟨m, k, e⟩ => Subtype.ext <| by
    rw [Submodule.coe_add, (H.exists_act T p).choose_spec _ k e, (H.exists_act T q).choose_spec _ k e,
      (H.exists_act T (add_mem p q)).choose_spec _ k e, map_add, mat_add T (H.maps_val p) (H.maps_val q)])
  fun _ b _ _ _ p q l ⟨m, k, e⟩ => Subtype.ext <| by
    obtain ⟨u, h, w⟩ := H.left p
    rw [(H.exists_act T l).choose_spec _ k e, (H.exists_act T q).choose_spec _ (mat T _ _ u k), H.val_mul w, mat_mat T h.maps (H.maps_val q)]
    rw [(H.exists_act T p).choose_spec _ k e, w, mat_mat T h.maps (maps_diff K ρ b 1)]

theorem act_eq (h : f ∈ H.graded.deg (b - a)) (m : image K ρ T a) {k} (e : mat T (term x K a 2) _ (diff K ρ 1) k = m.1) :
    Subtype.val ((H.mod T).act a b f m) = mat T _ _ (H.val f) k :=
  (congrArg Subtype.val (LinearMap.congr_fun (dite_eq_left h) m)).trans ((H.exists_act T h).choose_spec m k e)

theorem act_incl {f : A} (h : f ∈ 𝒜.deg (b - a)) (m : image K ρ T a) (i) :
    Subtype.val ((H.mod T).act a b (H.incl f) m) i = T.act _ _ (ρ.copy f) (m.1 i) := by
  obtain ⟨k, e⟩ := m.2
  rw [H.act_eq T (H.incl_mem h) m e, H.val_incl, ← mat_mat T (maps_diff K ρ a 1) (Has.diagonal (ρ.copy_mem h)).maps, e, mat_apply,
    Fintype.sum_eq_single i] <;> simp +contextual

def hom {T U : 𝒜.Mod Λ} (φ : T.Hom U) : (H.mod T).Hom (H.mod U) :=
  .of (fun a => (LinearMap.pi fun i => φ _ ∘ₗ .proj i).restrict (p := image K ρ T a) (q := image K ρ U a) <| by
    rintro _ ⟨k, rfl⟩; exact ⟨_, funext fun _ => (hom_mat φ ..).symm⟩) fun a b f h m => by
    obtain ⟨k, e⟩ := m.2
    refine Subtype.ext (.trans (funext fun i => ?_) (H.act_eq U h _ (k := fun i => φ _ (k i)) (funext fun i => ?_)).symm)
    · exact (congrArg (φ _ <| · i) (H.act_eq T h m e)).trans (hom_mat ..)
    · exact (hom_mat ..).symm.trans (congrArg (φ _ <| · i) e)

theorem hom_apply {T U : 𝒜.Mod Λ} (φ : T.Hom U) (m : image K ρ T a) (i) : Subtype.val (H.hom φ a m) i = φ _ (m.1 i) := rfl

structure IsHereditary (c n : ℕ) : Prop where
  regular : H.graded.self.Regular H.axes {a | a - c • x.unit ∈ x.cone}
  exact (m : ℕ) (e : G) : e + n • x.unit ∈ x.cone → e + m • x.unit - c • x.unit ∈ x.cone →
    letI d := H.graded.self.koszul (H.axes.form · ^ m) fun U => e + #U • m • x.unit
    ∀ z, d z = 0 → (∀ U, #U < 3 → z U = 0) → ∃ y, d y = z

end Ends
end Arakelov.Theta
