import Gln.GaussianModel.ArthurParameters.Tower.DegreeSlice

namespace ArthurParameters.Tower

open CategoryTheory RamanujanBound Variety Spectator Function Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {X : Variety k}

section

variable {ι A B C A' B' C' : Type} [Fintype ι] [AddCommGroup A] [Module X.A A] [AddCommGroup B] [Module X.A B] [AddCommGroup C] [Module X.A C]
  [AddCommGroup A'] [Module X.A A'] [AddCommGroup B'] [Module X.A B'] [AddCommGroup C'] [Module X.A C'] {s a : X.A} {u : A →ₗ[X.A] A'}
  {v : B →ₗ[X.A] B'} {w : C →ₗ[X.A] C'} {f : ι → A →ₗ[X.A] B} {g : ι → B →ₗ[X.A] C} {f' : ι → A' →ₗ[X.A] B'} {g' : ι → B' →ₗ[X.A] C'}

structure Isog (s : X.A) (u : A →ₗ[X.A] A') : Prop where
  inj (x) : u x = 0 → s • x = 0
  surj (y) : ∃ x, u x = s • y

theorem Isog.eq (h : Isog s u) {x y} (e : u x = u y) : s • x = s • y := by rw [← sub_eq_zero, ← smul_sub]; exact h.inj _ (by simp [e])

theorem Isog.mono (h : Isog s u) (d : s ∣ a) : Isog a u := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_left_of_dvd d
  exact ⟨fun x z => by simp [mul_smul, h.inj x z], fun y => let ⟨x, e⟩ := h.surj y; ⟨c • x, by simp [e, mul_smul]⟩⟩

theorem Isog.H (h : Isog s u) (i) : Isog (s * s) (X.mapH i u) := by
  choose r e using h.surj
  let v : A' →ₗ[X.A] A := ⟨⟨fun y => s • r y, fun _ _ => by rw [← smul_add]; exact h.eq (by simp [e])⟩,
    fun c y => by simp only [RingHom.id_apply, smul_comm c]; exact h.eq (by simp [e, smul_comm c])⟩
  have a : v ∘ₗ u = LinearMap.lsmul _ _ (s * s) := LinearMap.ext fun x => (h.eq (by simp [e])).trans (mul_smul s s x).symm
  have b : u ∘ₗ v = LinearMap.lsmul _ _ (s * s) := LinearMap.ext fun x => by simp [v, e, mul_smul]
  exact ⟨fun c z => by rw [← mapH_lsmul, ← a, ← mapH_mapH, z, map_zero], fun c => ⟨X.mapH i v c, by rw [mapH_mapH, b, mapH_lsmul]⟩⟩

structure Nearly (s : X.A) (f : ι → A →ₗ[X.A] B) (g : ι → B →ₗ[X.A] C) : Prop where
  inj (x) : (∀ l, f l x = 0) → s • x = 0
  exact (y : ι → B) : ∑ l, g l (y l) = 0 → ∃ x, ∀ l, f l x = s • y l
  surj (z) : ∃ y : ι → B, ∑ l, g l (y l) = s • z

theorem Nearly.of_isog (h : Nearly s f' g') (hu : Isog a u) (hv : Isog a v) (hw : Isog a w) (p : ∀ l x, v (f l x) = f' l (u x))
    (r : ∀ l y, w (g l y) = g' l (v y)) : Nearly (a * a * s) f g where
  inj x z := by rw [mul_smul, mul_smul, hu.inj (s • x) (by rw [map_smul]; exact h.inj _ (by simp [← p, z])), smul_zero]
  exact y z := by
    obtain ⟨x, e⟩ := h.exact (v <| y ·) (by simp only [← r, ← map_sum, z, map_zero])
    obtain ⟨t, ht⟩ := hu.surj x
    exact ⟨a • t, fun l => by rw [map_smul, mul_smul, mul_smul]; exact hv.eq (by simp [p, ht, e])⟩
  surj z := by
    obtain ⟨y, e⟩ := h.surj (w z)
    choose t ht using hv.surj
    refine ⟨fun l => a • t (y l), ?_⟩
    simp only [map_smul, ← Finset.smul_sum, mul_smul]
    exact hw.eq (by simp [r, ht, ← Finset.smul_sum, e])

end

variable (X q) in
structure Twists where
  obj : ℕ → X.Mod
  mul (l : Fin (q + 1)) (n : ℕ) {a b : ℕ} (e : a + n = b) : obj a →ₗ[X.A] obj b

def Closed {α : Type*} (s : X.A) (F : α → Twists q X) : Prop := ∀ a n, ∃ (b : α) (g : ∀ j, Fin (q + 1) → (F a).obj (j + n) →ₗ[X.A] (F b).obj j),
  (∀ j l l' m x, g (j + m) l ((F a).mul l' m (add_right_comm ..) x) = (F b).mul l' m rfl (g j l x)) ∧ ∀ j, (∀ x, ∑ l, g j l ((F a).mul l n rfl x) = 0) ∧
    Nearly s ((F a).mul · n rfl) (g j) ∧ ∀ i, Nearly s (fun l => X.mapH i ((F a).mul l n rfl)) fun l => X.mapH i (g j l)

def IsTotal (s : X.A) (F : Twists q X) (M : (X.prod (base k q)).Mod) : Prop := ∃ u : ∀ j : ℕ, slice M j →ₗ[X.A] F.obj j,
  (∀ j, Isog s (u j)) ∧ ∀ l n a b (e : a + n = b) x, u b (mul M l n (congrArg Nat.cast e) x) = F.mul l n e (u a x)

variable {α : Type*} {F : α → Twists q X} {s σ : X.A} {M : (X.prod (base k q)).Mod}

theorem Closed.next (h : Closed σ F) {a} (t : IsTotal s (F a) M) (n : ℕ) : (∃ b, IsTotal (s * s * σ) (F b) (next M n)) ∧
    ∀ (j : ℕ) i, Nearly (s * s * (s * s) * (s * s * (s * s)) * (σ * σ * (σ * σ)) * σ) (fun l => X.mapH i (mul M l n rfl)) fun l => X.mapH i (down M n j l) := by
  obtain ⟨u, iso, comm⟩ := t
  obtain ⟨b, g, nat, h⟩ := h a n
  obtain ⟨v, hv⟩ : ∃ v : ∀ j : ℕ, slice M (j + n) →ₗ[X.A] (F a).obj (j + n), v = fun j => u (j + n) := ⟨_, rfl⟩
  have iso' j : Isog s (v j) := hv ▸ iso (j + n)
  have comm' (j : ℕ) l x : v j (mul M l n rfl x) = (F a).mul l n rfl (u j x) := hv ▸ comm l n j _ rfl x
  have ex (j : ℕ) : ∃ w : slice (Tower.next M n) j →ₗ[X.A] (F b).obj j, ∀ l y, w (down M n j l y) = g j l (v j y) := by
    let d := ∑ l, down M n j l ∘ₗ LinearMap.proj l
    have onto : Surjective d := fun x => (down_surjective M n j x).imp (by simp [d])
    refine ⟨d.ker.liftQ (∑ l, g j l ∘ₗ v j ∘ₗ LinearMap.proj l) (fun y z => ?_) ∘ₗ (d.quotKerEquivOfSurjective onto).symm.toLinearMap, fun l y => ?_⟩
    · obtain ⟨x, e⟩ := (down_exact M n j y).1 (by simpa [d] using z)
      simpa [← e, comm'] using (h j).1 _
    · rw [show down M n j l y = d (Pi.single l y) by simp [d, Pi.single_apply, apply_ite]]
      simp [Pi.single_apply, apply_ite]
  choose w hw using ex
  have third (j : ℕ) : Isog (s * s * σ) (w j) := by
    refine ⟨fun x z => ?_, fun z => ?_⟩
    · obtain ⟨y, rfl⟩ := down_surjective M n j x
      obtain ⟨x, e⟩ := (h j).2.1.exact (v j <| y ·) (by simpa only [map_sum, hw] using z)
      obtain ⟨t, ht⟩ := (iso j).surj x
      simpa only [map_smul, ← Finset.smul_sum] using (down_exact M n j fun l => (s * s * σ) • y l).2 ⟨s • t, fun l => by
        rw [map_smul, mul_smul, mul_smul]; exact (iso' j).eq (by simp [comm', ht, e])⟩
    · obtain ⟨y, e⟩ := (h j).2.1.surj z
      choose t ht using (iso' j).surj
      exact ⟨s • ∑ l, down M n j l (t (y l)), by simp [hw, ht, ← Finset.smul_sum, e, mul_smul]⟩
  refine ⟨⟨b, w, third, ?_⟩, fun j i => ?_⟩
  · rintro l' m j _ rfl x
    obtain ⟨y, rfl⟩ := down_surjective M n j x
    simp only [map_sum, hw, ← nat]
    refine Finset.sum_congr rfl fun l _ => ?_
    subst hv
    refine .trans (congrArg _ (inc_injective _ _ ?_)) ((hw (j + m) l (mul M l' m (by omega) (y l))).trans (congrArg _ (comm l' m _ _ (add_right_comm ..) (y l))))
    simp only [inc_mul, inc_down, map_smul]
  · convert ((h j).2.2 i).of_isog (((iso j).mono (a := s * s * σ) ⟨_, mul_assoc ..⟩).H i) (((iso' j).mono (a := s * s * σ) ⟨_, mul_assoc ..⟩).H i) ((third j).H i)
      (f := fun l => X.mapH i (mul M l n rfl)) (g := fun l => X.mapH i (down M n j l)) (fun l x => ?_) (fun l y => ?_) using 1
    · ring
    all_goals rw [mapH_mapH, mapH_mapH]; congr 2
    exacts [LinearMap.ext (comm' j l), LinearMap.ext (hw j l)]

theorem Closed.exists_next (h : Closed σ F) (c : ℕ) : ∃ d e : ℕ, ∀ {a M}, IsTotal (σ ^ c) (F a) M → ∀ n, (∃ b, IsTotal (σ ^ d) (F b) (Tower.next M n)) ∧
    ∀ (j : ℕ) i, Nearly (σ ^ e) (fun l => X.mapH i (mul M l n rfl)) fun l => X.mapH i (down M n j l) :=
  ⟨2 * c + 1, 8 * c + 5, fun t n => by convert h.next t n using 4 <;> ring⟩

theorem Closed.exists_inj (h : Closed σ F) (c : ℕ) : ∃ e : ℕ, ∀ {a M}, IsTotal (σ ^ c) (F a) M → ∀ (j : ℕ) i x, edge M j i x = 0 → σ ^ e • x = 0 := by
  obtain ⟨_, e, H⟩ := h.exists_next c
  refine ⟨e, fun {_ M} t j i x z => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_toSlice (A := (slice M j).H i) (N := M.H i) (edge M j i) fun _ _ => edge_mem M
  refine ((slice M j).H i).le_of_homog (S := θ.hom.ker) (T := (LinearMap.lsmul X.A _ (σ ^ e)).ker) (fun g x m z => ?_)
    (inc_injective _ _ (((hθ x).trans z).trans (map_zero _).symm))
  obtain ⟨n, z⟩ := (eventually_all.2 fun l => (edge_local M l j i g).1 x m ((hθ x).symm.trans ((congrArg _ z).trans (map_zero _)))).exists
  exact ((H t n).2 j i).inj x z

theorem Closed.exists_surj (h : Closed σ F) (i c : ℕ) : ∃ e : ℕ, ∀ {a M}, IsTotal (σ ^ c) (F a) M → ∀ (j : ℕ) y, ∃ x, edge M j i x = inc (M.H i) j (σ ^ e • y) := by
  induction i using Nat.strong_induction_on generalizing c with | _ i ih
  obtain ⟨d, e, H⟩ := h.exists_next c
  obtain ⟨e', inj⟩ := h.exists_inj d
  obtain ⟨m, kill⟩ : ∃ m : ℕ, ∀ {a M}, IsTotal (σ ^ c) (F a) M → ∀ (j n : ℕ) y, (∀ l, elementT X l ^ n • inc (M.H i) j y = 0) → inc (M.H i) j (σ ^ m • y) = 0 := by
    obtain _ | i := i
    · exact ⟨0, fun {_ M} _ j n y z => by rw [pow_zero, one_smul]; exact (exists_boundary M n).1 _ z⟩
    obtain ⟨m, ih⟩ := ih i (by simp) d
    refine ⟨e + m, fun {_ M} t j n y z => ?_⟩
    obtain ⟨δ, zero, onto⟩ := (exists_boundary M n).2 i
    obtain ⟨x, hx⟩ := exists_inc (u := δ.hom) (d := 0) (fun g m h => Mod.mem_of_eq _ (δ.map_mem h) (add_zero g).symm) (add_zero (j : ℤ)) (onto _ z).choose_spec
    obtain ⟨u, hu⟩ := ih (H t n).1.choose_spec j x
    obtain ⟨v, hv⟩ := ((H t n).2 j i).surj u
    have : δ.hom (edge _ j i (σ ^ e • u)) = 0 := by
      rw [← hv, map_sum, map_sum]
      exact Finset.sum_eq_zero fun l _ => (congrArg _ (Map.mapH_natural _ _ _ _ _ (inc_down M n j l) _)).trans (zero ..)
    rw [map_smulₛₗ, hu, map_smulₛₗ (inc _ _), map_smul, map_smul, hx] at this
    rwa [pow_add, mul_smul, map_smulₛₗ, map_smulₛₗ]
  refine ⟨m + (e + e'), fun {_ M} t j y => ?_⟩
  induction y using (slice (M.H i) j).induction with
  | add _ _ a b => exact let ⟨⟨x, a⟩, y, b⟩ := And.intro a b; ⟨x + y, by rw [map_add, a, b, smul_add, map_add]⟩
  | mem g y mem =>
  obtain ⟨n, z⟩ := (eventually_all.2 fun l => (edge_local M l j i g).2 _ ((inc_bijOn (M.H i) j g).1 mem)).exists
  choose v hv using z
  obtain ⟨x, hx⟩ := ((H t n).2 j i).exact (σ ^ e' • v ·) (by
    simp only [map_smul, ← Finset.smul_sum]
    refine inj (H t n).1.choose_spec j i _ ?_
    have : ∑ l, elementT X l ^ n • toNext M n l = 0 := LinearMap.ext fun m => by
      simpa using! (sum_toNext M n (elementT X · ^ n • m)).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩ : _ = (0 : Tower.next M n))
    simp only [map_sum, Map.mapH_natural _ _ _ _ _ (inc_down M n j _), hv]
    simpa using congr((X.prod (base k q)).mapH i $this (inc (M.H i) j y)))
  obtain ⟨θ, hθ⟩ := exists_toSlice (A := (slice M j).H i) (N := M.H i) (edge M j i) fun _ _ => edge_mem M
  have := kill t j n (θ x - σ ^ (e + e') • y) fun l => by
    rw [map_sub, hθ, smul_sub, ← edge_mul M l n rfl, hx, ← mul_smul, ← pow_add, map_smulₛₗ, map_smulₛₗ, hv, smul_comm, sub_self]
  rw [smul_sub, map_sub, sub_eq_zero, ← mul_smul, ← pow_add] at this
  exact ⟨σ ^ m • x, by rw [← this, map_smulₛₗ, map_smulₛₗ, hθ]⟩

end

end ArthurParameters.Tower
