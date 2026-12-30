import Mathlib

namespace Grand
open Filter Topology

structure Sizes (M : Type*) [CommMonoid M] where
  Has : M → ℝ → ℝ → Prop
  size_nonneg {X s δ} : Has X s δ → 0 ≤ s
  error_nonneg {X s δ} : Has X s δ → 0 ≤ δ
  mono {X s δ t ε} : Has X s δ → s ≤ t → δ ≤ ε → Has X t ε
  one : Has 1 0 0
  mul {X Y s δ t ε} : Has X s δ → Has Y t ε → Has (X * Y) (s * (1 + ε) + t * (1 + δ)) (δ + ε + δ * ε)

namespace Sizes
variable {M M' I J β : Type*} {l : Filter I} {s t δ ε : ℝ}

section
variable [CommMonoid M] [CommMonoid M']

instance : CoeFun (Sizes M) fun _ => M → ℝ → ℝ → Prop := ⟨Has⟩

def all (S : β → Sizes M) : Sizes M where
  Has X s δ := 0 ≤ s ∧ 0 ≤ δ ∧ ∀ b, S b X s δ
  size_nonneg h := h.1
  error_nonneg h := h.2.1
  mono h l l' := ⟨h.1.trans l, h.2.1.trans l', fun b => (S b).mono (h.2.2 b) l l'⟩
  one := ⟨le_rfl, le_rfl, fun b => (S b).one⟩
  mul := fun ⟨_, _, h⟩ ⟨_, _, k⟩ => ⟨by positivity, by positivity, fun b => (S b).mul (h b) (k b)⟩

theorem all_iff [Nonempty β] {S : β → Sizes M} {X} : all S X s δ ↔ ∀ b, S b X s δ :=
  ⟨fun h => h.2.2, fun h => ⟨(S _).size_nonneg (h (Classical.arbitrary _)), (S _).error_nonneg (h (Classical.arbitrary _)), h⟩⟩

def comap (S : Sizes M') (f : M →* M') : Sizes M where
  Has X := S (f X)
  size_nonneg := S.size_nonneg
  error_nonneg := S.error_nonneg
  mono := S.mono
  one := by simpa using S.one
  mul h k := by simpa using S.mul h k

@[simp] theorem comap_apply (S : Sizes M') (f : M →* M') (X) : S.comap f X s δ ↔ S (f X) s δ := .rfl

variable (S : Sizes M) (l) (X : I → M)

def Within (s : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, S (X i) (s + ε) ε

def Bounded : Prop := ∃ s, S.Within l X s

def Negligible : Prop := ∀ ε > 0, ∀ᶠ i in l, S (X i) ε ε

variable {S l X} {Y : I → M}

theorem within_zero : S.Within l X 0 ↔ S.Negligible l X := by simp [Within, Negligible]

theorem within_all [Finite β] [Nonempty β] {S : β → Sizes M} : (all S).Within l X s ↔ ∀ b, (S b).Within l X s := by
  simp only [Within, all_iff, eventually_all]; tauto

theorem negligible_all [Finite β] [Nonempty β] {S : β → Sizes M} : (all S).Negligible l X ↔ ∀ b, (S b).Negligible l X := by
  simp only [← within_zero, within_all]

namespace Within

theorem eventually (h : S.Within l X s) (lt : s < t) (p : 0 < δ) : ∀ᶠ i in l, S (X i) t δ :=
  (h (min (t - s) δ) (by simp [*])).mono fun _ h => S.mono h (by linarith [min_le_left (t - s) δ]) (min_le_right ..)

theorem nonneg [l.NeBot] (h : S.Within l X s) : 0 ≤ s := le_of_forall_pos_le_add fun ε p => S.size_nonneg (h ε p).exists.choose_spec

theorem mono (h : S.Within l X s) (le : s ≤ t) : S.Within l X t := fun _ p => h.eventually (by linarith) p

theorem bounded (h : S.Within l X s) : S.Bounded l X := ⟨s, h⟩

theorem comp {l' : Filter J} {f : J → I} (h : S.Within l X s) (t : Tendsto f l' l) : S.Within l' (fun j => X (f j)) s :=
  fun ε p => t.eventually (h ε p)

theorem congr (h : S.Within l X s) (e : X =ᶠ[l] Y) : S.Within l Y s := fun ε p => by filter_upwards [h ε p, e] with i h e using e ▸ h

theorem of_tendsto {u v : I → ℝ} (h : ∀ᶠ i in l, S (X i) (u i) (v i)) (a : Tendsto u l (𝓝 s)) (b : Tendsto v l (𝓝 0)) : S.Within l X s := fun ε p => by
  filter_upwards [h, a.eventually_le_const (lt_add_of_pos_right s p), b.eventually_le_const p] with i using S.mono

theorem const {X : M} (h : S X s 0) : S.Within l (fun _ => X) s := of_tendsto (.of_forall fun _ => h) tendsto_const_nhds tendsto_const_nhds

theorem of_forall_lt (h : ∀ t > s, S.Within l X t) : S.Within l X s := fun ε p => (h (s + ε / 2) (by linarith)).eventually (by linarith) p

protected theorem mul (h : S.Within l X s) (k : S.Within l Y t) : S.Within l (fun i => X i * Y i) (s + t) := fun ε p => by
  have a : ∀ᶠ η in 𝓝 0, (s + η) * (1 + η) + (t + η) * (1 + η) < s + t + ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have b : ∀ᶠ η in 𝓝 0, η + η + η * η < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨η, q, a, b⟩ := (a.and b).exists_gt
  filter_upwards [h η q, k η q] with i h k using S.mono (S.mul h k) a.le b.le

protected theorem prod {A : Finset β} {X : β → I → M} {s : β → ℝ} (h : ∀ a ∈ A, S.Within l (X a) (s a)) :
    S.Within l (fun i => ∏ a ∈ A, X a i) (∑ a ∈ A, s a) := by
  induction A using Finset.cons_induction with
  | empty => simpa using const S.one
  | cons a A _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons, Finset.sum_cons] using h.1.mul (ih h.2)

protected theorem pow (h : S.Within l X s) (m : ℕ) : S.Within l (fun i => X i ^ m) (m * s) := by simpa using Within.prod (A := .range m) fun _ _ => h

end Within

namespace Bounded

theorem exists_ge (h : S.Bounded l X) (t : ℝ) : ∃ s ≥ t, ∀ δ > 0, ∀ᶠ i in l, S (X i) s δ :=
  have ⟨s, h⟩ := h
  ⟨max t (s + 1), by simp, fun _ => h.eventually (by simp)⟩

theorem comp {l' : Filter J} {f : J → I} (h : S.Bounded l X) (t : Tendsto f l' l) : S.Bounded l' fun j => X (f j) := h.imp fun _ h => h.comp t

protected theorem one : S.Bounded l fun _ => 1 := ⟨0, .const S.one⟩

protected theorem mul : S.Bounded l X → S.Bounded l Y → S.Bounded l fun i => X i * Y i := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

protected theorem pow (h : S.Bounded l X) (m : ℕ) : S.Bounded l fun i => X i ^ m := ⟨_, h.choose_spec.pow m⟩

protected theorem prod {A : Finset β} {X : β → I → M} (h : ∀ a ∈ A, S.Bounded l (X a)) : S.Bounded l fun i => ∏ a ∈ A, X a i := by
  choose! s h using h; exact ⟨_, .prod h⟩

end Bounded

theorem bounded_all [Finite β] [Nonempty β] {S : β → Sizes M} : (all S).Bounded l X ↔ ∀ b, (S b).Bounded l X := by
  refine ⟨fun ⟨s, h⟩ b => ⟨s, within_all.1 h b⟩, fun h => ?_⟩
  choose s h using h
  obtain ⟨t, le⟩ := Finite.exists_le s
  exact ⟨t, within_all.2 fun b => (h b).mono (le b)⟩

namespace Negligible

theorem within (h : S.Negligible l X) : S.Within l X 0 := within_zero.2 h

theorem bounded (h : S.Negligible l X) : S.Bounded l X := ⟨0, h.within⟩

theorem eventually (h : S.Negligible l X) (p : 0 < s) (q : 0 < δ) : ∀ᶠ i in l, S (X i) s δ := h.within.eventually p q

theorem comp {l' : Filter J} {f : J → I} (h : S.Negligible l X) (t : Tendsto f l' l) : S.Negligible l' fun j => X (f j) := within_zero.1 (h.within.comp t)

protected theorem one : S.Negligible l fun _ => 1 := within_zero.1 (.const S.one)

protected theorem mul (h : S.Negligible l X) (k : S.Negligible l Y) : S.Negligible l fun i => X i * Y i :=
  within_zero.1 (by simpa using h.within.mul k.within)

protected theorem pow (h : S.Negligible l X) (m : ℕ) : S.Negligible l fun i => X i ^ m := within_zero.1 (by simpa using h.within.pow m)

protected theorem prod {A : Finset β} {X : β → I → M} (h : ∀ a ∈ A, S.Negligible l (X a)) : S.Negligible l fun i => ∏ a ∈ A, X a i :=
  within_zero.1 (by simpa using Within.prod fun a m => (h a m).within)

end Negligible
end

variable [DivisionCommMonoid M] [DivisionCommMonoid M']

class Cancels (S : Sizes M) : Prop where
  add {X Y s δ t ε} : S X s δ → S Y t ε → S (X * Y) (s + t) (δ + ε)
  inv {X s δ} : S X s δ → S X⁻¹ s δ
  trans {X Y Z s δ t ε} : S (X / Y) s δ → S (Y / Z) t ε → S (X / Z) (s + t) (δ + ε)

instance (S : β → Sizes M) [∀ b, (S b).Cancels] : (all S).Cancels where
  add h k := ⟨add_nonneg h.1 k.1, add_nonneg h.2.1 k.2.1, fun b => Cancels.add (h.2.2 b) (k.2.2 b)⟩
  inv h := ⟨h.1, h.2.1, fun b => Cancels.inv (h.2.2 b)⟩
  trans h k := ⟨add_nonneg h.1 k.1, add_nonneg h.2.1 k.2.1, fun b => Cancels.trans (h.2.2 b) (k.2.2 b)⟩

def Agree (S : Sizes M) (l : Filter I) (X Y : I → M) : Prop := S.Negligible l fun i => X i / Y i

namespace Agree
variable {S : Sizes M} {X Y Z X' Y' : I → M}

theorem comp {l' : Filter J} {f : J → I} (h : S.Agree l X Y) (t : Tendsto f l' l) : S.Agree l' (fun j => X (f j)) fun j => Y (f j) := Negligible.comp h t

protected theorem one : S.Agree l (fun _ => 1) fun _ => 1 := by simpa [Agree] using Negligible.one

protected theorem mul (h : S.Agree l X Y) (k : S.Agree l X' Y') : S.Agree l (fun i => X i * X' i) fun i => Y i * Y' i := by
  simpa only [Agree, mul_div_mul_comm] using Negligible.mul h k

protected theorem pow (h : S.Agree l X Y) (m : ℕ) : S.Agree l (fun i => X i ^ m) fun i => Y i ^ m := by
  simpa only [Agree, div_pow] using Negligible.pow h m

protected theorem prod {A : Finset β} {X Y : β → I → M} (h : ∀ a ∈ A, S.Agree l (X a) (Y a)) : S.Agree l (fun i => ∏ a ∈ A, X a i) fun i => ∏ a ∈ A, Y a i := by
  simpa only [Agree, Finset.prod_div_distrib] using Negligible.prod h

variable [S.Cancels]

protected theorem symm (h : S.Agree l X Y) : S.Agree l Y X := fun ε p => (h ε p).mono fun _ h => by simpa using Cancels.inv h

protected theorem trans (h : S.Agree l X Y) (k : S.Agree l Y Z) : S.Agree l X Z := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k
  simpa using Cancels.trans h k

protected theorem inv (h : S.Agree l X Y) : S.Agree l (fun i => (X i)⁻¹) fun i => (Y i)⁻¹ := by simpa only [Agree, inv_div_inv] using h.symm

protected theorem div (h : S.Agree l X Y) (k : S.Agree l X' Y') : S.Agree l (fun i => X i / X' i) fun i => Y i / Y' i := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem within (h : S.Agree l X Y) (k : S.Within l Y s) : S.Within l X s := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k
  exact S.mono (div_one (X i) ▸ Cancels.trans h ((div_one (Y i)).symm ▸ k)) (by linarith) (by linarith)

end Agree
end Sizes
end Grand
