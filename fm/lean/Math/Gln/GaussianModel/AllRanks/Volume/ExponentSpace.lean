import Gln.GaussianModel.AllRanks.Volume.StableHulls

noncomputable section

namespace Grand.Volume

open GaussianFoundations.Laurent QuaternionForms Variety Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰}
  {M N W W' : I → Finset F} {a : I → F} {A B : Set E} {φ : E}

variable (𝓒 E) in
structure Monos where
  Mono : E → (I → F) → Prop
  exists_mono (φ : E) : ∃ a, Mono φ a
  mul {φ ψ : E} {a b : I → F} : Mono φ a → Mono ψ b → Mono (φ + ψ) (a * b)
  inv {φ : E} {a : I → F} : Mono φ a → ∃ b, Mono (-φ) b ∧ a * b = 1 ∧ b * a = 1
  copy {φ : E} {a : I → F} : Mono φ a → ∀ g : I → 𝔖, Mono φ (g • a)
  zero {a : I → F} : Mono 0 a → 𝓒.Sub (single a) 1

namespace Monos

variable (𝓜 : Monos E 𝓒)

theorem one : 𝓜.Mono 0 1 :=
  have ⟨_, h⟩ := 𝓜.exists_mono 0
  have ⟨_, k, e, _⟩ := 𝓜.inv h
  by simpa [e] using 𝓜.mul h k

theorem sub {b} (h : 𝓜.Mono φ a) (k : 𝓜.Mono φ b) : 𝓒.Sub (single a) (single b) := by
  obtain ⟨c, i, e, f⟩ := 𝓜.inv k
  have := (𝓜.zero (a := c * a) (by simpa using 𝓜.mul i h)).unit_mul f
  rwa [← map_mul, ← mul_assoc, e, one_mul, mul_one] at this

theorem exists_mono_separatedFamilies_single (φ : E) (N) : ∃ a, 𝓜.Mono φ a ∧ Apt (single a) N :=
  have ⟨a, h⟩ := 𝓜.exists_mono φ
  have ⟨g, k⟩ := Volume.exists_separatedFamilies_smul (single a) N
  ⟨_, 𝓜.copy h g, by simpa using k⟩

def Takes (φ : E) (N M : I → Finset F) : Prop := ∃ a, 𝓜.Mono φ a ∧ Apt (single a) N ∧ 𝓒.Sub (single a * N) M

def Below (W : I → Finset F) (A : Set E) : Prop := ∀ N M, Apt W N → (∀ φ ∈ A, 𝓜.Takes φ N M) → 𝓒.Sub (W * N) M

def Above (W : I → Finset F) (A : Set E) : Prop := ∀ φ ∈ A, ∀ a, 𝓜.Mono φ a → 𝓒.Sub (single a) W

structure Fills (W : I → Finset F) (A : Set E) : Prop where
  below : 𝓜.Below W A
  above : 𝓜.Above W A

variable {𝓜}

theorem Above.copy (h : 𝓜.Above W A) (g : I → 𝔖) : 𝓜.Above (g • W) A := fun φ m a k => by simpa using (h φ m _ (𝓜.copy k g⁻¹)).copy g

theorem Above.takes (h : 𝓜.Above W A) (φ) (m : φ ∈ A) : 𝓜.Takes φ 1 W := (𝓜.exists_mono_separatedFamilies_single φ 1).imp fun a k => ⟨k.1, k.2, by simpa using h φ m a k.1⟩

theorem Above.mul (h : 𝓜.Above W A) (k : 𝓜.Above W' B) (d : Apt W W') : 𝓜.Above (W * W') (A + B) := by
  rintro _ ⟨φ, m, ψ, n, rfl⟩ c l
  obtain ⟨a, u, _⟩ := 𝓜.exists_mono_separatedFamilies_single φ W'
  obtain ⟨b, v, _⟩ := 𝓜.exists_mono_separatedFamilies_single ψ (single a)
  exact (𝓜.sub l (𝓜.mul u v)).trans (map_mul single a b ▸ ((k ψ n b v).mul_left (by apt) (by apt)).trans ((h φ m a u).mul_right ‹_› d))

namespace Below

theorem sub (h : 𝓜.Below W A) (k : 𝓜.Above W' A) : 𝓒.Sub W W' := by simpa using h 1 W' Apt.one.symm k.takes

theorem mono (h : 𝓜.Below W A) (l : A ⊆ B) : 𝓜.Below W B := fun N M a k => h N M a fun φ m => k φ (l m)

theorem of_mono (h : 𝓜.Mono φ a) (m : φ ∈ A) : 𝓜.Below (single a) A := fun _ _ d k =>
  have ⟨_, u, v, w⟩ := k φ m
  ((𝓜.sub h u).mul_right d v).trans w

theorem sup (h : 𝓜.Below W A) (k : 𝓜.Below W' A) : 𝓜.Below (W ⊔ W') A := fun N M d l =>
  sup_mul' W W' N ▸ (h N M (separatedFamilies_sup_left.1 d).1 l).sup (k N M (separatedFamilies_sup_left.1 d).2 l)

theorem finsetSup {ι : Type*} {s : Finset ι} {W : ι → I → Finset F} (h : ∀ i ∈ s, 𝓜.Below (W i) A) : 𝓜.Below (s.sup W) A :=
  Finset.sup_induction (p := (𝓜.Below · A)) (fun _ _ _ _ => .of_le fun _ => by simp) (fun _ a _ => a.sup) h

theorem _root_.Grand.Volume.Monos.Takes.copy (h : 𝓜.Takes φ N M) (g : I → 𝔖) : 𝓜.Takes φ (g • N) (g • M) :=
  have ⟨_, u, v, w⟩ := h
  ⟨_, 𝓜.copy u g, by simpa using v.copy g, by simpa using w.copy g⟩

theorem copy (h : 𝓜.Below W A) (g : I → 𝔖) : 𝓜.Below (g • W) A := fun N M d k => by
  simpa using (h _ _ (by simpa using d.copy g⁻¹) fun φ m => (k φ m).copy g⁻¹).copy g

theorem of_sub (h : 𝓜.Below W A) (l : 𝓒.Sub W' W) : 𝓜.Below W' A := fun N M d k =>
  have ⟨g, e, f⟩ := d.exists_copy W
  ((e W' le_rfl ▸ l.copy g : 𝓒.Sub W' _).mul_right d f).trans (h.copy g N M f k)

theorem mul (h : 𝓜.Below W A) (k : 𝓜.Below W' B) (d : Apt W W') : 𝓜.Below (W * W') (A + B) := fun N M c t => by
  obtain ⟨g, e, f⟩ := c.exists_copy (W ⊔ W')
  replace d := d.copy g
  rw [← e _ le_rfl, copy_mul', mul_assoc]
  refine h.copy g _ M (by apt) fun φ m => ?_
  obtain ⟨a, u, _⟩ := 𝓜.exists_mono_separatedFamilies_single φ (g • W' ⊔ N)
  refine ⟨a, u, by apt, ?_⟩
  rw [(show Apt (single a) (g • W') by apt).commute.left_comm]
  refine k.copy g _ M (by apt) fun ψ n => ?_
  obtain ⟨b, v, _⟩ := 𝓜.exists_mono_separatedFamilies_single ψ (single a ⊔ N)
  refine ⟨b, v, by apt, ?_⟩
  simpa only [map_mul, mul_assoc] using of_mono (𝓜.mul v u) (add_comm φ ψ ▸ Set.add_mem_add m n) N M (by rw [map_mul]; apt) t

end Below

namespace Fills

theorem sub (h : 𝓜.Fills W A) (k : 𝓜.Fills W' B) (l : A ⊆ B) : 𝓒.Sub W W' := (h.1.mono l).sub k.2

theorem copy (h : 𝓜.Fills W A) (g : I → 𝔖) : 𝓜.Fills (g • W) A := ⟨h.1.copy g, h.2.copy g⟩

theorem congr (h : 𝓜.Fills W A) (l : 𝓒.Sub W' W) (k : 𝓒.Sub W W') : 𝓜.Fills W' A := ⟨h.1.of_sub l, fun φ m a u => (h.2 φ m a u).trans k⟩

theorem of_mono (h : 𝓜.Mono φ a) : 𝓜.Fills (single a) {φ} := ⟨.of_mono h rfl, fun _ e _ k => 𝓜.sub k (e ▸ h)⟩

theorem one : 𝓜.Fills 1 0 := of_mono 𝓜.one

theorem mul (h : 𝓜.Fills W A) (k : 𝓜.Fills W' B) (d : Apt W W') : 𝓜.Fills (W * W') (A + B) := ⟨h.1.mul k.1 d, h.2.mul k.2 d⟩

theorem finsetSup {ι : Type*} {s : Finset ι} {W : ι → I → Finset F} {A : ι → Set E} (h : ∀ i ∈ s, 𝓜.Fills (W i) (A i)) : 𝓜.Fills (s.sup W) (⋃ i ∈ s, A i) :=
  ⟨.finsetSup fun i m => (h i m).1.mono (Set.subset_iUnion₂ (s := fun i _ => A i) i m), fun φ m a u =>
    have ⟨i, n, m⟩ := Set.mem_iUnion₂.1 m
    ((h i n).2 φ m a u).trans (.of_le (Finset.le_sup n))⟩

theorem sup (h : 𝓜.Fills W A) (k : 𝓜.Fills W' B) : 𝓜.Fills (W ⊔ W') (A ∪ B) :=
  ⟨(h.1.mono (by simp)).sup (k.1.mono (by simp)), fun φ m a u => m.elim (fun m => (h.2 φ m a u).trans (.of_le le_sup_left)) fun m => (k.2 φ m a u).trans (.of_le le_sup_right)⟩

theorem mono_mul (h : 𝓜.Fills W A) (u : 𝓜.Mono φ a) : 𝓜.Fills (single a * W) ({φ} + A) :=
  have ⟨g, d⟩ := Volume.exists_separatedFamilies_smul W (single a)
  have ⟨_, _, _, e⟩ := 𝓜.inv u
  ((of_mono u).mul (h.copy g) d.symm).congr ((h.sub (h.copy g) le_rfl).unit_mul e) (((h.copy g).sub h le_rfl).unit_mul e)

theorem of_small (k : 𝓜.Above W A) (h : ∃ᶠ Z in 𝓒.small, ∃ S, 𝓜.Below S A ∧ Apt S Z ∧ 𝓒.Sub W (S * Z)) : 𝓜.Fills W A := by
  have key (g : I → 𝔖) N M (d : Apt (g • W) (N ⊔ M)) (t : ∀ φ ∈ A, 𝓜.Takes φ N M) : 𝓒.Sub (g • W * N) M := .of_small <| h.mono fun Z ⟨S, s, c, l⟩ => by
    obtain ⟨j, e, f⟩ := d.exists_copy (g • S ⊔ g • Z)
    replace c := (c.copy g).copy j
    replace l := (l.copy g).copy j
    rw [e _ le_rfl, copy_mul', copy_mul'] at l
    refine ⟨j * g, ?_⟩
    rw [mul_smul]
    refine ⟨by apt, (l.mul_right (by apt) (by apt)).trans ?_⟩
    rw [(show Apt (j • g • Z) N by apt).commute.right_comm]
    exact ((s.copy g).copy j N M (by apt) t).mul_right (by apt) (by apt)
  refine ⟨fun N M d t => ?_, k⟩
  obtain ⟨g, c⟩ := Volume.exists_separatedFamilies_smul W (W ⊔ (N ⊔ M))
  have : 𝓒.Sub W (g • W) := by simpa using key 1 1 _ (by rw [one_smul]; apt) (k.copy g).takes
  exact (this.mul_right d (by apt)).trans (key g N M (by apt) t)

end Fills

end Monos

end Grand.Volume
