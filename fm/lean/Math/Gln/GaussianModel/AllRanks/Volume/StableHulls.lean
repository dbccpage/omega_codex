import Gln.GaussianModel.AllRanks.Volume.Hull

noncomputable section

namespace Grand.Volume

open GaussianFoundations.Laurent QuaternionForms Variety Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {M M' N N' P U V Z : I → Finset F} {κ : I → ℝ} {Λ c : ℝ} {a b q y : I → F}

structure Apt (M N : I → Finset F) : Prop where
  out (n : I) : Sep (M n) (N n)

def single : (I → F) →* I → Finset F := Finset.singletonMonoidHom.compLeft I

@[simp] theorem single_apply (a : I → F) (n) : single a n = {a n} := rfl

@[simp] theorem copy_single (g : I → 𝔖) (a : I → F) : g • single a = single (g • a) := by ext1; simp

@[simp] theorem copy_mul' (g : I → 𝔖) (M N : I → Finset F) : g • (M * N) = g • M * g • N := funext fun _ => copy_mul ..

@[simp] theorem copy_sup (g : I → 𝔖) (M N : I → Finset F) : g • (M ⊔ N) = g • M ⊔ g • N := funext fun _ => Finset.smul_finset_union

theorem sup_mul' (M M' N : I → Finset F) : (M ⊔ M') * N = M * N ⊔ M' * N := funext fun _ => Finset.union_mul

theorem mul_sup' (N M M' : I → Finset F) : N * (M ⊔ M') = N * M ⊔ N * M' := funext fun _ => Finset.mul_union

theorem one_le_copy (h : 1 ≤ Z) (g : I → 𝔖) : 1 ≤ g • Z := fun n =>
  Finset.one_subset.2 (Finset.mem_smul_finset.2 ⟨1, Finset.one_subset.1 (h n), smul_one _⟩)

theorem le_mul_of_one (h : 1 ≤ Z) (M : I → Finset F) : M ≤ M * Z := fun n => Finset.subset_mul_left _ (Finset.one_subset.1 (h n))

@[simp] theorem separatedFamilies_sup_left : Apt (M ⊔ M') N ↔ Apt M N ∧ Apt M' N :=
  ⟨fun h => ⟨⟨fun n => (sep_union.1 (h.1 n)).1⟩, ⟨fun n => (sep_union.1 (h.1 n)).2⟩⟩, fun h => ⟨fun n => sep_union.2 ⟨h.1.1 n, h.2.1 n⟩⟩⟩

@[symm] theorem Apt.symm (h : Apt M N) : Apt N M := ⟨fun n => (h.1 n).symm⟩

@[simp] theorem separatedFamilies_sup_right : Apt N (M ⊔ M') ↔ Apt N M ∧ Apt N M' :=
  ⟨fun h => (separatedFamilies_sup_left.1 h.symm).imp .symm .symm, fun h => (separatedFamilies_sup_left.2 (h.imp .symm .symm)).symm⟩

namespace Apt

theorem one : Apt 1 N := ⟨by simp [Sep]⟩

theorem bot : Apt ⊥ N := ⟨by simp [Sep]⟩

theorem mono (h : Apt M N) (l : M' ≤ M) : Apt M' N := ⟨fun n s m => h.1 n s (l n m)⟩

theorem sup (h : Apt M N) (k : Apt M' N) : Apt (M ⊔ M') N := separatedFamilies_sup_left.2 ⟨h, k⟩

theorem mul (h : Apt M N) (k : Apt M' N) : Apt (M * M') N := ⟨fun n => (h.1 n).mul (k.1 n)⟩

theorem copy (h : Apt M N) (g : I → 𝔖) : Apt (g • M) (g • N) := ⟨fun n => (h.1 n).copy _⟩

theorem commute (h : Apt M N) : Commute M N := funext fun n => (h.1 n).commute

theorem exists_copy (h : Apt M N) (U : I → Finset F) : ∃ g : I → 𝔖, (∀ M' ≤ M, g • M' = M') ∧ Apt (g • U) N := by
  choose g a b using fun n => (h.1 n).exists_copy (U n)
  exact ⟨g, fun _ l => funext fun n => copy_eq fun s m => a n s (l n m), ⟨b⟩⟩

end Apt

theorem exists_separatedFamilies_smul (U N : I → Finset F) : ∃ g : I → 𝔖, Apt (g • U) N := (Apt.one.exists_copy U).imp fun _ h => h.2

macro "apt" : tactic => `(tactic| focus ((try simp only [copy_sup, separatedFamilies_sup_left, separatedFamilies_sup_right] at *); (try casesm* _ ∧ _); and_intros <;>
  ((repeat' with_reducible first | assumption | exact Apt.one | apply Apt.mul | apply Apt.sup) <;>
    (apply Apt.symm; repeat' with_reducible first | assumption | exact Apt.symm ‹_› | exact Apt.one | apply Apt.mul | apply Apt.sup) <;> fail "apt failed")))

theorem Sep.tail_copy_mul {S T : Finset F} {g : 𝔖} (h : Sep S T) (k : Sep (g • S) T) : tail K Λ (g • S * T) = tail K Λ (S * T) := by
  obtain ⟨j, a, b⟩ := (sep_iff.1 h).exists_glue (g := g) (h := 1)
    (pi_apart.2 fun s => .symm (pi_apart.2 fun t => by simpa using (k _ (Finset.smul_mem_smul_finset s.2) t t.2).symm))
  rw [← tail_copy j (S * T), copy_mul, copy_eq (S := T) fun t m => by simpa using congrFun b ⟨t, m⟩]
  congr 2; exact Finset.image_congr fun s m => (congrFun a ⟨s, m⟩).symm

theorem tail_le_norm_add {S T : Finset F} {y : F} (l : sp K S ≤ sp K T ⊔ ideal K y) : tail K Λ S ≤ ‖y‖ + tail K Λ T := by
  unfold tail; linarith [excess_triangle (K := K) (Λ := Λ) (S : Set F) T ∅, excess_le_norm (Λ := Λ) (span_le.1 l)]

theorem hull_smul_mono_perm {S T : Finset F} (h : sp K S ≤ sp K T) (g : 𝔖) : sp K (g • S) ≤ sp K (g • T) :=
  finsetSpan_le.2 <| Finset.forall_mem_image.2 fun s m => by
    rw [sp, Finset.coe_smul_finset]
    exact map_mem_span (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom F g) (by simp) (h (subset_span m))

theorem hull_mul_le_sup_ideal {S T U : Finset F} {y : F} (l : sp K S ≤ sp K T ⊔ ideal K y) (a : Sep S U) (b : Sep T U) (d : Sep {y} U) :
    sp K (S * U) ≤ sp K (T * U) ⊔ ideal K y := finsetSpan_le.2 <| Finset.forall_mem_image₂.2 fun s m u k => by
  obtain ⟨x, v, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (l (subset_span m))
  obtain ⟨g, f, z⟩ := (sep_union.2 ⟨sep_union.2 ⟨a, b⟩, d⟩).exists_copy {x}
  replace v := hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa using v)) g
  rw [copy_eq (S := T) fun s m => f s (by simp [m])] at v
  rw [← f s (by simp [m]), ← e, smul_add, add_mul]
  exact Submodule.add_mem_sup (hull_mul_le_of_sep v z b (subset_span (Finset.mul_mem_mul (by simp) k))) (by simp [f y, mul_assoc])

variable (K 𝒰) in
structure Reads (t : (I → Finset F) → ℝ → ℝ) (P : I → Finset F) (κ : I → ℝ) (N : I → Finset F) : Prop where
  pos (n : I) : 0 < κ n
  apart : Apt N P
  tendsto {Λ : ℝ} : 0 < Λ → Tendsto (fun n => tail K (Λ * κ n) (N n * P n)) 𝒰 (𝓝 (t N Λ))

variable (K 𝒰) in
def Parts (t : (I → Finset F) → ℝ → ℝ) (P : I → Finset F) (κ : I → ℝ) (N : I → Finset F) : Prop :=
  ∀ (X : I → Submodule Kᵐᵒᵖ F) c, Tendsto (fun n => corank K (N n * P n) (X n) / κ n) 𝒰 (𝓝 c) →
    ∃ Y : I → Finset F, (∀ n, sp K (Y n) ≤ sp K (N n * P n) ⊓ X n) ∧ ∀ Λ > 0, t N Λ ≤ t Y Λ + c / Λ

variable (K F 𝒰) in
structure Counter where
  tail : (I → Finset F) → ℝ → ℝ
  Bounded : (I → Finset F) → Prop
  tight {N : I → Finset F} : Bounded N → ∃ Λ > 0, tail N Λ < 1
  bases {s : Set (I → Finset F)} : s.Countable → ∃ P κ, 1 ≤ P ∧ (∀ (g : I → 𝔖) M, Apt M (g • P) → ∀ Λ > 0, tail (M * g • P) Λ ≤ tail M Λ) ∧
    ∀ N ∈ s, Reads K 𝒰 tail P κ N ∧ (Bounded N → Parts K 𝒰 tail P κ N)

namespace Counter

variable (𝓒 : Counter K F 𝒰)

theorem exists_reads (l : List (I → Finset F)) : ∃ P κ, l.Forall (Reads K 𝒰 𝓒.tail P κ) :=
  have ⟨P, κ, _, _, h⟩ := 𝓒.bases l.finite_toSet.countable
  ⟨P, κ, List.forall_iff_forall_mem.2 fun N m => (h N m).1⟩

section

variable (p : 0 < Λ)
include p

theorem tail_nonneg (M) : 0 ≤ 𝓒.tail M Λ := have ⟨_, _, a⟩ := 𝓒.exists_reads [M]; ge_of_tendsto' (a.tendsto p) (by simp)

theorem tail_le_one (M) : 𝓒.tail M Λ ≤ 1 := have ⟨_, _, a⟩ := 𝓒.exists_reads [M]; le_of_tendsto' (a.tendsto p) (by simp)

theorem tail_bot : 𝓒.tail ⊥ Λ = 0 := have ⟨_, _, a⟩ := 𝓒.exists_reads [⊥]; tendsto_nhds_unique (a.tendsto p) (by simp)

theorem tail_le_add (t : Tendsto (‖y ·‖) 𝒰 (𝓝 c)) (h : ∀ᶠ n in 𝒰, sp K (M n) ≤ sp K (N n) ⊔ ideal K (y n)) : 𝓒.tail M Λ ≤ c + 𝓒.tail N Λ := by
  obtain ⟨P, κ, a, b, d⟩ := 𝓒.exists_reads [M, N, single y]
  refine le_of_tendsto_of_tendsto (a.tendsto p) (t.add (b.tendsto p)) (h.mono fun n l => tail_le_norm_add ?_)
  exact hull_mul_le_sup_ideal l (a.apart.1 n) (b.apart.1 n) (d.apart.1 n)

theorem tail_mono (h : ∀ᶠ n in 𝒰, sp K (M n) ≤ sp K (N n)) : 𝓒.tail M Λ ≤ 𝓒.tail N Λ := by
  simpa using 𝓒.tail_le_add p (y := 0) (c := 0) (M := M) (N := N) (by simp) (by simpa)

theorem tail_le_of_le (h : M ≤ N) : 𝓒.tail M Λ ≤ 𝓒.tail N Λ := 𝓒.tail_mono p (.of_forall fun n => finsetSpan_mono (h n))

theorem tail_submodular (h : U ≤ M ⊔ N) (k : V ≤ M ⊓ N) : 𝓒.tail U Λ + 𝓒.tail V Λ ≤ 𝓒.tail M Λ + 𝓒.tail N Λ := by
  obtain ⟨P, κ, u, v, a, b⟩ := 𝓒.exists_reads [U, V, M, N]
  refine le_of_tendsto_of_tendsto' ((u.tendsto p).add (v.tendsto p)) ((a.tendsto p).add (b.tendsto p)) fun n => Volume.tail_submodular (mul_pos p (a.pos n)) ?_ ?_
  · rw [← finsetSpan_union, ← Finset.union_mul]; gcongr; exact h n
  · rw [le_inf_iff] at k ⊢; constructor <;> gcongr; exacts [k.1 n, k.2 n]

theorem tail_copy (g : I → 𝔖) (M) : 𝓒.tail (g • M) Λ = 𝓒.tail M Λ :=
  have ⟨_, _, a, b⟩ := 𝓒.exists_reads [M, g • M]
  tendsto_nhds_unique ((b.tendsto p).congr fun n => (a.apart.1 n).tail_copy_mul (b.apart.1 n)) (a.tendsto p)

theorem tail_single_mul (q : I → F) (M) : 𝓒.tail (single q * M) Λ ≤ 𝓒.tail M Λ :=
  have ⟨_, _, a, b⟩ := 𝓒.exists_reads [single q * M, M]
  le_of_tendsto_of_tendsto' (a.tendsto p) (b.tendsto p) fun n => by simp [Finset.singleton_mul, smul_mul_assoc, tail_smul_le]

theorem tail_add_le (z : ∀ n, ∀ s ∈ M n, q n * s = 0) (N) : 𝓒.tail M Λ + 𝓒.tail (single q * N) Λ ≤ 𝓒.tail (M ⊔ N) Λ := by
  obtain ⟨P, κ, a, b, u⟩ := 𝓒.exists_reads [M, single q * (M ⊔ N), M ⊔ N]
  grw [𝓒.tail_le_of_le p (show single q * N ≤ single q * (M ⊔ N) by simp [mul_sup'])]
  refine le_of_tendsto_of_tendsto' ((a.tendsto p).add (b.tendsto p)) (u.tendsto p) fun n => ?_
  rw [Pi.mul_apply, mul_assoc, single_apply, Finset.singleton_mul]
  exact Volume.tail_add_le (mul_pos p (a.pos n)) (by gcongr; simp) (Finset.forall_mem_image₂.2 fun s m _ _ => by simp [← mul_assoc, z n s m])

theorem le_tail_mul [Serves K F] (t : Tendsto (‖q ·‖) 𝒰 (𝓝 c)) (h : Apt (single q) M) : c * 𝓒.tail M Λ ≤ 𝓒.tail (single q * M) Λ := by
  obtain ⟨P, κ, a, b, d⟩ := 𝓒.exists_reads [M, single q * M, single q]
  refine le_of_tendsto_of_tendsto' (t.mul (a.tendsto p)) (b.tendsto p) fun n => ?_
  simpa [Finset.singleton_mul, smul_mul_assoc] using le_tail_smul (K := K) (q := q n) (mul_pos p (a.pos n)) ((h.symm.mul d.apart.symm).symm.1 n)

end

def StableHullLe (M N : I → Finset F) : Prop := ∀ Λ > 0, 𝓒.tail (M ⊔ N) Λ ≤ 𝓒.tail N Λ

def Sub (M M' : I → Finset F) : Prop := ∀ N, Apt M N → Apt M' N → 𝓒.StableHullLe (M * N) (M' * N)

def small : Filter (I → Finset F) :=
  𝓟 (Set.Ici 1) ⊓ ⨅ (M) (Λ > 0) (ε > 0), 𝓟 {Z | ∀ g : I → 𝔖, Apt M (g • Z) → 𝓒.tail (M * g • Z) Λ ≤ 𝓒.tail M Λ + ε}

theorem tendsto_small {J : Type*} {l : Filter J} {Z : J → I → Finset F} : Tendsto Z l 𝓒.small ↔ (∀ᶠ j in l, 1 ≤ Z j) ∧
    ∀ M, ∀ Λ > 0, ∀ ε > 0, ∀ᶠ j in l, ∀ g : I → 𝔖, Apt M (g • Z j) → 𝓒.tail (M * g • Z j) Λ ≤ 𝓒.tail M Λ + ε := by
  simp only [small, tendsto_inf, tendsto_iInf, tendsto_principal]; rfl

variable {𝓒}

namespace StableHullLe

theorem of_le (h : M ≤ N) : 𝓒.StableHullLe M N := by simp [StableHullLe, h]

theorem tail_le (h : 𝓒.StableHullLe M N) (p : 0 < Λ) : 𝓒.tail M Λ ≤ 𝓒.tail N Λ := (𝓒.tail_le_of_le p le_sup_left).trans (h Λ p)

theorem trans (h : 𝓒.StableHullLe M N) (k : 𝓒.StableHullLe N U) : 𝓒.StableHullLe M U := fun Λ p => by
  linarith [h Λ p, k Λ p, 𝓒.tail_submodular p (U := M ⊔ U) (V := N) (M := M ⊔ N) (N := N ⊔ U) (by order) (by order)]

theorem sup (h : 𝓒.StableHullLe M U) (k : 𝓒.StableHullLe N U) : 𝓒.StableHullLe (M ⊔ N) U := fun Λ p => by
  linarith [h Λ p, k Λ p, 𝓒.tail_submodular p (U := M ⊔ N ⊔ U) (V := U) (M := M ⊔ U) (N := N ⊔ U) (by order) (by order)]

end StableHullLe

theorem le_copy (g : I → 𝔖) : 𝓒.StableHullLe (g • M) (g • N) ↔ 𝓒.StableHullLe M N := forall₂_congr fun _ p => by rw [← copy_sup, 𝓒.tail_copy p, 𝓒.tail_copy p]

namespace Sub

theorem le (h : 𝓒.Sub M N) : 𝓒.StableHullLe M N := by simpa using h 1 Apt.one.symm Apt.one.symm

theorem of_fresh (U) (h : ∀ N, Apt M N → Apt M' N → Apt U N → 𝓒.StableHullLe (M * N) (M' * N)) : 𝓒.Sub M M' := fun N a b => by
  obtain ⟨g, e, u⟩ := (a.sup b).exists_copy U
  have f {X} (l : X ≤ M ⊔ M') : g⁻¹ • X = X := inv_smul_eq_iff.2 (e X l).symm
  rw [← le_copy g⁻¹, copy_mul', copy_mul', f le_sup_left, f le_sup_right]
  exact h _ (f le_sup_left ▸ a.copy _) (f le_sup_right ▸ b.copy _) (by simpa using u.copy g⁻¹)

theorem of_ideal (t : Tendsto (‖y ·‖) 𝒰 (𝓝 0)) (h : ∀ᶠ n in 𝒰, sp K (M n) ≤ sp K (M' n) ⊔ ideal K (y n)) : 𝓒.Sub M M' :=
  of_fresh (single y) fun N a b d Λ p => by
    refine (𝓒.tail_le_add p t (h.mono fun n l => ?_)).trans (zero_add _).le
    exact (finsetSpan_union ..).trans_le (sup_le (hull_mul_le_sup_ideal l (a.1 n) (b.1 n) (d.1 n)) le_sup_left)

theorem of_span (h : ∀ᶠ n in 𝒰, sp K (M n) ≤ sp K (M' n)) : 𝓒.Sub M M' := of_ideal (y := 0) (by simp) (by simpa)

theorem of_le (h : M ≤ N) : 𝓒.Sub M N := of_span (.of_forall fun n => finsetSpan_mono (h n))

@[refl] theorem refl (M) : 𝓒.Sub M M := of_le le_rfl

theorem trans (h : 𝓒.Sub M N) (k : 𝓒.Sub N U) : 𝓒.Sub M U := of_fresh N fun V a b c => (h V a c).trans (k V c b)

instance : IsTrans _ 𝓒.Sub := ⟨fun _ _ _ => trans⟩

theorem sup (h : 𝓒.Sub M U) (k : 𝓒.Sub N U) : 𝓒.Sub (M ⊔ N) U := fun V a b => sup_mul' M N V ▸ (h V (separatedFamilies_sup_left.1 a).1 b).sup (k V (separatedFamilies_sup_left.1 a).2 b)

theorem finsetSup {ι : Type*} {s : Finset ι} {M : ι → I → Finset F} (h : ∀ i ∈ s, 𝓒.Sub (M i) U) : 𝓒.Sub (s.sup M) U :=
  Finset.sup_induction (p := (𝓒.Sub · U)) (of_le bot_le) (fun _ a _ => a.sup) h

theorem copy (h : 𝓒.Sub M M') (g : I → 𝔖) : 𝓒.Sub (g • M) (g • M') := fun N a b =>
  (le_copy g⁻¹).1 (by simpa using h _ (by simpa using a.copy g⁻¹) (by simpa using b.copy g⁻¹))

theorem mul_right (h : 𝓒.Sub M M') (a : Apt M Z) (b : Apt M' Z) : 𝓒.Sub (M * Z) (M' * Z) :=
  of_fresh (M ⊔ M') fun N _ _ c => by simpa only [mul_assoc] using h (Z * N) (by apt) (by apt)

theorem mul_left (h : 𝓒.Sub M M') (a : Apt M Z) (b : Apt M' Z) : 𝓒.Sub (Z * M) (Z * M') := a.commute ▸ b.commute ▸ h.mul_right a b

theorem unit_mul (h : 𝓒.Sub M M') (e : b * a = 1) : 𝓒.Sub (single a * M) (single a * M') := of_fresh (M ⊔ M') fun N _ _ c Λ p => by
  grw [mul_assoc, mul_assoc, ← mul_sup', 𝓒.tail_single_mul p a (_ ⊔ _), h N (by apt) (by apt) Λ p, ← 𝓒.tail_single_mul p b (single a * _), ← mul_assoc, ← map_mul, e]
  simp

theorem of_small (h : ∃ᶠ Z in 𝓒.small, ∃ g : I → 𝔖, Apt M' (g • Z) ∧ 𝓒.Sub M (M' * g • Z)) : 𝓒.Sub M M' :=
  fun N a b Λ p => le_of_forall_pos_le_add fun ε e => by
    have t := 𝓒.tendsto_small.1 tendsto_id
    obtain ⟨Z, ⟨g, c, l⟩, o, s⟩ := (h.and_eventually (t.1.and (t.2 (M' * N) Λ p ε e))).exists
    obtain ⟨j, f, d⟩ := (a.sup b).exists_copy (g • Z)
    replace c := c.copy j
    replace l := l.copy j
    simp only [copy_mul', f M le_sup_left, f M' le_sup_right, smul_smul, id] at c d l s o
    refine (((l.sup (of_le (le_mul_of_one (one_le_copy o _) _))) N (a.sup b) (b.mul d)).tail_le p).trans' (sup_mul' M M' N ▸ le_rfl) |>.trans ?_
    rw [d.commute.right_comm]; exact s _ (c.mul d.symm)

theorem of_base (o : 1 ≤ P) (h : ∀ (g : I → 𝔖) M, Apt M (g • P) → ∀ Λ > 0, 𝓒.tail (M * g • P) Λ ≤ 𝓒.tail M Λ) (a : Apt M P) : 𝓒.Sub (M * P) M :=
  of_small <| (𝓒.tendsto_small (l := pure ()) (Z := fun _ => P)).2 ⟨o, fun M Λ p _ e g a => le_add_of_le_of_nonneg (h g M a Λ p) e.le⟩ |>.frequently <|
    .of_forall fun _ => ⟨1, by simpa using ⟨a, refl _⟩⟩

end Sub

end Counter

end Grand.Volume
