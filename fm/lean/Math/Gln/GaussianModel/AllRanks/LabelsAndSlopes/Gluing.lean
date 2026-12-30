import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ColouredNets
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Product
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.NearUnits

namespace Grand.Label
open Limit Real Set
variable {P X : Type} [Divisors P] [NormedAddCommGroup X] {ι : Type*} {R : ι → ℝ} (g : P → X) (S : Set P)

structure Separation (E : P → ℝ) where
  bounded : Bornology.IsBounded (g '' S)
  y : P → ℝ
  tame : Tame y
  (size radius : ℝ)
  radius_pos : 0 < radius
  out : ∀ δ ∈ Ioc 0 radius, ∀ a ∈ S, ∃ K, IsConvex K ∧ SizeLE K (size * (1 + |log δ|)) ∧
    ∀ p ∈ S, (dist (g p) (g a) ≤ δ → K p + y p = 0) ∧ (3 * δ ≤ dist (g p) (g a) → K p + y p + E p ≤ 0)

structure Cells where
  δ : ℕ → ℝ
  pos (j) : 0 < δ j
  small : Negligible Nat.cast δ
  centres : ℕ → Finset P
  mem {j a} : a ∈ centres j → a ∈ S
  glue {F : ℕ → P → P → ℝ} {B : ℝ} : (∀ j, ∀ a ∈ S, (IsConvex fun p => F j a p + B * majorant p) ∧ SizeLE (F j a) B) →
    ∃ V, BoundedTame Nat.cast V ∧ ∀ j, ∀ a ∈ centres j, ∀ p ∈ S, dist (g p) (g a) ≤ δ j → V j p = F j a p

variable {g S} {S' : Set P} {E E' w : P → ℝ} {B J : ℝ}

theorem negligible_exp : Negligible Nat.cast fun j : ℕ => exp (-j) := by simpa using negligible_exp_neg .self (Nat.cast_nonneg (α := ℝ)) one_pos

namespace Cells
variable (C : Cells g S)

def cell (j : ℕ) (a : P) : Set P := {p ∈ S | dist (g p) (g a) ≤ C.δ j}

def union (j : ℕ) : Set P := {p | ∃ a ∈ C.centres j, p ∈ C.cell j a}

theorem exists_const (h : ∀ a ∈ S, |w a| ≤ B) :
    ∃ W : ℕ → P → ℝ, (BoundedTame Nat.cast fun j p => W j p * majorant p) ∧ ∀ j, ∀ a ∈ C.centres j, ∀ p ∈ C.cell j a, W j p = w a := by
  obtain ⟨V, t, e⟩ := C.glue (F := fun _ a p => w a * majorant p) (B := B) fun _ a ha =>
    ⟨(isConvex_majorant.const_mul (by linarith [neg_abs_le (w a), h a ha])).congr fun _ => add_mul ..,
      (sizeLE_majorant.mul_left _).mono (by simpa using h a ha)⟩
  exact ⟨fun j p => V j p / majorant p, t.congr fun j p => (div_mul_cancel₀ _ (majorant_pos p).ne').symm,
    fun j a ha p hp => (div_eq_iff (majorant_pos p).ne').2 (e j a ha p hp.1 hp.2)⟩

theorem exists_split (j : ℕ) : ∃ χ : P → P → ℝ, (∀ a, Tame fun p => χ a p * majorant p) ∧
    ∀ p ∈ C.union j, ∑ a ∈ C.centres j, χ a p = 1 ∧ ∀ a, χ a p ≠ 0 → p ∈ C.cell j a := by
  classical
  choose W t e using fun a : P => C.exists_const (w := fun b => if a = b then 1 else 0) (B := 1) fun b _ => by split_ifs <;> simp
  exact ⟨(W · j), fun a => (t a).tame j, fun p ⟨b, hb, hp⟩ => by simpa [e _ j b hb p hp] using ⟨hb, hp⟩⟩

end Cells

namespace Separation

def mono (σ : Separation g S E) (s : S' ⊆ S) (hJ : 0 ≤ J) (l : ∀ p ∈ S', E' p ≤ J * E p) : Separation g S' E' where
  bounded := σ.bounded.subset (image_mono s)
  y p := J * σ.y p
  tame := σ.tame.mul J
  size := J * σ.size
  radius := σ.radius
  radius_pos := σ.radius_pos
  out δ hδ a ha := by
    obtain ⟨K, c, b, h⟩ := σ.out δ hδ a (s ha)
    refine ⟨_, c.const_mul hJ, (b.const_mul hJ).mono (mul_assoc ..).ge, fun p hp => ⟨fun d => ?_, fun d => ?_⟩⟩
    · rw [← mul_add, (h p (s hp)).1 d, mul_zero]
    · linarith [l p hp, mul_le_mul_of_nonneg_left ((h p (s hp)).2 d) hJ]

theorem glue (σ : Separation g S majorant) {δ : ι → ℝ} (hδ : ∀ i, δ i ∈ Ioc 0 σ.radius) (b : Bounded R fun i => log (δ i)) {A : ι → Finset P}
    (sub : ∀ i, ∀ a ∈ A i, a ∈ S) (far : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, a ≠ b → 4 * δ i ≤ dist (g a) (g b)) {F : ι → P → P → ℝ}
    (hF : ∀ i, ∀ a ∈ S, IsConvex (F i a) ∧ SizeLE (F i a) B ∧ ∀ p, 0 ≤ F i a p) : ∃ V, BoundedTame R V ∧
      ∀ i, ∀ p ∈ S, (∀ a ∈ A i, dist (g p) (g a) ≤ δ i → V i p = F i a p) ∧ (V i p ≠ 0 → ∃ a ∈ A i, dist (g p) (g a) ≤ 3 * δ i) := by
  classical
  choose! K cK sK hK using fun i a ha => σ.out _ (hδ i) a (sub i a ha)
  choose cF sF pF using fun i a ha => hF i a (sub i a ha)
  let W (i) (h : (A i).Nonempty) (p) := (A i).sup' h fun a => F i a p + B * K i a p
  refine ⟨fun i p => if h : (A i).Nonempty then max (W i h p + B * σ.y p) 0 else 0, ?_, fun i p hp => ?_⟩
  · refine .by_cases (fun i => (A i).Nonempty) ?_ (BoundedTame.zero.congr fun i p => by simp [i.2])
    refine (((BoundedTame.of_convex (u := fun i : {i // (A i).Nonempty} => W i i.2) (fun i => ?_) ?_).add (σ.tame.mul B).bounded).max .zero).congr
      fun i p => by simp [i.2]
    · exact .sup' _ fun a ha => (cF i a ha).add ((cK i a ha).const_mul (sF i a ha).nonneg)
    refine ⟨_, ((Bounded.const B).add ((Bounded.const B).mul ((Bounded.const σ.size).mul ((Bounded.const 1).add b.abs)))).comp Subtype.val, fun i p => ?_⟩
    obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup' i.2 fun a => F i a p + B * K i a p
    exact (congrArg _ e).trans_le ((sF i a ha).add ((sK i a ha).const_mul (sF i a ha).nonneg) p)
  have neg (a) (ha : a ∈ A i) (d : 3 * δ i ≤ dist (g p) (g a)) : F i a p + B * K i a p ≤ -(B * σ.y p) := by
    linarith [(sF i a ha).le p, mul_le_mul_of_nonneg_left ((hK i a ha p hp).2 d) (sF i a ha).nonneg]
  dsimp only
  split_ifs with h
  swap; · exact ⟨fun a ha => (h ⟨a, ha⟩).elim, fun z => (z rfl).elim⟩
  refine ⟨fun a ha d => ?_, fun z => ?_⟩
  · have e := congrArg (B * ·) ((hK i a ha p hp).1 d)
    have : W i h p = F i a p + B * K i a p := by
      refine le_antisymm (Finset.sup'_le _ _ fun b hb => ?_) (Finset.le_sup' (fun a => F i a p + B * K i a p) ha)
      obtain rfl | ne := eq_or_ne a b; · rfl
      linarith [neg b hb (by linarith [far i a ha b hb ne, dist_triangle_left (g a) (g b) (g p)]), pF i a ha p]
    rw [max_eq_left] <;> linarith [pF i a ha p]
  · contrapose! z
    exact max_eq_right (le_neg_iff_add_nonpos_right.1 (Finset.sup'_le _ _ fun a ha => neg a ha (z a ha).le))

theorem exists_cells [NormedSpace ℝ X] [FiniteDimensional ℝ X] (σ : Separation g S majorant) :
    ∃ (Γ : Type) (_ : Fintype Γ) (C : Γ → Cells g S) (ψ : Γ → ℕ → P → ℝ), (∀ γ, BoundedTame Nat.cast fun j p => ψ γ j p * majorant p) ∧
      (∀ γ j, ∀ p ∈ S, ψ γ j p ≠ 0 → p ∈ (C γ).union j) ∧ ∀ j, ∀ p ∈ S, ∃ γ, ψ γ j p = 1 := by
  obtain ⟨Γ, _, nets⟩ := exists_nets σ.bounded 12
  have r := σ.radius_pos
  let δ (j : ℕ) := σ.radius / 3 * exp (-j)
  have pos (j) : 0 < δ j := by positivity
  have le (j) : 3 * δ j ≤ σ.radius := by linarith [show δ j ≤ σ.radius / 3 from mul_le_of_le_one_right (by positivity) (by simp)]
  have b : Bounded Nat.cast fun j => log (δ j) := ((Bounded.const (log (σ.radius / 3))).add Bounded.self.neg).congr fun j => by
    rw [log_mul (by positivity) (exp_ne_zero _), log_exp]
  choose A sub far cover using fun j => nets _ (pos j)
  choose V tV hV using fun γ => σ.glue (fun j => ⟨pos j, by linarith [pos j, le j]⟩) b (sub · γ)
    (fun j a ha b hb ne => by linarith [far j γ a ha b hb ne, pos j]) fun _ _ _ => ⟨isConvex_majorant, sizeLE_majorant, fun p => (majorant_pos p).le⟩
  refine ⟨Γ, ‹_›, fun γ => ⟨fun j => 3 * δ j, fun j => by linarith [pos j], (Bounded.const _).mul_negligible ((Bounded.const _).mul_negligible negligible_exp),
    (A · γ), sub _ γ _, fun {F B} h => ?_⟩, fun γ j p => V γ j p / majorant p, fun γ => (tV γ).congr fun j p => (div_mul_cancel₀ _ (majorant_pos p).ne').symm,
    fun γ j p hp z => ((hV γ j p hp).2 (div_ne_zero_iff.1 z).1).imp fun a h => ⟨h.1, hp, h.2⟩,
    fun j p hp => (cover j p hp).imp fun γ ⟨a, ha, d⟩ => (div_eq_one_iff_eq (majorant_pos p).ne').2 ((hV γ j p hp).1 a ha d)⟩
  obtain ⟨W, t, e⟩ := σ.glue (δ := fun j => 3 * δ j) (fun j => ⟨by linarith [pos j], le j⟩)
    (((Bounded.const (log 3)).add b).congr fun j => (log_mul three_ne_zero (pos j).ne').symm) (sub · γ)
    (fun j a ha b hb ne => by linarith [far j γ a ha b hb ne])
    fun j a ha => ⟨(h j a ha).1, (h j a ha).2.add (sizeLE_majorant.mul_left B), fun p => neg_le_iff_add_nonneg.1 ((h j a ha).2.neg_le p)⟩
  exact ⟨_, t.sub (tame_majorant.mul B).bounded, fun j a ha p hp d => sub_eq_of_eq_add ((e j p hp).1 a ha d)⟩

end Separation
end Grand.Label
