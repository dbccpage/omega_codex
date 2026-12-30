import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.FockAnticommutation

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Finset Filter Topology
open Newton (tw idx)
open Norm (Size by₁)

variable {n d : ℕ} {e : Bool} {w w' : ExteriorFockSpace (Idx n)} {c c' t : ℝ} {B B' : Set (Bool × (Period n → ℂ))} {S : Set (Idx n → ℂ)}

def covec (e : Bool) (k : Period n → ℂ) : Idx n → ℂ := bif e then Sum.elim 0 fun a => tw true (k a) else Sum.elim k 0

def hook (e : Bool) (v : Period n → ℂ) : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ a, tw e (v a) • (contract (idx e a)).toLinearMap

theorem hook_apply (v) : hook e v w = ∑ a, tw e (v a) • contract (idx e a) w := by simp [hook, -Fintype.sum_sum_type]

theorem by₁_covec (k) : by₁ (covec e k) w = ∑ a, tw e (k a) • wedge (idx e a) w := by
  rw [Norm.by₁_apply, Fintype.sum_sum_type]; cases e <;> simp [covec, tw, idx, -Fintype.sum_sum_type]

theorem hook_smul (z : ℂ) (v) : hook e (z • v) w = tw e z • hook e v w := by simp only [hook_apply, Pi.smul_apply, smul_eq_mul, map_mul, smul_sum, mul_smul]

theorem hook_hook (s u v) : hook s u (hook e v w) = -hook e v (hook s u w) := by
  simp only [hook_apply (w := hook _ _ _)]; simp only [hook_apply, map_sum, map_smul, smul_sum, ← sum_neg_distrib]
  rw [sum_comm]; congr! 2; rw [ExteriorFockSpace.contract_contract, smul_comm]; simp only [smul_neg]

theorem hook_by₁ (s k v) : hook s v (by₁ (covec e k) w) = (if s = e then tw e (k ⬝ᵥ v) else 0) • w - by₁ (covec e k) (hook s v w) := by
  rw [eq_sub_iff_add_eq, hook_apply, by₁_covec, by₁_covec, hook_apply]
  simp only [map_sum, map_smul, smul_sum]
  rw [sum_comm]
  simp only [← sum_add_distrib, smul_comm (tw s (v _)) (tw e (k _)), ← smul_add, ExteriorFockSpace.contract_wedge]
  cases s <;> cases e <;> simp [idx, dotProduct, sum_smul, mul_smul, -Fintype.sum_sum_type]

theorem degree_hook (h : HasDegree (d + 1) w) (e v) : HasDegree d (hook e v w) := fun s ne => by
  rw [hook_apply, Finset.sum_apply]
  refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  rw [ExteriorFockSpace.contract_apply]; split_ifs with m; exacts [rfl, mul_eq_zero_of_right _ (h _ (by simpa [m]))]

def Words (B : Set (Bool × (Period n → ℂ))) : ℕ → ExteriorFockSpace (Idx n) → ℝ → Prop
  | 0, w, c => ‖w ∅‖ ≤ c
  | d + 1, w, c => ∀ q ∈ B, Words B d (hook q.1 q.2 w) c

namespace Words

theorem mono (h : Words B d w c) (s : B' ⊆ B) (l : c ≤ c') : Words B' d w c' := by
  induction d generalizing w with
  | zero => exact h.trans l
  | succ d ih => exact fun q m => ih (h q (s m))

theorem smul (h : Words B d w c) (z : ℂ) : Words B d (z • w) (‖z‖ * c) := by
  induction d generalizing w with
  | zero => exact norm_mul_le_of_le le_rfl h
  | succ d ih => exact fun q m => map_smul (hook q.1 q.2) z w ▸ ih (h q m)

theorem sum {ι} (s : Finset ι) {w : ι → ExteriorFockSpace (Idx n)} (h : ∀ i, Words B d (w i) c) : Words B d (∑ i ∈ s, w i) (#s * c) := by
  induction d generalizing w with
  | zero => simpa [Words] using norm_sum_le_of_le s fun i _ => h i
  | succ d ih => exact fun q m => map_sum (hook q.1 q.2) w s ▸ ih (h · q m)

theorem scale (h : Words B d w c) (t0 : 0 < t) (s : ∀ q ∈ B', (q.1, (t : ℂ)⁻¹ • q.2) ∈ B) : Words B' d w (t ^ d * c) := by
  induction d generalizing w with
  | zero => simpa [Words] using h
  | succ d ih =>
    intro q m
    have real : tw q.1 t = t := by cases q.1 <;> simp [tw]
    simpa [hook_smul, real, t0.ne', abs_of_pos t0, pow_succ', mul_assoc, -Complex.coe_smul] using (ih (h _ (s q m))).smul t

theorem mix (h : Words B d w c) (k : Words B' d w (t * c)) (t0 : 0 < t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (s : B' ⊆ B) :
    Words (B' ∪ {q | (q.1, (t : ℂ)⁻¹ • q.2) ∈ B}) d w (t * c) := by
  induction d generalizing w c with
  | zero => exact k
  | succ d ih =>
    rintro q (m | m)
    · exact ih (h q (s m)) (k q m) c0
    have real : tw q.1 t = t := by cases q.1 <;> simp [tw]
    have : Words B d (hook q.1 q.2 w) (t * c) := by simpa [hook_smul, real, t0.ne', abs_of_pos t0, -Complex.coe_smul] using (h _ m).smul t
    exact ih (this.mono le_rfl (mul_le_of_le_one_left c0 t1)) (this.mono s le_rfl) c0

theorem divide {k v} (h : Words B (d + 1) (by₁ (covec e k) w) c) (m : (e, v) ∈ B) (one : k ⬝ᵥ v = 1) : Words {q ∈ B | q.1 = e → k ⬝ᵥ q.2 = 0} d w c := by
  rw [Words] at h
  replace h := h (e, v) m
  dsimp only at h
  induction d generalizing w with
  | zero => rw [hook_by₁] at h; simpa [Words, one, by₁_covec, ExteriorFockSpace.wedge_apply] using h
  | succ d ih =>
    refine fun q m => ih ?_
    have := h q m.1
    rwa [hook_hook, hook_by₁ q.1, show (if q.1 = e then tw e (k ⬝ᵥ q.2) else 0) = 0 by simpa using m.2, zero_smul, zero_sub, map_neg, neg_neg] at this

theorem size {ι : Type} [Fintype ι] {θ V : ι → Period n → ℂ} {E φ : Period n → ℂ} {K} (h : Words B d w c) (c0 : 0 ≤ c) (K0 : 0 ≤ K) (deg : HasDegree d w)
    (hor : ∀ e, hook e E w = 0) (mem : ∀ e i, (e, V i) ∈ B) (short : ∀ e i, Size S 1 (by₁ (covec e (θ i)) exteriorUnit) K)
    (one : ∀ a, ∑ i, θ i a • V i = Pi.single a 1 - φ a • E) : Size S d w ((2 * Fintype.card ι * K) ^ d * c) := by
  induction d generalizing w with
  | zero =>
    rw [show w = w ∅ • exteriorUnit from funext fun s => by by_cases z : s = ∅ <;> simp [exteriorUnit, z, deg s]]
    exact (Size.prod _ [] rfl (by simp)).of_le (by simpa)
  | succ d ih =>
    have := (Size.sum fun q : Bool × ι => (ih (h _ (mem q.1 q.2)) (degree_hook deg _ _) fun e => by rw [hook_hook, hor, map_zero, neg_zero]).mul
      (short q.1 q.2)).smul ((d + 1 : ℕ) : ℂ)⁻¹
    rw [show ∑ q : Bool × ι, by₁ (covec q.1 (θ q.2)) (hook q.1 (V q.2) w) = ((d + 1 : ℕ) : ℂ) • w from ?_, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.succ_ne_zero)] at this
    · refine this.of_le ((mul_le_of_le_one_left (by positivity) (by rw [norm_inv, Complex.norm_natCast]; exact Nat.cast_inv_le_one _)).trans_eq (by simp; ring))
    have key (e a) : ∑ i, tw e (θ i a) • hook e (V i) w = contract (idx e a) w := calc
      _ = hook e (∑ i, θ i a • V i) w := by simp only [← hook_smul]; simp only [hook_apply, Finset.sum_apply, map_sum, sum_smul]; exact sum_comm
      _ = contract (idx e a) w - hook e (φ a • E) w := by simp [one, hook_apply, sub_smul, Pi.single_apply, -Fintype.sum_sum_type]
      _ = _ := by rw [hook_smul, hor, smul_zero, sub_zero]
    calc _ = ∑ e, ∑ a, wedge (idx e a) (contract (idx e a) w) := by
          simp only [Fintype.sum_prod_type, by₁_covec, ← key, map_sum, map_smul]; exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a, wedge a (contract a w) := by rw [Fintype.sum_bool, add_comm, Fintype.sum_sum_type (α₁ := Period n)]; rfl
      _ = _ := funext fun s => by
        have each (a) : wedge a (contract a w) s = if a ∈ s then w s else 0 := by
          by_cases m : a ∈ s <;> simp [ExteriorFockSpace.wedge_apply, ExteriorFockSpace.contract_apply, m, ExteriorFockSpace.sortSign_erase, ← mul_assoc, ExteriorFockSpace.sortSign_sq]
        by_cases z : #s = d + 1 <;> simp [each, z, deg s, -Fintype.sum_sum_type]

end Words

def vectors (N : (Period n → ℂ) →ₗ[ℂ] Period n → ℂ) (r : ℝ) : Set (Bool × (Period n → ℂ)) := {q | ‖N q.2‖ ≤ r}

variable {N V : (Period n → ℂ) →ₗ[ℂ] Period n → ℂ} {η v : Period n → ℂ} {D : ℝ}

theorem vectors_scale {q} (D0 : 0 < D) (m : q ∈ vectors N D) : (q.1, (D : ℂ)⁻¹ • q.2) ∈ vectors N 1 := by
  simpa [vectors, norm_smul, abs_of_pos D0, inv_mul_le_one₀ D0] using m

theorem Words.kernel (h : Words (vectors N 1) (d + 2) (by₁ (covec false η) (by₁ (covec true η) w)) c) (D1 : 1 ≤ D) (one : η ⬝ᵥ v = 1) (le : ‖N v‖ ≤ D) :
    Words {q ∈ vectors N 1 | η ⬝ᵥ q.2 = 0} d w (D ^ (d + 2) * c) :=
  (((h.scale (B' := vectors N D) (by linarith) fun _ => vectors_scale (by linarith)).divide le one).divide ⟨le, by simp⟩ one).mono
    (fun _ m => ⟨⟨le_trans m.1 D1, fun _ => m.2⟩, fun _ => m.2⟩) le_rfl

theorem by₁_covec_smul (r : ℝ) (k) : by₁ (covec e ((r : ℂ) • k)) w = (r : ℂ) • by₁ (covec e k) w := by
  simp only [by₁_covec, smul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, show tw e r = r by cases e <;> simp [tw]]

theorem size_of_words {E K} (h : Words (vectors N 1) d w c) (k : Words {q ∈ vectors N 1 | η ⬝ᵥ q.2 = 0} d w (t * c)) (t0 : 0 < t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (K0 : 0 ≤ K)
    (D1 : 1 ≤ D) (deg : HasDegree d w) (hor : ∀ e, hook e E w = 0) (E0 : E ≠ 0) (flat : η ⬝ᵥ E = 0) (left : ∀ v, V (N v) = v) (right : ∀ v, N (V v) = v) (one : η ⬝ᵥ v = 1)
    (le : ‖N v‖ ≤ D) (slope : ∀ u, ‖η ⬝ᵥ V u‖ ≤ D * ‖u‖) (base : ∀ e, Size S 1 (by₁ (covec e η) exteriorUnit) (t * K))
    (short : ∀ e k, k ⬝ᵥ E = 0 → (∀ u, ‖k ⬝ᵥ u‖ ≤ 2 * ‖N u‖) → Size S 1 (by₁ (covec e k) exteriorUnit) K) :
    Size S d w ((4 * (2 * n + 1) * D ^ 2 * K) ^ d * (t * c)) := by
  classical
  obtain ⟨j, ne, top⟩ : ∃ j, N E j ≠ 0 ∧ ∀ a, ‖N E a‖ ≤ ‖N E j‖ := by
    obtain ⟨a, z⟩ := Function.ne_iff.1 fun z : N E = 0 => E0 (by rw [← left E, z, map_zero])
    have : Nonempty (Period n) := ⟨a⟩
    exact (Finite.exists_max (‖N E ·‖)).imp fun j top => ⟨norm_pos_iff.1 ((norm_pos_iff.2 z).trans_le (top a)), top⟩
  choose θ hθ using fun a => show ∃ θ, ∀ u, θ ⬝ᵥ u = N u a - N E a / N E j * N u j from
    ((dotProductEquiv ℂ _).surjective (.proj a ∘ₗ N - (N E a / N E j) • .proj j ∘ₗ N)).imp fun _ => LinearMap.congr_fun
  have p : 0 < 2 * D ^ 2 := by positivity
  have t' : (t : ℂ) ≠ 0 := by simpa using t0.ne'
  refine (((h.scale (B' := vectors N (2 * D ^ 2)) p fun _ => vectors_scale p).mix (B' := {q ∈ vectors N (2 * D ^ 2) | η ⬝ᵥ q.2 = 0})
    (mul_left_comm _ t c ▸ k.scale p fun q m => ⟨vectors_scale p m.1, by simp [m.2]⟩) t0 t1 (by positivity) fun _ => And.left).size (S := S) (K := K)
    (θ := fun i : Option _ => i.elim (((t⁻¹ : ℝ) : ℂ) • η) θ) (V := fun i => i.elim ((t : ℂ) • v) fun a => V (Pi.single a 1) - (η ⬝ᵥ V (Pi.single a 1)) • v)
    (φ := fun a => N (Pi.single a 1) j / N E j) (by positivity) K0 deg hor ?_ ?_ fun b => ?_).of_le (le_of_eq ?_)
  · rintro e (_ | a)
    · exact .inr (show ‖N ((t : ℂ)⁻¹ • (t : ℂ) • v)‖ ≤ _ by rw [inv_smul_smul₀ t']; nlinarith)
    refine .inl ⟨show ‖N (_ - _)‖ ≤ _ from ?_, by simp [one]⟩
    grw [map_sub, map_smul, right, norm_sub_le, norm_smul, slope, le, Pi.norm_single]; simp; nlinarith
  · rintro e (_ | a)
    · simp only [Option.elim, by₁_covec_smul]; exact ((base e).smul _).of_le (by simp [abs_of_pos t0, t0.ne'])
    refine short e (θ a) (by simp [hθ, ne]) fun u => ?_
    grw [hθ, norm_sub_le, norm_mul, norm_div, div_le_one_of_le₀ (top a) (norm_nonneg _), norm_le_pi_norm (N u) a, norm_le_pi_norm (N u) j]; linarith
  · have sum : ∑ a, θ a b • V (Pi.single a 1) = Pi.single b 1 - (N (Pi.single b 1) j / N E j) • E := by
      rw [← left (_ - _)]; simp only [← map_smul, ← map_sum]; congr 1; ext a
      have := hθ a (Pi.single b 1)
      simp [Pi.single_apply, -Fintype.sum_sum_type] at this ⊢; rw [this]; ring
    simp only [Fintype.sum_option, Option.elim, smul_sub, sum_sub_distrib, ← smul_assoc (θ _ b), ← dotProduct_smul, ← sum_smul, ← dotProduct_sum, sum]
    ext; simp [flat]; field_simp; ring
  rw [mul_left_comm t, ← mul_assoc, ← mul_pow]; congr 2; simp; ring

theorem size_limit {ι} {l : Filter ι} [l.NeBot] {f : ι → ExteriorFockSpace (Idx n)} (t : Tendsto f l (𝓝 w)) (h : ∀ i, Size S d (f i) c) (lt : c < c') : Size S d w c' := by
  let W : Submodule ℂ (ExteriorFockSpace (Idx n)) := ⟨⟨⟨{w | ∃ c, Size S d w c}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.plus b⟩⟩, _, .zero⟩, fun z _ ⟨_, a⟩ => ⟨_, a.smul z⟩⟩
  have mem (i) : w - f i ∈ W := sub_mem (W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall (⟨_, h ·⟩))) ⟨_, h i⟩
  let b := Module.finBasis ℂ W
  choose K s using fun j => (b j).2
  have zero : Tendsto (fun i => (⟨_, mem i⟩ : W)) l (𝓝 0) := tendsto_subtype_rng.2 (by simpa using t.const_sub w)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card (Fin (Module.finrank ℂ W)))
  obtain ⟨i, le⟩ := (eventually_all.2 fun j => ((((b.coord j).continuous_of_finiteDimensional.tendsto 0).comp zero).norm.mul_const (K j)).eventually_le_const
    (u := ε) (by simpa)).exists
  have e := congrArg W.subtype (b.sum_repr ⟨_, mem i⟩)
  simp only [map_sum, map_smul] at e
  have : Size S d (w - f i) _ := (congrArg (Size S d · _) e).mp (Size.sum fun j => ((s j).smul _).of_le (le j))
  simpa using this.add (h i) (c := c') (by linarith)

end FormsAsCovers.Infinity.Polar
