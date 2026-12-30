import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.Gluing
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open CritCl (add_le p1 p0 np norm_embedding₂)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {r r' : ℝ}

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {X Y : SquareMatrix₁₂ N F}
def EntriesNormLe₁₄ (r : ℝ) (X : SquareMatrix₁₂ N F) : Prop := ∀ i j, ‖X i j‖ ≤ r
theorem EntriesNormLe₁₄.mul (a : EntriesNormLe₁₄ r X) (b : EntriesNormLe₁₄ r' Y) : EntriesNormLe₁₄ (r * r') (X * Y) := fun i j =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun k _ => norm_mul_le_of_le (a i k) (b k j)
theorem EntriesNormLe₁₄.mul' (a : EntriesNormLe₁₄ 1 X) (b : EntriesNormLe₁₄ r Y) : EntriesNormLe₁₄ r (X * Y) := by simpa using a.mul b
theorem EntriesNormLe₁₄.upd (a : EntriesNormLe₁₄ 1 X) (k l) : EntriesNormLe₁₄ 1 (X.updateRow k (Pi.single l 1)) := fun i j => by
  rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [a i j]
theorem EntriesNormLe₁₄.adj (a : EntriesNormLe₁₄ 1 X) : EntriesNormLe₁₄ 1 X.adjugate := fun i j => by rw [Matrix.adjugate_apply]; exact Loc.IwahoriGroup₂.det_le (a.upd _ _)
theorem EntriesNormLe₁₄.tr (a : EntriesNormLe₁₄ r X) : EntriesNormLe₁₄ r X.transpose := fun i j => a j i
theorem EntriesNormLe₁₄.inv (a : EntriesNormLe₁₄ 1 X) (d : ‖X.det‖ = 1) : EntriesNormLe₁₄ 1 X⁻¹ := fun i j => by simpa [Matrix.inv_def, d] using a.adj i j
theorem EntriesNormLe₁₄.rgt (a : EntriesNormLe₁₄ 1 X) : EntriesNormLe₁₄ 1 (rgt X) := fun i j => by
  rw [CofactorAnalyticity.rgt, Matrix.updateRow_apply, Matrix.one_apply]; split_ifs; exacts [a.tr.adj _ _, by simp, by simp]
theorem EntriesNormLe₁₄.near (a : EntriesNormLe₁₄ 1 X) (h : Y ∈ ball X r) (l : r ≤ 1) : EntriesNormLe₁₄ 1 Y := fun i j => by simpa using Loc.IwahoriGroup₂.add_le ((h i j).trans l) (a i j)
theorem ne_of_norm {a : F} (h : ‖a‖ = 1) : a ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
theorem norm_near {a b : F} (h : ‖a - b‖ < 1) (k : ‖b‖ = 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (k ▸ h.ne), k, max_eq_right h.le]
end
theorem EntriesNormLe₁₄.mats {a : SquareMatrix₁₂ N K} (h : EntriesNormLe₁₄ r a) (σ) : EntriesNormLe₁₄ r (mats a σ) := fun i j => (norm_embedding₂ _ _).trans_le (h i j)

variable (K) in
def del : ℝ := min ((p : ℝ)⁻¹ ^ (exists_small K).choose) (p : ℝ)⁻¹
theorem del_pos : 0 < del K := lt_min (pow_pos ppos _) ppos
theorem del_le : del K ≤ (p : ℝ)⁻¹ := min_le_right _ _
theorem del_lt : del K < 1 := del_le.trans_lt p1

def InAffinoid (r : ℝ) (y : Mats K N) : Prop := ∃ z : Kˣ, ‖(z : K)‖ = r ∧ ‖(z : K)‖ ≤ 1 ∧ (∀ σ, EntriesNormLe₁₄ ‖(z : K)‖ (y σ)) ∧
    ∀ i, (fun σ => y σ i 0 / embIn ℂ_[p] σ z - if i = 0 then 1 else 0) ∈ small K
def put (ω : AffinoidPoint K N) (y : Mats K N) : AffinoidPoint K N := if h : ∃ r, InAffinoid r y then ⟨ω.w, y, ω.le, let ⟨_, z, _, h⟩ := h; ⟨z, h⟩⟩ else ω

structure Good (g : SquareMatrix₁₂ N K) : Prop where
  le : EntriesNormLe₁₄ 1 g
  eq : ‖g 0 0‖ = 1
  lt : ∀ i ≠ 0, ‖g i 0‖ < 1

variable {y y' X : Mats K N} {g : SquareMatrix₁₂ N K} {x : GL (Fin N) K} (ω : AffinoidPoint K N)

theorem Good.mon (h : Good x.val) : x ∈ mon K N := mem_mon.2 ⟨h.eq.le, fun i j => (h.le i j).trans h.eq.ge, fun i n => (h.lt i n).trans_le h.eq.ge⟩
theorem good_of_mem_iwahori (h : x ∈ iwahoriSubgroup₈ K N) : Good x.val := ⟨(mem_iwahori_iff₆.1 h).1.1, norm_diag h 0, fun i n => (mem_iwahori_iff₆.1 h).2 i 0 (Fin.pos_iff_ne_zero.2 n)⟩
theorem exists_inAffinoid : ∃ r, InAffinoid r ω.y := let ⟨z, h⟩ := ω.mem; ⟨_, z, rfl, h⟩
theorem update_w : (put ω y).w = ω.w := by unfold put; split_ifs <;> rfl
theorem update_y (h : ∃ r, InAffinoid r y) : (put ω y).y = y := by rw [put, dif_pos h]
theorem update_mul₂ (h : x ∈ mon K N) : put ω (fun σ => mats x.val σ * ω.y σ) = ω.mul x := by
  rw [← Pi.mul_def, ← ω.mul_y h]; exact AffinoidPoint.ext (by simp [update_w]) (update_y _ (exists_inAffinoid _))

namespace InAffinoid
variable (h : InAffinoid r y)
include h
theorem pos : 0 < r := by obtain ⟨z, rfl, -⟩ := h; exact norm_pos_iff.2 z.ne_zero
theorem le (σ) : EntriesNormLe₁₄ r (y σ) := by obtain ⟨z, rfl, -, l, -⟩ := h; exact l σ
theorem norm (σ) : ‖y σ 0 0‖ = r := by
  obtain ⟨z, rfl, -, -, m⟩ := h
  rw [← norm_embedding₂ σ]; exact eq_of_div_eq_one ((norm_div _ _).symm.trans (CritCl.eq_one (by simpa using norm_small (m 0) σ)))

theorem near (l : ∀ σ, EntriesNormLe₁₄ r (y' σ)) (k : ∀ σ i, ‖y' σ i 0 - y σ i 0‖ ≤ del K * r) : InAffinoid r y' := by
  have r0 := h.pos
  obtain ⟨z, rfl, o, -, m⟩ := h
  refine ⟨z, rfl, o, l, fun i => ?_⟩
  convert add_mem (m i) ((exists_small K).choose_spec (fun σ => (y' σ i 0 - y σ i 0) / embIn ℂ_[p] σ z) fun σ => by
    rw [norm_div, norm_embedding₂]; exact ((div_le_iff₀ r0).2 (k σ i)).trans (min_le_left _ _)) using 1
  ext σ; simp only [Pi.add_apply]; ring

theorem mul (G : Good g) : InAffinoid r fun σ => mats g σ * y σ := by
  obtain ⟨z, rfl, o, l, m⟩ := h
  have n : g 0 0 ≠ 0 := ne_of_norm G.eq
  obtain ⟨z', hz⟩ : ∃ z' : Kˣ, z'.val = g 0 0 * z.val := (mul_ne_zero n z.ne_zero).isUnit
  have e : ‖z'.val‖ = ‖z.val‖ := by rw [hz, norm_mul, G.eq, one_mul]
  refine ⟨z', e, e.trans_le o, fun σ => by rw [e]; exact (G.le.mats σ).mul' (l σ), fun i => ?_⟩
  have d (j) : ‖g i j / g 0 0‖ = ‖g i j‖ := by rw [norm_div, G.eq, div_one]
  have : ‖g i 0 / g 0 0 - if i = 0 then (1 : K) else 0‖ < 1 := by
    split_ifs with k
    · rw [k, div_self n]; simp
    · rw [sub_zero, d]; exact G.lt i k
  have k (j) := WeightCharacter.small_mul ((d j).trans_le (G.le i j)) (m j)
  have k := (small K).add_mem ((small K).sum_mem (t := .univ) fun j _ => k j) (WeightCharacter.small_emb this)
  refine Set.mem_of_eq_of_mem (funext fun σ => ?_) k; simp [hz, Matrix.mul_apply, mats, mul_sub, Finset.sum_div, div_mul_div_comm]

variable (G : Good g) (b : ∀ σ, X σ ∈ ball (mats g σ) (del K))
include b
theorem sub_le (σ i) : ‖(X σ * y σ) i 0 - (mats g σ * y σ) i 0‖ ≤ del K * r := by
  simpa [sub_mul] using EntriesNormLe₁₄.mul (X := X σ - mats g σ) (b σ) (h.le σ) i 0
include G
theorem mul_near : InAffinoid r fun σ => X σ * y σ := (h.mul G).near (fun σ => ((G.le.mats σ).near (b σ) del_lt.le).mul' (h.le σ)) (h.sub_le b)
theorem ratio (σ) : ‖(X σ * y σ) 0 0 / (mats g σ * y σ) 0 0 - 1‖ ≤ (p : ℝ)⁻¹ := by
  have e := (h.mul G).norm σ
  rw [div_sub_one (norm_pos_iff.1 (h.pos.trans_eq e.symm)), norm_div, e]
  exact ((div_le_iff₀ h.pos).2 (h.sub_le b σ 0)).trans del_le
end InAffinoid

theorem InAffinoid.levi (h : InAffinoid r y) {𝔰} {B Y : SquareMatrix₁₂ N ℂ_[p]} {z : ℂ_[p]} (e : y 𝔰 = B * (diagOneScalar z * Y)) (b : EntriesNormLe₁₄ 1 B) (l : EntriesNormLe₁₄ r Y) (n : ‖Y 0 0‖ = r) (hz : ‖z‖ ≤ del K) :
    InAffinoid r fun σ => if σ = 𝔰 then B * lv 0 Y else y σ := by
  have r0 := h.pos
  have d0 := (mul_pos (del_pos (K := K)) r0).le
  refine h.near (fun σ => ?_) fun σ i => ?_ <;> split_ifs with k
  · refine b.mul' fun i j => ?_
    rw [lv, Matrix.of_apply, sub_eq_add_neg]
    split_ifs
    · simpa using l i 0
    · simpa using r0.le
    · exact add_le (l i j) ((norm_neg _).trans_le (WeightCharacter.mul_le (by simpa [n] using mul_inv_le_one_of_le₀ (l i 0) r0.le) (l 0 j)))
  · exact h.le σ
  · rw [k, e, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0 fun j _ => ?_
    rw [← mul_sub]
    refine WeightCharacter.mul_le (b i j) ?_
    by_cases hj : j = 0
    · simpa [lv, diagOneScalar, hj] using d0
    · simpa [lv, diagOneScalar, hj] using norm_mul_le_of_le hz (l j 0)
  · simpa using d0

theorem InAffinoid.bdry (h : InAffinoid r y) (k : InAffinoid r fun σ => cof (X σ) * y σ) {𝔰} (l : EntriesNormLe₁₄ 1 (X 𝔰)) (n : ‖cof (X 𝔰) 0 0‖ = 1) (hz : ‖(X 𝔰).det‖ ≤ del K) :
    InAffinoid r fun σ => if σ = 𝔰 then bd (X σ) (y σ) else cof (X σ) * y σ := by
  have u : IsUnit (cof (X 𝔰) 0 0) := (norm_ne_zero_iff.1 (n ▸ one_ne_zero)).isUnit
  have := k.levi (𝔰 := 𝔰) (B := (lft (X 𝔰))⁻¹) (Y := rgt (X 𝔰) * y 𝔰) (by rw [cof_eq u, mul_assoc, mul_assoc]) ((l.tr.upd 0 0).inv ((congrArg _ det_leftFactor_eq_cofactor).trans n))
    (l.rgt.mul' (h.le 𝔰)) (by rw [rightFactor_mul_apply_zero_zero]; exact k.norm 𝔰) hz
  simpa +contextual only [bd] using this

end ArtinAllFields.EF.An.CofactorAnalyticity
