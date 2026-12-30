import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

namespace FormsAsCovers.Infinity.True

open Grand Grand.Limit Filter
open FormsAsCovers.Graph (IsChains)
open Limit.Build (HasOrder maj)

noncomputable section

variable {n : ℕ} {X : Type} [Divisors X] {c : X → Chain n} {υ u m : X → ℝ}

variable (c υ) in
inductive IsBasic : (X → ℝ) → Prop
  | unit (f : Test (Fin n) ℝ) : IsBasic fun p => (c p).G f
  | line (t : ℝ) : IsBasic (t • υ)
  | add {u v : X → ℝ} : IsBasic u → IsBasic v → IsBasic (u + v)
  | smul {u : X → ℝ} {t : ℝ} : 0 ≤ t → IsBasic u → IsBasic (t • u)
  | sup {u v : X → ℝ} : IsBasic u → IsBasic v → IsBasic (u ⊔ v)
  | limit {u : X → ℝ} (v : ℝ → X → ℝ) : (∀ ε > 0, IsBasic (v ε)) → (∀ ε > 0, ∀ p, |u p - v ε p| ≤ ε * majorant p) → IsBasic u

namespace IsBasic

theorem congr {v} (h : IsBasic c υ u) (e : ∀ p, v p = u p) : IsBasic c υ v := funext e ▸ h

theorem zero : IsBasic c υ 0 := by simpa using line (c := c) (υ := υ) 0

theorem of_limit (h : ∀ ε > 0, ∃ v, IsBasic c υ v ∧ ∀ p, |u p - v p| ≤ ε * m p) {M} (le : ∀ p, m p ≤ M * majorant p) : IsBasic c υ u := by
  choose! v a b using h
  refine .limit (fun ε => v (ε / (|M| + 1))) (fun _ _ => a _ (by positivity)) fun ε _ p => ?_
  have := majorant_pos p
  grw [b _ (by positivity), le p, ← mul_assoc]; gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; gcongr; linarith [le_abs_self M]

theorem polytope {Δ} (h : IsPolytope Δ) : IsBasic c υ fun p => Δ (c p).val := by
  obtain ⟨s, ne, rfl⟩ := h
  exact (Finset.sup'_induction (p := IsBasic c υ) ne (fun (φ : Exponent n) p => (c p).val φ) (fun _ a _ => a.sup) fun _ _ => .unit _).congr fun _ => by
    rw [Finset.sup'_apply]

variable [HasField n]

theorem convex (h : IsBasic c υ u) (k : IsChains c) (l : υ ∈ units X) : IsConvex u := by
  induction h with
  | unit f => exact .of_unit (k.unit f)
  | line t => exact .of_unit (Submodule.smul_mem _ t l)
  | add _ _ a b => exact Divisors.add_mem a b
  | smul p _ a => exact Divisors.smul_mem p a
  | sup _ _ a b => exact Divisors.sup_mem a b
  | limit v _ e a => exact Divisors.limit_mem fun ε p => ⟨_, a ε p, e ε p⟩

end IsBasic

variable [HasField n]

theorem exists_majorant (k : IsChains c) : ∃ m, IsBasic c υ m ∧ 0 ≤ m ∧ ∃ l, ∃ C > 0, ∀ (f : Test (Fin n) ℝ) p, |(c p).G f| ≤ C * f.gauge l * m p := by
  obtain ⟨j, C, bound⟩ := k.bound
  have order p : HasOrder j (c p) ∧ maj j (c p) ≤ |C| * majorant p := Build.hasOrder_and_majorant_le fun φ s => by
    have := majorant_pos p
    refine (le_of_abs_le (bound φ.val p)).trans (mul_le_mul_of_nonneg_right ?_ this.le)
    exact (mul_le_mul (le_abs_self C) ((Build.gauge_le_size j φ).trans s) (Test.gauge_nonneg ..) (abs_nonneg _)).trans_eq (mul_one _)
  obtain ⟨l, le, approx⟩ := Build.exists_approx n j
  obtain ⟨s, B, pB, exp⟩ := Build.exists_exponent (HasField.pos n).ne' l
  refine ⟨fun p => maj l (c p), .of_limit (fun ε e => ?_) (order · |>.2), fun p => ((order p).1.mono le).1.nonneg, s, B, pB, fun f p => ?_⟩
  · obtain ⟨Δ, a, b⟩ := approx ε e
    exact ⟨_, .polytope a, fun p => b _ (order p).1⟩
  obtain ⟨ψ, a, e⟩ := exp f
  rw [e, mul_comm B]; exact ((order p).1.mono le).1.abs_le a

def Ground (X : Type) := X

theorem exists_ground (k : IsChains c) (l : υ ∈ units X) : ∃ (_ : Divisors (Ground X)) (S : Set X), Pulls (Q := Ground X) S id ∧ IsChains (P := Ground X) c ∧
    υ ∈ units (Ground X) ∧ (∀ p ∉ S, υ p = 0 ∧ ∀ f, (c p).G f = 0) ∧ ∀ u : Ground X → ℝ, IsConvex u → IsBasic c υ (pull (Q := Ground X) S id u) := by
  classical
  obtain ⟨m₀, b₀, n₀, j, C, pC, bound⟩ := exists_majorant (υ := υ) k
  replace n₀ (p) : 0 ≤ m₀ p := n₀ p
  obtain ⟨m, em⟩ : ∃ m : X → ℝ, ∀ p, m p = m₀ p + |υ p| := ⟨_, fun _ => rfl⟩
  have basic : IsBasic c υ m := (b₀.add ((IsBasic.line 1).sup (.line (-1)))).congr (by simp [em, abs_eq_max_neg])
  obtain ⟨M, le⟩ := Divisors.exists_le (basic.convex k l)
  let S := {p | m p ≠ 0}
  let w p := if m p = 0 then 1 else m p
  have nn p : 0 ≤ m p := by have := n₀ p; rw [em]; positivity
  have big p : m p ≤ w p := by simp only [w]; split_ifs <;> linarith
  have zero p (h : m p = 0) : υ p = 0 ∧ ∀ f, (c p).G f = 0 := by
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (n₀ p) (abs_nonneg _)).1 ((em p).symm.trans h)
    exact ⟨abs_eq_zero.1 b, fun f => by simpa [a] using bound f p⟩
  have ind (u : X → ℝ) p : S.indicator u p = if m p = 0 then 0 else u p := by simp [Set.indicator_apply, S]
  let cone : Set (X → ℝ) := {u | IsBasic c υ (S.indicator u) ∧ ∃ M, ∀ p, |u p| ≤ M * w p}
  have add {u v} : u ∈ cone → v ∈ cone → u + v ∈ cone := fun ⟨a, M, b⟩ ⟨a', M', b'⟩ =>
    ⟨Set.indicator_add' S u v ▸ a.add a', M + M', fun p => (abs_add_le (u p) (v p)).trans (by linarith [b p, b' p])⟩
  have smul {u} {t : ℝ} (z : 0 ≤ t) : u ∈ cone → t • u ∈ cone := fun ⟨a, M, b⟩ =>
    ⟨(a.smul z).congr (by simp [ind]), t * M, fun p => by simpa [abs_of_nonneg z, mul_assoc] using mul_le_mul_of_nonneg_left (b p) z⟩
  have green f p : |(c p).G f| ≤ C * f.gauge j * w p := by have : 0 ≤ f.gauge j := Test.gauge_nonneg ..; grw [bound, ← big p, em p]; grw [← abs_nonneg, add_zero]
  have mem f (t : ℝ) : (fun p => (c p).G f) + t • υ ∈ cone := add ⟨(IsBasic.unit f).congr (by simp +contextual [ind, zero]), _, green f⟩
    ⟨(IsBasic.line t).congr (by simp +contextual [ind, zero]), |t|, fun p => by grw [← big p, em p, ← n₀ p]; simp⟩
  let Λ : Test (Fin n) ℝ × ℝ →ₗ[ℝ] X → ℝ := (LinearMap.pi fun p => (c p).G).coprod (.toSpanSingleton ℝ _ υ)
  let I : Divisors X := {
    majorant := w
    units := LinearMap.range Λ
    cone := cone
    nonempty := Divisors.nonempty X
    majorant_pos p := by simp only [w]; split_ifs with h; exacts [one_pos, (nn p).lt_of_ne' h]
    majorant_mem := ⟨basic.congr fun p => by simp only [ind, w]; split_ifs with h; exacts [h.symm, rfl], 1, fun p => by simp [abs_of_nonneg ((nn p).trans (big p))]⟩
    unit_mem := by rintro _ ⟨x, rfl⟩; exact mem x.1 x.2
    exists_le := And.right
    add_mem := add
    smul_mem := smul
    sup_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨(a.sup a').congr fun p => by simp only [ind, Pi.sup_apply]; split_ifs <;> simp,
      M + M', fun p => abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [b p, b' p]))⟩
    limit_mem := fun {u} h => ⟨.of_limit (m := m) (fun ε e => let ⟨v, a, b⟩ := h ε e; ⟨_, a.1, fun p => by
        have := b p; simp only [ind, w] at this ⊢; split_ifs at this ⊢ with z; exacts [by simp [z], this]⟩) (le_of_abs_le <| le ·),
      let ⟨v, ⟨_, M, b⟩, e⟩ := h 1 one_pos; ⟨M + 1, fun p => by linarith [b p, e p, abs_sub_abs_le_abs_sub (u p) (v p)]⟩⟩ }
  rename_i old _
  exact ⟨I, S, fun u h => @IsBasic.convex _ _ old _ _ _ _ h.1 k l, @IsChains.mk _ _ X I c (@IsChains.fixed _ _ _ old _ k) (fun f => ⟨(f, 0), by ext; simp [Λ]⟩) ⟨j, C, green⟩,
    (⟨(0, 1), by simp [Λ]⟩ : υ ∈ LinearMap.range Λ), fun p h => zero p (not_not.1 h), fun _ => And.left⟩

end

end FormsAsCovers.Infinity.True
