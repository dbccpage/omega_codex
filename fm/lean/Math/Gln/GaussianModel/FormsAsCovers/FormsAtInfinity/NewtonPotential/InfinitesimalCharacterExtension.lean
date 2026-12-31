import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedExtension

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter Topology
open Capelli (Mat leafForms)
open scoped MatrixGroups

variable {n k d : ℕ} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {V : Forms n} {b : ℂ}

structure IsClosedFamily (ht : Mat n → ℝ) (d r κ : ℕ) (F : ℂ → Point n → ExteriorFockSpace (Idx n)) : Prop where
  smooth : ∀ b ≠ 0, ContDiffOn ℝ r (F b) (dom n)
  closed : ∀ b ≠ 0, ∀ x ∈ dom n, ClosedAt (F b) x
  leaf : ∀ b ≠ 0, IsLeafForm (F b) ∧ ∀ x, HasDegree d (F b x)
  decay (L : Set ℂ) : IsCompact L → (∀ b ∈ L, b ≠ 0) → Decays ht d κ fun b : L => F b
  lipschitz (L : Set ℂ) : IsCompact L → (∀ b ∈ L, b ≠ 0) → Convex ℝ L →
    Decays ht d κ fun (a : L × L) x => ‖a.1.1 - a.2.1‖⁻¹ • (F a.1 x - F a.2 x)

theorem Z_leaf (h : V ∈ leafForms n d) (j) : Z j V ∈ leafForms n d := ⟨made_isLeafForm (Z_made j) h.1, IsDegree.Z h.2 j⟩

theorem closed_family (n N d r κ : ℕ) : ∀ᶠ k in atTop, ∀ {ht : Mat n → ℝ}, IsModerate N ht → ∀ [NeZero n] {μ V}, IsInput ht μ d V →
    IsClosedFamily ht d r κ (fun b => closure (seed μ k b V)) ∧
      ∀ b ≠ 0, ∀ x, Tendsto (fun j => Z j (seed μ k b V) x) atTop (𝓝 (closure (seed μ k b V) x)) := by
  filter_upwards [ready_closure n N d r κ] with k h ht m _ μ V v
  have one (b : ℂ) (z : b ≠ 0) := (h m (v.ready m (isCompact_singleton (x := b)) (by simpa) k)).2 ⟨b, rfl⟩
  refine ⟨⟨fun b z => (one b z).1, fun b z => (one b z).2.1, fun b z => limit_leaf (one b z).2.2 (Z_leaf (v.seed_leaf k z)),
    fun L c z => (h m (v.ready m c z k)).1, fun L c z x => ?_⟩, fun b z => (one b z).2.2⟩
  obtain ⟨p, q⟩ := h m (v.ready_sub m c z x k)
  refine (congrArg _ (funext₂ fun a y => tendsto_nhds_unique ((q a).2.2 y) ?_)).mp p
  simp only [map_smul, map_sub, Forms.smul_apply, Forms.sub_apply, ← Complex.coe_smul (E := ExteriorFockSpace (Idx n))]
  exact (((one _ (z _ a.1.2)).2.2 y).sub ((one _ (z _ a.2.2)).2.2 y)).const_smul _

def dyWedgeAt (x : Point n) (e : Bool) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) :=
  ∑ a, tw e ((Sum.elim βC (fun k => ∑ i, invEntryCoef k i * pC i) a : Coef n) x) • wedge (idx e a)

def AgreeOn (b : ℂ) (F G : Point n → ExteriorFockSpace (Idx n)) : Prop :=
  ∀ x, detAt x = b → yAt x = 0 → dyWedgeAt x false (dyWedgeAt x true (F x)) = dyWedgeAt x false (dyWedgeAt x true (G x))

theorem Z_graph {W η : Forms n} {c} (p : d₁ V ∈ ideal n b c) (q : d₂ V ∈ ideal n b c) (h : W - V - d₁ (d₂ η) ∈ ideal n b c) (j) :
    Z j W - (V + d₁ (d₂ (η - K 1 W))) ∈ ideal n b c := by
  convert add_mem (Z_fibre (W := W) (by simpa using add_mem (d₁_ideal h) p)
    (by simpa [d₂_d₁_apply] using add_mem (d₂_ideal h) q) j) h using 1
  simp only [map_sub]; abel

variable {W : Forms n} {F : Point n → ExteriorFockSpace (Idx n)} (t : ∀ x, Tendsto (fun j => Z j W x) atTop (𝓝 (F x)))
include t

theorem limit_agree (h : ∀ j, Z j W - V ∈ ideal n b 0) : AgreeOn b F V := by
  rintro x rfl y
  refine limit_eq t (y := x) (fun w => dyWedgeAt x false (dyWedgeAt x true w)) (fun _ => _) fun j => ?_
  have e (c) (U : Forms n) : Thom.wedgeDy c U x = dyWedgeAt x c (U x) := by simp [Thom.wedgeDy, wedgeOp_apply, dyWedgeAt]
  have := Thom.value_of_mem (h j) y
  rw [map_sub, sub_eq_zero] at this
  simpa only [Thom.value_apply, e] using this

theorem limit_right {γ : SL(n, ℂ)} (h : right γ W = W) (x) : rightF γ (F (rightAt γ x)) = F x :=
  limit_eq t (rightF γ) id fun j => by
    rw [← right_apply, ← Module.End.mul_apply, (right_made γ (Z_made j)).eq, Module.End.mul_apply, h, id]

end FormsAsCovers.Infinity.Newton
