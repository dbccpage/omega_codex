import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {ε : ℝ} {x : FarPoint n} {g h : GL (Fin n) 𝔸}

theorem Far.count_act (t : FarTest L n) (h : GL (Fin n) 𝔸) (x : FarPoint n) : x.count W (t.act h) = FarPoint.count W ⟨h⁻¹ * x.g, x.α⟩ t := by
  rw [FarPoint.count, t.value_act, x.model_act, FarPoint.count]

theorem Far.eventually_count_near (t : FarTest L n) (p : 0 < ε) :
    ∀ᶠ q in 𝓝 1 ×ˢ recedingFilter n, ∀ α, |FarPoint.count W ⟨q.1 * q.2, α⟩ t - FarPoint.count W ⟨q.2, α⟩ t| < ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p t.weight
  filter_upwards [((continuous_inv.tendsto' 1 1 inv_one).prodMap tendsto_id).eventually (eventually_all.2 fun a => eventually_akin_act W t.label (t.kind a) d)]
  rintro ⟨h, g⟩ a α
  simp only [Prod.map_apply, FarPoint.model_act, inv_inv, id] at a
  exact (t.abs_value_sub_le _ (a · α)).trans_lt (by linarith)

namespace FarPoint

theorem site_eq_dot (x : FarPoint n) (t) : x.site t = x.α ⬝ᵥ (Rat.cast <| t ·) := dotProduct_comm (Rat.cast <| t ·) x.α

theorem site_vecMul (x : FarPoint n) (A : Matrix (Fin n) (Fin n) ℚ) (t) : site ⟨g, x.α ᵥ* A.map (↑)⟩ t = x.site (A *ᵥ t) := by
  rw [site_eq_dot, site_eq_dot, ← dotProduct_mulVec]; exact congrArg _ (funext ((Rat.castHom Qbar).map_mulVec _ _)).symm

theorem site_mul_rat (x : FarPoint n) (γ : GL (Fin n) ℚ) (t) : site ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ t = x.site (γ.1 *ᵥ t) := x.site_vecMul ..

theorem model_mul_rat (x : FarPoint n) (γ : GL (Fin n) ℚ) : model W ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ = x.model W := funext₂ fun w l => by
  rw [model, x.frame_mul_rat, show density (x.g * ratGL γ) = density x.g by simp [density], model]

theorem count_mul_rat (x : FarPoint n) (γ : GL (Fin n) ℚ) (t) : count W ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ t = x.count W t := by rw [count, model_mul_rat, count]

variable [HasField n]

theorem isLinear_of_mem (m : x.g ∈ linearGL n) : x.IsLinear ↔ x.α ∈ linearAt 1 := linearAt_of_mem m ▸ ⟨(·.2), .mk (isStable_of_mem m)⟩

theorem _root_.Grand.Far.mem_linearAt_one {α : Fin n → Qbar} : α ∈ linearAt 1 ↔ IsLinDir n α := by
  have e (t) : ∑ i, t i • α i = site ⟨1, α⟩ t := by simp [site, Rat.smul_def]
  simp only [mem_linearAt, isLinDir_iff, e, multAt_one, ← site_vecMul (g := 1), algebraMap_eq_fieldEmb]
  exact forall_congr' fun c => ⟨fun h t => by simp [h, site_eq_dot],
    fun h => funext fun i => by simpa [site, Pi.single_apply, apply_ite (Rat.cast : ℚ → Qbar)] using h (Pi.single i 1)⟩

theorem isLinear_iff_isLinDir (m : x.g ∈ linearGL n) : x.IsLinear ↔ IsLinDir n x.α := (isLinear_of_mem m).trans mem_linearAt_one

theorem isLinear_iff : x.IsLinear ↔ ∀ c t, ∃ s, address x.g s = multIn n 𝔸 c *ᵥ address x.g t ∧ x.site s = embeddingInAlgebraicClosure₂ n c * x.site t := by
  have e (c t) : site ⟨x.g, embeddingInAlgebraicClosure₂ n c • x.α⟩ t = embeddingInAlgebraicClosure₂ n c * x.site t := by simp [site_eq_dot]
  refine ⟨fun l c t => ⟨_, l.1.address_multAt c t, by rw [← site_vecMul (g := x.g), mem_linearAt.1 l.2, e]⟩, fun h => ?_⟩
  have s := isStable_iff.2 fun c t => (h c t).imp fun _ => And.left
  refine ⟨s, mem_linearAt.2 fun c => funext fun i => ?_⟩
  obtain ⟨t, a, b⟩ := h c (Pi.single i 1)
  obtain rfl := rat_injective (mulVec_injective_of_isUnit x.g.isUnit (a.trans (s.address_multAt ..).symm))
  rw [← site_vecMul (g := x.g)] at b
  simpa [site, Pi.single_apply, apply_ite (Rat.cast : ℚ → Qbar)] using b

namespace IsLinear
variable (l : x.IsLinear)
include l

theorem site_multAt (c t) : x.site (multAt x.g c *ᵥ t) = embeddingInAlgebraicClosure₂ n c * x.site t := by rw [← site_vecMul (g := x.g), mem_linearAt.1 l.2]; simp [site_eq_dot]

theorem mul_left (m : h ∈ linearGL n) : IsLinear ⟨h * x.g, x.α⟩ := ⟨l.1.mul_left m, (linearAt_mul_left m).ge l.2⟩

theorem mul_rat (γ : GL (Fin n) ℚ) : IsLinear ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ := ⟨l.1.mul_rat γ, l.1.vecMul_mem l.2 γ⟩

theorem smul (a : Qbar) : IsLinear ⟨x.g, a • x.α⟩ := ⟨l.1, Submodule.smul_mem _ a l.2⟩

theorem model_act (c : (Fld n)ˣ) : (x.model W).act (multGL n c) = model W ⟨x.g, embeddingInAlgebraicClosure₂ n c.1 • x.α⟩ := by
  rw [x.model_act, ← model_mul_rat W _ (Units.map (multAt x.g).toMonoidHom c)]
  refine congrArg _ (FarPoint.ext ?_ (mem_linearAt.1 l.2 c))
  exact (mul_assoc ..).trans (inv_mul_eq_of_eq_mul (Units.ext ((l.1.mul_multAt c).trans (by rw [Units.val_mul, val_multGL]))))

theorem alike_act (c : (Fld n)ˣ) (w) : Alike ((x.model W).act (multGL n c) w) (x.model W w) := by
  rw [l.model_act, model, model]
  exact (x.alike_smul ((levels W).frame (w * density x.g)).toActs (w := w) (l := id) (a := embeddingInAlgebraicClosure₂ n c.1) (by simp) (by simp) (by simp) (by simp)).symm

end IsLinear
end FarPoint

namespace Far
variable [HasField n]

theorem tendsto_shrink_stableRecedingFilter : Tendsto (shrink n) atTop (stableRecedingFilter n) := tendsto_stableRecedingFilter.2 ⟨tendsto_shrink, by simp⟩

instance : (stableRecedingFilter n).NeBot := tendsto_shrink_stableRecedingFilter.neBot

theorem leastCount_le_of {t t' : FarTest L n} {g' : GL (Fin n) 𝔸}
    (h : ∀ α ∈ linearAt g, ∃ α' ∈ linearAt g', FarPoint.count W ⟨g', α'⟩ t' ≤ FarPoint.count W ⟨g, α⟩ t + ε) : leastCount W t' g' ≤ leastCount W t g + ε :=
  sub_le_iff_le_add.1 <| le_ciInf fun α => let ⟨α', m, l⟩ := h α α.2; sub_le_iff_le_add.2 <|
    ciInf_le_of_le (f := fun α : linearAt g' => FarPoint.count W ⟨g', α⟩ t') ⟨0, Set.forall_mem_range.2 fun _ => t'.value_nonneg ..⟩ ⟨α', m⟩ l

theorem leastCount_act (t : FarTest L n) (m : h ∈ linearGL n) (g) : leastCount W (t.act h) g = leastCount W t (h⁻¹ * g) := by
  simp only [leastCount, count_act]; rw [linearAt_mul_left (inv_mem m)]

theorem IsStable.leastCount_mul_rat (s : IsStable g) (t : FarTest L n) (γ) : leastCount W t (g * ratGL γ) = leastCount W t g := by
  have {g : GL (Fin n) 𝔸} (s : IsStable g) (γ) : leastCount W t (g * ratGL γ) ≤ leastCount W t g + 0 :=
    leastCount_le_of W fun α m => ⟨_, s.vecMul_mem m γ, by rw [add_zero, FarPoint.count_mul_rat W ⟨g, α⟩]⟩
  exact le_antisymm (by simpa using this s γ) (by simpa using this (s.mul_rat γ) γ⁻¹)

end Far
end Grand
