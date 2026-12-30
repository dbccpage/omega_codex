import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.PrescribedShape
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Transvections

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Grand.Refine
open Filter Topology Matrix NumberField GaussianFoundations.Ideles
open RamanujanBound.Cusp (GA global dilate torus torus_add det_torus)
open RamanujanBound.Cusp.Volume (corner det_corner)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {k : ℕ} {R : Filter (GA k F)} {σ : GA k F → ℝ} {g : GA k F} {ε c : ℝ}

abbrev ray (t : ℝ) : GA k F := torus F fun _ => t

theorem ray_comm (t : ℝ) (g : GA k F) : ray t * g = g * ray t := Units.ext (scalar_commute (dilate F t).1 (fun _ => .all ..) _)

structure Refinable (R : Filter (GA k F)) (σ : GA k F → ℝ) : Prop where
  tendsto_ray : Tendsto ray atBot R
  compact {P : GA k F → Prop} {C} : (∀ᶠ g in R, P g) → IsCompact C → ∀ᶠ g in R, ∀ c ∈ C, ∀ γ, P (c * g * global γ)
  short (j b) : ∀ᶠ g in R, ∀ t, torus F t = g → t j ≤ b
  recede {P : GA k F → Prop} : (∀ᶠ g in R, P g) → ∀ᶠ A in R, ∀ {I} {l : Filter I} {g}, Approaches l g A → ∀ᶠ i in l, P (g i)
  bounded : ∃ B, ∀ g, σ g ∈ Set.Icc 0 B
  mul_rat (g : GA k F) (γ) : σ (g * global γ) = σ g
  near {ε : ℝ} : 0 < ε → ∀ᶠ q in 𝓝 1 ×ˢ R, σ (q.1 * q.2) ≤ σ q.2 + ε
  refine {ε : ℝ} : 0 < ε → ∀ᶠ A in R, ∀ {I} {l : Filter I} {g}, Approaches l g A → ∀ᶠ i in l, σ (g i) ≤ σ A + ε

def rayLimit (σ : GA k F → ℝ) (g : GA k F) : ℝ := limsup (fun t => σ (g * ray t)) atBot

theorem rayLimit_ray (g : GA k F) (s : ℝ) : rayLimit σ (g * ray s) = rayLimit σ g := by
  conv_rhs => rw [rayLimit, ← (OrderIso.addLeft s).map_atBot, ← limsup_comp]
  simp only [rayLimit, mul_assoc, ← torus_add]; rfl

namespace Refinable
variable (h : Refinable R σ)
include h

theorem tendsto_mul (g : GA k F) : Tendsto (g * ray ·) atBot R := tendsto_iff_eventually.2 fun _ e =>
  (h.tendsto_ray.eventually (h.compact e isCompact_singleton)).mono fun _ a => by simpa only [map_one, mul_one] using a g rfl 1

theorem eventually_le (g) (p : 0 < ε) : ∀ᶠ t in atBot, σ (g * ray t) ≤ rayLimit σ g + ε :=
  (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ p) (isBoundedUnder_of (h.bounded.imp fun _ b _ => (b _).2))).mono fun _ => le_of_lt

theorem rayLimit_le (e : ∀ᶠ t in atBot, σ (g * ray t) ≤ c) : rayLimit σ g ≤ c :=
  limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ => (h.bounded.choose_spec _).1) e

theorem rayLimit_rat (g γ) : rayLimit σ (g * global γ) = rayLimit σ g := by simp only [rayLimit, ← ray_comm _ (_ * _), ← mul_assoc, h.mul_rat]; simp only [ray_comm _ g]

theorem eventually_near (p : 0 < ε) : ∃ V ∈ 𝓝 (1 : GA k F), ∀ g, ∀ᶠ t in atBot, ∀ x, x * g⁻¹ ∈ V → σ (x * ray t) ≤ rayLimit σ g + ε := by
  obtain ⟨V, v, S, s, near⟩ := eventually_prod_iff.1 (h.near (half_pos p))
  refine ⟨_, v, fun g => ?_⟩
  filter_upwards [(h.tendsto_mul g).eventually s, h.eventually_le g (half_pos p)] with t s l x v
  have := near v s
  simp only [mul_assoc, inv_mul_cancel_left] at this; linarith

theorem continuous : Continuous (rayLimit σ) := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨V, v, near⟩ := h.eventually_near (half_pos p)
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g) v, (continuous_inv.const_mul g).tendsto' g 1 (mul_inv_cancel g) v] with x a b
  exact abs_lt.2 ⟨by linarith [h.rayLimit_le ((near x).mono fun _ l => l g b)], by linarith [h.rayLimit_le ((near g).mono fun _ l => l x a)]⟩

theorem step {u : GA k F} (r : Approaches atBot ray u) (p : 0 < ε) : ∀ᶠ A in R, ∀ g, g * u = A → rayLimit σ g ≤ σ A + ε :=
  (h.refine p).mono fun _ fine g e => h.rayLimit_le (fine (e ▸ r.mul_left (tendsto_const_nhds (x := g))))

theorem le_of_approaches {u : GA k F} (r : Approaches atBot ray u) (g) : rayLimit σ g ≤ rayLimit σ (g * u) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨t, a, b⟩ := (((h.tendsto_mul (g * u)).eventually (h.step r (half_pos p))).and (h.eventually_le (g * u) (half_pos p))).exists
  linarith [a (g * ray t) (by rw [mul_assoc, ray_comm, mul_assoc]), rayLimit_ray (σ := σ) g t]

variable [NeZero k]

theorem eventually_ge (p : 0 < ε) : ∀ᶠ g in R, rayLimit σ g ≤ σ g + ε := (h.step approaches_one p).mono fun g l => l g (mul_one g)

theorem eq_of_det {g g' : GA k F} (e : g.det = g'.det) : rayLimit σ g' = rayLimit σ g := by
  let H : Subgroup (GA k F) := {
    carrier := {u | ∀ g, rayLimit σ (g * u) = rayLimit σ g}
    one_mem' := fun g => by rw [mul_one]
    mul_mem' := fun a b g => by rw [← mul_assoc, b, a]
    inv_mem' := fun a g => by rw [← a, inv_mul_cancel_right] }
  have : g⁻¹ * g' ∈ H := by
    refine special_mem ?_ (fun ne c g => le_antisymm ?_ (h.le_of_approaches (approaches_transvection ne c) g)) (fun γ g => h.rayLimit_rat g γ)
      (by rw [map_mul, map_inv, e, inv_mul_cancel])
    · exact (Set.iInter_ofPred _ ▸ isClosed_iInter fun g => isClosed_eq (h.continuous.comp (continuous_const_mul g)) continuous_const :
        IsClosed {u | ∀ g, rayLimit σ (g * u) = rayLimit σ g})
    · refine (h.le_of_approaches (approaches_transvection ne (-c)) _).trans_eq (congrArg _ ((mul_assoc ..).trans (mul_eq_left.2 (Units.ext ?_))))
      exact (transvection_mul_transvection_same _ _ ne ..).trans (by simp)
  rw [← this g, mul_inv_cancel_left]

theorem rayLimit_eq (g g') : rayLimit σ g = rayLimit σ g' := by
  suffices ∀ g g', rayLimit σ g' ≤ rayLimit σ g from (this ..).antisymm (this ..)
  refine fun g g' => le_of_forall_pos_le_add fun ε p => ?_
  have δ : 0 < ε / 3 := by positivity
  obtain ⟨s, ⟨fine, far⟩, a⟩ := (((h.tendsto_mul g).eventually ((h.refine δ).and (h.recede (h.eventually_ge δ)))).and (h.eventually_le g δ)).exists
  have r := (approaches_corner 0 ((g * ray s).det⁻¹ * g'.det)).mul_left (tendsto_const_nhds (x := g * ray s))
  rw [mul_one] at r
  obtain ⟨t, b, c⟩ := ((fine r).and (far r)).exists
  rw [h.eq_of_det (g := g' * ray (t / k)), rayLimit_ray] at c
  · linarith
  rw [map_mul _ (g * ray s), det_corner, ← mul_assoc, mul_inv_cancel_left, map_mul, det_torus]
  congr 2; simp [mul_div_cancel₀, NeZero.ne k]

theorem eventually_le_const (p : 0 < ε) : ∀ᶠ g in R, σ g ≤ rayLimit σ 1 + 2 * ε := by
  obtain ⟨C, compact, reduce⟩ := RamanujanBound.Cusp.reduction k F
  obtain ⟨C', compact', coarse⟩ := exists_approaches F k
  obtain ⟨V, v, near⟩ := h.eventually_near p
  have K := compact.inv.mul compact'
  have low : ∀ᶠ q : ℝ × _ in atBot ×ˢ 𝓝ˢ (C⁻¹ * C'), σ (q.2 * ray q.1) ≤ rayLimit σ 1 + ε := K.mem_prod_nhdsSet_of_forall fun g _ =>
    ((near g).prod_mk (((continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g)).eventually_mem v)).mono fun q a => h.rayLimit_eq g 1 ▸ a.1 _ a.2
  obtain ⟨s, low, fine⟩ := (low.curry.and (h.tendsto_ray.eventually (h.compact (h.refine p) K))).exists
  have (g : GA k F) : ∃ c ∈ C⁻¹, ∃ t γ, ray s * c * torus F t = g * global γ := by
    obtain ⟨γ, t, -, c, m, e⟩ := reduce (g⁻¹ * ray s)
    exact ⟨c⁻¹, Set.inv_mem_inv.2 m, -t, γ, by rw [inv_mul_eq_iff_eq_mul.1 e, RamanujanBound.Cusp.torus_neg]; group⟩
  choose c m t γ e using this
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨c₀, m₀, lim⟩ := compact.inv.ultrafilter_le_nhds' (𝒰.map c) (univ_mem' (f := 𝒰.1) m)
  obtain ⟨A, a, r⟩ := coarse 𝒰 t fun j => tendsto_atBot.2 fun b =>
    ((h.compact (h.short j b) (compact.inv.image (continuous_const_mul (ray s)).inv)).filter_mono le).mono fun g l =>
      l _ ⟨c g, m g, rfl⟩ (γ g) _ ((eq_inv_mul_of_mul_eq (e g)).trans (mul_assoc ..).symm)
  replace fine := @fine _ (Set.mul_mem_mul m₀ a) 1
  rw [map_one, mul_one] at fine
  replace r := r.mul_left (Tendsto.const_mul (f := c) (ray s) lim)
  rw [mul_assoc, ray_comm s (c₀ * A)] at r
  filter_upwards [fine r] with g l
  rw [e, h.mul_rat] at l; linarith [low.self_of_nhdsSet _ (Set.mul_mem_mul m₀ a)]

theorem tendsto : Tendsto σ R (𝓝 (rayLimit σ 1)) := Metric.tendsto_nhds.2 fun ε p => by
  filter_upwards [h.eventually_ge (half_pos p), h.eventually_le_const (ε := ε / 4) (by positivity)] with g a b
  rw [h.rayLimit_eq g 1] at a; exact abs_lt.2 ⟨by linarith, by linarith⟩

end Refinable
end Grand.Refine
