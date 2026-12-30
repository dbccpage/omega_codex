import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.CommonRegularSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ContractedCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PencilFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.MajorantDegrees

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex majorant)

variable {P Q : Type} [Divisors P] [Divisors Q] {n o : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {c : P → Chain (base n)}

variable (o c) in
def IsLargeOrder : Prop := base n < o ∧ ∃ C ≥ 0, ∀ f p, |(c p).G f| ≤ f.gauge o * (C * majorant p)

theorem eventually_gauged (k : IsChains c) : ∀ᶠ o in atTop, IsLargeOrder o c := by
  obtain ⟨l, C, h⟩ := k.bound
  refine (eventually_gt_atTop _).and ((eventually_ge_atTop l).mono fun o le => ⟨|C|, abs_nonneg C, fun f p => ?_⟩)
  have := f.gauge_nonneg l; have := (Divisors.majorant_pos p).le
  grw [h, le_abs_self C, f.gauge_mono le]; exact le_of_eq (by ring)

theorem IsLargeOrder.smul (h : IsLargeOrder o c) (g : GL (Fin (base n)) 𝔸) : IsLargeOrder o (g • c ·) := by
  refine ⟨h.1, ?_⟩
  obtain ⟨⟨C, C0, gauge⟩, ⟨D, A, moved⟩, I, I0, int⟩ := And.intro h.2 (And.intro (Test.LevelSeminormBound.of_unit g⁻¹⁻¹) (Test.norm_integral_le (ι := Fin (Graph.base n)) (E := ℝ)))
  let x := g⁻¹ • Chain.origin (Graph.base n); let y := g⁻¹ • Test.mirror (Chain.origin (Graph.base n))
  have := x.gauge_nonneg o; have := y.gauge_nonneg o
  refine ⟨(|(D * A) ^ o| + x.gauge o + I * y.gauge o) * C, by positivity, fun f p => ?_⟩
  have := f.gauge_nonneg o; have := (Divisors.majorant_pos p).le
  replace int : |∫ x, f x| ≤ I * f.gauge o := (int f).trans (mul_le_mul_of_nonneg_left (f.gauge_mono (by simpa using h.1)) I0.le)
  grw [Chain.smul_G, abs_sub, abs_sub, abs_mul, abs_mul, gauge, gauge, gauge, (moved.gauge_le (Test.act_apply g⁻¹ f) o).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ‹_›),
    int, show |f 0| ≤ _ from f.norm_le_gauge o 0]
  exact le_of_eq (by ring)

theorem isChains_smul (k : IsChains c) (g : GL (Fin (base n)) 𝔸) (fixed : ∀ p, (g • c p).IsFixed) : IsChains (g • c ·) := by
  obtain ⟨o, h⟩ := (eventually_gauged k).exists
  refine ⟨fixed, fun f => ?_, o, (h.smul g).2.imp fun C h f p => (h.2 f p).trans_eq (by ring)⟩
  simpa only [Chain.smul_G, map_sub, map_smul, smul_eq_mul] using k.unit (g⁻¹ • f - f 0 • g⁻¹ • Chain.origin (base n) - (∫ x, f x) • g⁻¹ • Test.mirror (Chain.origin (base n)))

theorem IsLargeOrder.convex {c : Q → Chain (base n)} {ι : P → Q} {u} (h : IsLargeOrder o (c ∘ ι)) (k : IsChains (c ∘ ι)) (own : Exact.IsOwn o c 0 u) : IsConvex (u ∘ ι) := by
  obtain ⟨C, C0, gauge⟩ := h.2
  refine Divisors.limit_mem fun ε z => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z C
  obtain ⟨v, built, near⟩ := own.near δ pos
  refine ⟨v ∘ ι, (built.comp ι).rec (fun f => Divisors.unit_mem (k.unit f)) (fun _ => IsConvex.zero.congr (by simp)) (fun _ _ => Divisors.add_mem) (fun z _ a => IsConvex.const_mul a z)
    fun _ _ => Divisors.sup_mem, fun p => ?_⟩
  have := (Divisors.majorant_pos p).le
  exact (near (ι p) (C * majorant p) (by positivity) (gauge · p)).trans (by grw [← small]; exact le_of_eq (by simp; ring))

theorem isStrict_comp {c : Q → Chain (base n)} {ψ N d M V} (h : Infinity.True.Base.IsStrict c ψ N d M V) {ι : P → Q} (concavity : IsConvex (-V ∘ ι)) :
    Infinity.True.Base.IsStrict (c ∘ ι) ψ N d M (V ∘ ι) := ⟨concavity, fun _ _ e => h.base e, h.order.imp fun _ => .imp_right (· <| ι ·)⟩

theorem slow_pos {c : Chain (base n)} : IsQuaternion c → 0 < c.mirror.z | ⟨_, _, h⟩ => h.mirror_z ▸ div_pos h.1 (Real.sqrt_pos.2 h.det_pos)

theorem isQuaternion_scale {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (s : ℝ) (p : Pair n) : IsQuaternion (Exact.scale s p).det ↔ IsQuaternion p.det := by
  have key (p : Pair n) : IsQuaternion p.det ↔ 0 < p.det.z ∧ 0 < p.det.mirror.z :=
    ⟨fun h => ⟨h.2.choose_spec.1, slow_pos h⟩, fun h => (isQuaternion_det hi two (h.1.trans_eq (legs_det p).1) (h.2.trans_eq (legs_det p).2)).1⟩
  rw [key, key, show (Exact.scale s p).det = (Exact.shrink _ s).1 • p.det from rfl, Chain.smul_z, FormsAsCovers.Summit.Cover.mirror_z_smul p.det_fixed,
    mul_pos_iff_of_pos_left (inv_pos.2 (𝔸.absDet_pos _))]

theorem capped_of_smul (k : IsChains c) (g : linearGL (base n)) (same : ∀ p, IsQuaternion (g.1 • c p) ↔ IsQuaternion (c p)) :
    Scales.capped (g.1 • c ·) ≤ Scales.capped c := fun D ⟨L, cv, le, C, pole⟩ => by
  have slow p := FormsAsCovers.Summit.Cover.mirror_z_smul (k.fixed p) g
  refine ⟨L, cv, fun p h => le p ⟨(Chain.smul_z ..).trans h.1, (slow p).trans (mul_eq_zero_of_right _ h.2)⟩, |C| * (1 ⊔ (𝔸.absDet g.1)⁻¹), fun p h => ?_⟩
  have x := (c p).z_nonneg; have := (c p).mirror.z_nonneg; have := 𝔸.absDet_pos g.1
  grw [pole p ((same p).2 h), slow, Chain.smul_z, mul_assoc, mul_add (_ ⊔ _)]
  gcongr; exacts [le_abs_self C, le_mul_of_one_le_left x le_sup_left, le_sup_right]

theorem slow_smul {N} [NeZero N] (G : Tests.Hecke.Good n N) {c : Chain (base n)} (f : c.IsFixed) (g : linearGL (base n)) :
    (g.1 • c).fieldMirror.zFin G.v = (𝔸.absDet g.1)⁻¹ * c.fieldMirror.zFin G.v := by
  refine mul_right_cancel₀ (GraphBandOrders.step_pos (v := G.v)).ne' ?_
  rw [mul_assoc, (Period.Local.zeros_fieldAnomaly G f.isFixed_fieldMirror).1, (Period.Local.zeros_fieldAnomaly G (f.smul g.2).isFixed_fieldMirror).1, (FormsAsCovers.Graph.fieldAnomaly_smul f g _).2,
    mul_max_of_nonneg _ _ (inv_pos.2 (𝔸.absDet_pos _)).le, mul_zero]

end FormsAsCovers.Summit.Far.Boxes
