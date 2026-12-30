import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ProjectiveCharts
import Gln.GaussianModel.Arakelov.Hodge.ChernForms.ProjectorForms

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology Set GeneralLinearForms.KahlerHodge.ConeTangentSpaces
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.ProjectiveKahler

theorem smooth_pull {V V' : Type} [Plane V] [Plane V'] {F : V' → V} {α : V → Ext V} {x} (h : ContDiffAt ℝ ∞ F x) (a : ContDiffAt ℝ ∞ α (F x)) : ContDiffAt ℝ ∞ (pull F α) x := by
  let b := Module.finBasis ℂ (Ext V)
  have : pull F α = fun y => ∑ k, b.coord k (α (F y)) • pull F (fun _ => b k) y := by
    ext y; simp only [pull_apply, ← map_smul, ← map_sum]; simp
  exact this ▸ .sum fun k _ => ((smooth_linear (b.coord k) a).comp x h).smul (pull_const h _).1

theorem res_mem {S : Blocks} {α : Ambient S} (h : Basic α) : res α ∈ basic S := ⟨α, h, rfl⟩

theorem d_mem {S : Blocks} {α : Ambient S} (h : Basic α) : res (d α) ∈ basic S := by
  induction h with
  | fn h => exact ⟨_, Basic.df h, res_congr fun x m => (d_fn (h.smooth m).diff).symm⟩
  | df h => exact ⟨_, Basic.zero, res_congr fun x m => (d_d (h.smooth m)).symm⟩
  | add a b h k => exact a.d_add b ▸ add_mem h k
  | mul a b h k => exact a.d_mul b ▸ add_mem (mul_mem h (res_mem b)) (mul_mem (res_mem a.par) k)

variable {P : Factor} {X : Type} [TopologicalSpace X] {R : UnitaryFrameReading P X} {C : Patch P} {c : Chart P.d X} {α β : Ambient P.blocks}

theorem smooth_up {t} (m : t ∈ C.B) : ContDiffAt ℝ ∞ (up ∘ C.φ) t := up.contDiff.comp_contDiffAt t ((diffAt C m).restrict_scalars ℝ)

theorem Good.loc (g : Good R C c) (H : ExteriorInnerProductProperties P.d) (h : res α ∈ basic P.blocks) : EqOn (c.loc (R.ev (res α))) (pull (up ∘ C.φ) α) C.B := by
  intro t m
  obtain ⟨β, b, e⟩ := h
  replace e : res β = res α := e
  have D : fderiv ℝ (up ∘ C.φ) t = amb ((fderiv ℂ C.φ t).restrictScalars ℝ) :=
    (up.toContinuousLinearMap.hasFDerivAt.comp t (((diffAt C m).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)).fderiv
  have s := c.y.map_target (g.target.ge m)
  have φ := g.φ _ s
  have T := g.T _ s
  rw [c.y.right_inv (g.target.ge m)] at φ T
  rw [pull_apply, D, Function.comp, ← map_res H e (C.mem t m).1 fun v => (C.tangent t m _).2 ⟨v, 0, by simp⟩, ← e, Chart.loc, R.ev_res, Ext.map_map, φ]
  refine (map_basic H b (inv_ne_zero (g.source.le s).1) (L := ((R.u _).restrictScalars ℝ).comp (c.B t)) fun v => ?_).symm
  simpa [Chart.B] using T ((c.T (c.y.symm t)).symm v)

theorem Good.smooth (g : Good R C c) (H : ExteriorInnerProductProperties P.d) (b : Basic α) : ContDiffOn ℝ ∞ (c.loc (R.ev (res α))) C.B :=
  ContDiffOn.congr (fun t m => (smooth_pull (smooth_up m) (b.smooth (up_locus.2 (C.mem t m).1))).contDiffWithinAt) (g.loc H (res_mem b))

theorem Good.d_eq (g : Good R C c) (H : ExteriorInnerProductProperties P.d) (b : Basic α) : EqOn (c.loc (R.ev (res (d α)))) (d (c.loc (R.ev (res α)))) C.B := fun t m => by
  rw [g.loc H (d_mem b) m, ← d_pull (smooth_up m) (b.smooth (up_locus.2 (C.mem t m).1))]
  exact (d_congr ((g.loc H (res_mem b)).eventuallyEq_of_mem (C.isOpen.1.mem_nhds m))).symm

theorem loc_inj {a b : X → Ext (E P.d)} {x} (m : x ∈ c.y.source) (e : c.loc a (c.y x) = c.loc b (c.y x)) : a x = b x := by
  have := congrArg (Ext.map ((c.T x).toContinuousLinearMap.restrictScalars ℝ)) e
  have i : (c.B (c.y x)).comp ((c.T x).toContinuousLinearMap.restrictScalars ℝ) = .id ℝ _ := ContinuousLinearMap.ext fun v => by simp [Chart.B, c.y.left_inv m]
  simpa only [Chart.loc, Ext.map_map, i, Ext.map_id, c.y.left_inv m] using this

theorem ev_d (H : ExteriorInnerProductProperties P.d) (h : Patched P) (a : Basic α) (b : Basic β) (e : R.ev (res α) = R.ev (res β)) : R.ev (res (d α)) = R.ev (res (d β)) := by
  ext x
  obtain ⟨C, c, g, m⟩ := exists_chart R h x
  have := g.target.le (c.y.map_source m)
  exact loc_inj m (by rw [g.d_eq H a this, g.d_eq H b this, e])

theorem exists_basic (a : (basic P.blocks).map R.ev) : ∃ α, Basic α ∧ a.1 = R.ev (res α) := by
  obtain ⟨_, _, ⟨α, b, rfl⟩, rfl⟩ := a
  exact ⟨α, b, rfl⟩

theorem exists_D (H : ExteriorInnerProductProperties P.d) (h : Patched P) : ∃ D : Module.End ℂ ((basic P.blocks).map R.ev), ∀ α, Basic α → ∀ a, a.1 = R.ev (res α) → (D a).1 = R.ev (res (d α)) := by
  choose s b e using exists_basic (R := R)
  let D (a : (basic P.blocks).map R.ev) : (basic P.blocks).map R.ev := ⟨R.ev (res (d (s a))), _, d_mem (b a), rfl⟩
  have k (α) (l : Basic α) (a) (q : a.1 = R.ev (res α)) : (D a).1 = R.ev (res (d α)) := ev_d H h (b a) l ((e a).symm.trans q)
  refine ⟨⟨⟨D, fun x y => Subtype.ext ?_⟩, fun z x => Subtype.ext ?_⟩, k⟩
  · rw [k _ ((b x).add (b y)) _ (by rw [map_add, map_add, ← e, ← e]; rfl), (b x).d_add (b y), map_add]; rfl
  · refine (k _ ((b x).smul z) _ (by rw [map_smul, map_smul, ← e]; rfl)).trans ?_
    rw [d_smul, map_smul, map_smul]; rfl

end ProjectiveKahler
open ProjectiveKahler

theorem s_kahler : St_kahler := by
  intro P X _ R H h
  obtain ⟨D, k⟩ := exists_D (R := R) H h
  choose C c g m using exists_chart R h
  obtain ⟨κ, ⟨b, z⟩, e⟩ := Subalgebra.smul_mem _ (pure_fubini (S := P.blocks) ()).1 (Real.pi : ℂ)
  replace e : res κ = _ := e
  refine ⟨{ Ω := (basic P.blocks).map R.ev, D := D, chart := c, mem := m
            smooth x a := ?_
            d_eq x a := ?_
            extend x f s l le := ?_
            k := ⟨R.ev (res κ), _, res_mem b, rfl⟩
            k_eq x := ?_
            closed := Subtype.ext ((k κ b _ rfl).trans (by rw [z, map_zero]; rfl))
            frame := R.frame }, rfl, fun α b => ⟨d_mem b, k α b⟩⟩
  · obtain ⟨α, b, e⟩ := exists_basic a
    rw [e, (g x).target]; exact (g x).smooth H b
  · obtain ⟨α, b, e⟩ := exists_basic a
    rw [k α b a e, e, (g x).target]; exact (g x).d_eq H b
  · obtain ⟨F, s, e⟩ := (g x).extend s l le
    refine ⟨_, res_mem (.fn s), funext fun y => (R.ev_res _ y).trans ?_⟩
    rw [fn_apply, map_smul, map_one, e]
  · change R.ev (res κ) x = _
    rw [e, map_smul, Pi.smul_apply, R.ev_fubini, smul_smul, mul_inv_cancel₀ (by simp), one_smul]

end GeneralLinearForms.KahlerHodge
