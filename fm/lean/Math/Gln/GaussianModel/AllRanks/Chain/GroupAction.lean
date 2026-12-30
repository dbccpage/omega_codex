import Gln.GaussianModel.AllRanks.Chain.Symmetry
import Gln.GaussianModel.AllRanks.Chain.Blocks.RationalSubspaces

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j : ℕ} {w s : ℝ} {u : Fin n → 𝔸}

namespace SmoothedBallAction

theorem map_measure_eq {b b' : BlurredBall n j} (g : GL (Fin n) 𝔸) (e : (Fin j → ℚ) ≃ (Fin j → ℚ)) (r : b'.q' = g.1.map Prod.fst * b.q' * (g.1.map Prod.fst)ᵀ)
    (q : ∀ t, (b'.quad fun i => (t i : ℚ)) = b.quad fun i => e t i) (p : ∀ t, (b'.g *ᵥ fun i => (t i : ℚ)) = g.1.map Prod.fst *ᵥ b.g *ᵥ fun i => e t i)
    (f : ∀ t, b'.fin t = g.1.map Prod.snd *ᵥ b.fin (e t)) (a) : (b'.flow a).measure = (b.flow a).measure.map (g.1 *ᵥ ·) := by
  refine Measure.ext_of_lintegral _ fun F m => ?_
  have c := (continuous_mulVec g.1).measurable
  rw [lintegral_map m c, (b.flow a).lintegral_measure (f := fun x => F (g.1 *ᵥ x)) (m.comp c), BlurredBall.lintegral_measure _ m]
  refine (tsum_congr fun t => ?_).trans (e.tsum_eq _)
  rw [quad_flow, quad_flow, q, show (b'.flow a).q' = g.1.map Prod.fst * (b.flow a).q' * (g.1.map Prod.fst)ᵀ by simp [BlurredBall.flow, BallForms.flow, r],
    ← BallForms.map_gauss (b.flow a).q'_nonneg, lintegral_map (by exact m.comp (Continuous.measurable (by fun_prop))) (LinearMap.continuous_of_finiteDimensional _).measurable]
  refine congrArg _ (lintegral_congr fun v => congrArg F ?_)
  rw [mulVec_vec]
  exact congrArg₂ vec (congrArg (WithLp.toLp 2) ((congrArg (· + g.1.map Prod.fst *ᵥ v) (p t)).trans (mulVec_add ..).symm)) (f t)

theorem exists_map_eq (b : BlurredBall n j) (g : GL (Fin n) 𝔸) (z : b.q' ≠ 0) :
    ∃ b' : BlurredBall n j, b'.q' ≠ 0 ∧ ∀ a, (b'.flow a).measure = (b.flow a).measure.map (g.1 *ᵥ ·) := by
  let f := (finiteGL g).1.mulVecLin.restrictScalars ℚ ∘ₗ b.fin
  let Λ := ((lattice (Fin n) 1).comap f.toAddMonoidHom).toIntSubmodule
  have : Λ.IsLattice ℚ := by
    refine ⟨?_, eq_top_iff.2 fun t _ => ?_⟩
    · obtain ⟨N, h⟩ := (eventually_subset_lattice ((isCompact_lattice (q := 1)).image (continuous_const.matrix_mulVec continuous_id : Continuous ((finiteGL g)⁻¹.1 *ᵥ ·)))).exists
      refine (Submodule.fg_range ((N : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ).compLeft (Fin j))).of_le fun t m => ?_
      exact (b.fin_mem_lattice.1 (h _ ⟨(finiteGL g).1 *ᵥ b.fin t, m, by simp only [id, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩)).imp fun _ => Eq.symm
    obtain ⟨N, o, h⟩ := (divisible_ne_zero.and (eventually_mem_lattice (f t))).exists
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 o)).1 <| Submodule.subset_span <|
      show f _ ∈ lattice _ 1 by simpa [o] using smul_mem_lattice N h
  let B : Module.Basis (Fin j) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ (by simpa using Submodule.IsLattice.finrank_of_pi ℚ Λ)
  let e := (B.extendOfIsLattice ℚ).equivFun.symm
  have E (t) : e t = ∑ i, t i • (B i).1 := by simp [e]
  let gf : Matrix (Fin n) (Fin j) Zhat := .of fun i k => ⟨f (B k) i, mem_lattice_one.1 (B k).2 i⟩
  have F (t) : gf.map Zhat.subtype *ᵥ ratToFinite t = f (e t) := by
    rw [E, map_sum]; simp only [map_smul]; ext i; simp [gf, mulVec, dotProduct, Algebra.smul_def, mul_comm]
  obtain ⟨γ, G⟩ : ∃ γ : GL (Fin j) ℝ, ∀ t, (γ.1 *ᵥ fun i => (t i : ℚ)) = fun i => (e t i : ℝ) :=
    ⟨GeneralLinearGroup.map (Rat.castHom ℝ) ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp],
      by simp [← LinearMap.toMatrix'_comp]⟩, fun t => funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [LinearMap.toMatrix'_mulVec]; rfl)⟩
  have Q (t) : t ⬝ᵥ (γ.1ᵀ * b.q * γ.1) *ᵥ t = b.quad (γ.1 *ᵥ t) := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have q : (γ.1ᵀ * b.q * γ.1).PosSemidef := by simpa using b.q_nonneg.conjTranspose_mul_mul_same γ.1
  let A := b.toBallForms.act (realGL g)
  refine ⟨⟨⟨A.g * γ.1, _, A.q', b.rank_le, q, A.q'_nonneg, (BallForms.posDef_add_gram_iff q).2 fun t x y => ?_⟩, gf, Blocks.exists_left_inverse gf fun t m => ?_⟩,
    ?_, map_measure_eq g e.toEquiv rfl (fun t => (Q _).trans (congrArg b.quad (G t))) (fun t => ?_) F⟩
  · exact mulVec_injective_of_isUnit γ.isUnit ((A.eq_zero_of_quad ((Q t).symm.trans x) (by rwa [mulVec_mulVec])).trans (mulVec_zero _).symm)
  · rw [F] at m
    refine ⟨B.repr ⟨e t, m⟩, e.injective ((congrArg Subtype.val (B.sum_repr ⟨e t, m⟩)).symm.trans ?_)⟩
    refine .trans ?_ (E _).symm; simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  · exact fun o => z ((realGL g).isUnit.mul_right_eq_zero.1 (((isUnit_transpose _).2 (realGL g).isUnit).mul_left_eq_zero.1 o))
  · rw [← mulVec_mulVec, G, mulVec_mulVec]; rfl

end SmoothedBallAction

namespace Radii

def move (S : Radii n) (g : GL (Fin n) 𝔸) (p : 0 < w) : Radii n where
  green a b := ENNReal.ofReal w • (S.green a b).map (g.1 *ᵥ ·)
  add h k := by rw [← smul_add, ← Measure.map_add _ _ (continuous_mulVec _).measurable, S.add h k]
  eq_zero h := by simp [S.eq_zero h]
  pos l o := mul_ne_zero (ENNReal.ofReal_pos.2 p).ne'
    ((S.pos l ((continuous_mulVec g.1).tendsto' 0 0 (mulVec_zero _) o)).bot_lt.trans_le (Measure.le_map_apply (continuous_mulVec _).aemeasurable _)).ne'
  integrable φ a b := ((S.integrates a b).map_mulVec g φ).smul_measure ENNReal.ofReal_ne_top
  continuous φ s := by simpa only [integral_smul_measure, integral_map_mulVec] using! (S.continuous (g⁻¹ • φ) s).const_smul (ENNReal.ofReal w).toReal
  scale := S.scale
  scale_mul := S.scale_mul
  map_smul {k} z a b := by
    refine (MeasurePreserving.smul_measure ⟨(continuous_const_smul k).measurable, ?_⟩ _).map_eq
    rw [← S.map_smul z, Measure.map_map (continuous_const_smul k).measurable (continuous_mulVec _).measurable,
      Measure.map_map (continuous_mulVec _).measurable (continuous_const_smul k).measurable]
    simp only [Function.comp_def, mulVec_smul]
  infinite o := by
    rw [eq_top_iff, ← ENNReal.mul_top (ENNReal.ofReal_pos.2 p).ne', ← S.infinite ((continuous_mulVec g.1).tendsto' 0 0 (mulVec_zero _) o), ENNReal.mul_iSup]
    exact iSup_mono fun s => mul_le_mul_right (Measure.le_map_apply (continuous_mulVec _).aemeasurable _) _

variable {S : Radii n} (g : GL (Fin n) 𝔸) (p : 0 < w)

theorem integral_move (φ : Test (Fin n) ℝ) (a b) : ∫ x, φ x ∂(S.move g p).green a b = w * ∫ x, (g⁻¹ • φ) x ∂S.green a b :=
  (integral_smul_measure _ _).trans (by rw [integral_map_mulVec, ENNReal.toReal_ofReal p.le]; rfl)

theorem mem_stab_move (m : u ∈ S.stab s) : g.1 *ᵥ u ∈ (S.move g p).stab s := fun a b l => by
  refine (MeasurePreserving.smul_measure ⟨by fun_prop, ?_⟩ _).map_eq
  conv_rhs => rw [← m a b l]
  rw [Measure.map_map (by fun_prop) (continuous_mulVec _).measurable, Measure.map_map (continuous_mulVec _).measurable (by fun_prop)]
  simp only [Function.comp_def, mulVec_add]

theorem ae_move {a b} (h : ∀ᵐ x ∂S.green a b, x ∈ S.stab s) : ∀ᵐ x ∂(S.move g p).green a b, x ∈ (S.move g p).stab s :=
  Measure.ae_smul_measure ((Function.LeftInverse.isClosedEmbedding (inv_mulVec_mulVec g) (continuous_mulVec _) (continuous_mulVec _)).measurableEmbedding.ae_map_iff.2
    (h.mono fun _ => mem_stab_move g p)) _

theorem Tempered.move (h : S.Tempered) : (S.move g p).Tempered := fun N z => by
  obtain ⟨L, o, v⟩ : ∃ L ≠ 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → (g⁻¹ • φ).level ∣ L := by
    have c (g : GL (Fin n) 𝔸) : Continuous (g.1.map Prod.snd *ᵥ ·) := continuous_const.matrix_mulVec continuous_id
    have f (g : GL (Fin n) 𝔸) (x) : finite (g.1 *ᵥ x) = g.1.map Prod.snd *ᵥ finite x := congrArg finite (mulVec_vec g.1 (real x) (finite x))
    obtain ⟨L, o, a, b⟩ := (divisible_ne_zero.and ((eventually_subset_lattice ((isCompact_lattice (q := (N : ℚ)⁻¹)).image (c g⁻¹))).and
      (eventually_lattice_subset ((c g).tendsto' 0 0 (mulVec_zero _) ((isOpen_lattice (q := N) (mod_cast z)).mem_nhds (zero_mem _)))))).exists
    refine ⟨L, o, fun φ l => ?_⟩
    have H := Test.hasLevel_iff.2 ⟨z, l⟩
    refine Test.HasLevel.dvd ⟨o, fun {x} e => a _ ⟨_, H.support (x := g.1 *ᵥ x) e, by simp only [← f, inv_mulVec_mulVec]⟩, fun {x y} e m =>
      H.periodic (x := g.1 *ᵥ vec (real x) (finite x)) (y := g.1 *ᵥ vec (real y) (finite y)) (by simp only [mulVec_vec, real_vec, e]) ?_⟩
    rw [f, f, ← mulVec_sub]; exact b _ m
  obtain ⟨k, C, b⟩ := h L o
  obtain ⟨D, d, A⟩ := Test.gauge_act_le (E := ℝ) g⁻¹ k
  refine ⟨k, w * (|C| * (D * N ^ k)), fun φ l e s => (integral_smul_measure _ _).trans_le ?_⟩
  rw [integral_map (continuous_mulVec _).aemeasurable φ.continuous.abs.aestronglyMeasurable, ENNReal.toReal_ofReal p.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((b (g⁻¹ • φ) (v φ l) (by simpa) s).trans ?_) p.le
  have := (g⁻¹ • φ).seminorm_nonneg k
  grw [mul_assoc, mul_assoc, ← Test.gauge_le l z le_rfl, ← A, ← Test.seminorm_le_gauge, ← le_abs_self]

theorem BeginsSharp.move (h : S.BeginsSharp) : (S.move g p).BeginsSharp := fun s =>
  (h s).imp (fun a q r => (a q r).map g fun _ => mem_stab_move g p) fun k => ⟨fun a => ae_move g p (k.1 a), k.2⟩

theorem BeginsBlurred.move (h : S.BeginsBlurred) : (S.move g p).BeginsBlurred := by
  obtain ⟨j, b, z, ρ, pos, q, m, l, e, k⟩ := h
  obtain ⟨b', q, E⟩ := SmoothedBallAction.exists_map_eq b g q
  have r : (range fun t => ρ (t / w)) = range ρ := (Equiv.divRight₀ w p.ne').surjective.range_comp ρ
  refine ⟨j, b', w * z, fun t => ρ (t / w), mul_pos p pos, q, m.comp (strictMono_id.div_const p), r ▸ l, fun t t' o φ => ?_, fun s m _ _ => ae_move g p (k s (r ▸ m) _ _)⟩
  rw [integral_move, e _ _ (by gcongr), ← smul_eq_mul, ← intervalIntegral.integral_comp_div _ p.ne']; simp only [E, integral_map_mulVec, div_div]

end Radii

def Side.move (S : Side n) (g : GL (Fin n) 𝔸) (p : 0 < w) : Side n := ⟨S.toRadii.move g p, S.tempered.move g p, S.kind.imp (·.move g p) (·.move g p)⟩

instance : SMul (GL (Fin n) 𝔸) (Chain n) where
  smul g c := ⟨c.fwd.move g one_pos, c.bwd.move (dualGL g) (absDet_pos g⁻¹), c.dim_ne_zero, fun φ a b => by
    refine (Radii.integral_move g one_pos _ a b).trans (.trans ?_ (Radii.integral_move (dualGL g) (absDet_pos g⁻¹) φ _ _).symm)
    simp only [← c.dual, Test.mirror_act, map_inv, dualGL_dualGL, absDet_dualGL, inv_inv, Test.smul_apply, smul_eq_mul, integral_const_mul, one_mul,
      inv_mul_cancel_left₀ (absDet_pos g).ne'], fun φ a b => by
    refine (Radii.integral_move (dualGL g) (absDet_pos g⁻¹) _ a b).trans (.trans ?_ (Radii.integral_move g one_pos φ _ _).symm)
    simp only [← c.dual', Test.mirror_act, map_inv, Test.smul_apply, smul_eq_mul, integral_const_mul, one_mul]⟩

theorem ext_of_green {c c' : Chain n} (f : c.fwd.green = c'.fwd.green) (a : c.fwd.scale = c'.fwd.scale) (b : c.bwd.scale = c'.bwd.scale) : c = c' := by
  have e : c.bwd.green = c'.bwd.green := funext₂ fun s t => (c.bwd.integrates _ _).ext (c'.bwd.integrates _ _) fun φ => by
    rw [← neg_neg s, ← neg_neg t, ← c.dual, ← c'.dual, f]
  have key {S T : Side n} (a : S.green = T.green) (b : S.scale = T.scale) : S = T := by obtain ⟨⟨⟩⟩ := S; obtain ⟨⟨⟩⟩ := T; congr
  have := key f a; have := key e b
  cases c; cases c'; congr

theorem carries_smul (c : Chain n) (g : GL (Fin n) 𝔸) : c.Carries (g • c) g (.refl ℝ) := fun a b =>
  show _ = ENNReal.ofReal 1 • (c.fwd.green a b).map (g.1 *ᵥ ·) by rw [ENNReal.ofReal_one, one_smul]

instance : MulAction (GL (Fin n) 𝔸) (Chain n) where
  one_smul c := ext_of_green (funext₂ fun a b => (c.carries_smul 1 a b).symm.trans (by simp)) rfl rfl
  mul_smul g h c := ext_of_green (funext₂ fun a b => (c.carries_smul _ a b).symm.trans <| .trans (by
    rw [← show _ = (h • c).fwd.green a b from c.carries_smul h a b, Measure.map_map (continuous_mulVec _).measurable (continuous_mulVec _).measurable]
    simp only [Function.comp_def, mulVec_mulVec, Units.val_mul]) ((h • c).carries_smul g a b)) rfl rfl

end Grand.Chain
