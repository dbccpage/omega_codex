import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs
import Gln.GaussianModel.AllRanks.Chart.FullBalls

noncomputable section
namespace Grand

open MeasureTheory Matrix Tube 𝔸
open scoped SchwartzMap

variable {n j : ℕ} [HasField n] {N : Window} {R : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (n) in
def twistE : Euc (Fin n) ≃ₗᵢ[ℝ] Euc (Fin n) :=
  ⟨.ofInvolutive (realMap (twist n).1).toLinearMap fun u => by ext i; simp [realMap_twist, ← mul_assoc], norm_realMap_twist n⟩

theorem twistE_eq (u) : twistE n u = realMap (twist n).1 u := rfl

theorem twistE_apply (u i) : twistE n u i = restrictionCoordinateSign n i * u i := realMap_twist n u i

theorem twistE_eq_mulVec (u : Euc (Fin n)) : twistE n u = WithLp.toLp 2 ((twistIn n ℝ).1 *ᵥ u) := by ext i; rw [twistE_apply, twistIn_mulVec]

@[simp] theorem twistE_twistE (u) : twistE n (twistE n u) = u := (twistE n).symm_apply_apply u

def twistS : 𝓢(Euc (Fin n), E) →L[ℝ] 𝓢(Euc (Fin n), E) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (twistE n).toContinuousLinearEquiv

@[simp] theorem twistS_apply (φ : 𝓢(Euc (Fin n), E)) (u) : twistS φ u = φ (twistE n u) := rfl

theorem coe_twistS (φ : 𝓢(Euc (Fin n), E)) : ⇑(twistS φ) = fun u => φ (twistE n u) := rfl

theorem twistS_apply_zero (φ : 𝓢(Euc (Fin n), E)) : twistS φ 0 = φ 0 := by simp

@[simp] theorem twistS_twistS (φ : 𝓢(Euc (Fin n), E)) : twistS (twistS φ) = φ := by ext; simp

@[simp] theorem size_twistS (k) (φ : 𝓢(Euc (Fin n), E)) : Schwartz.size k (twistS φ) = Schwartz.size k φ :=
  have h (φ : 𝓢(Euc (Fin n), E)) : Schwartz.size k (twistS φ) ≤ Schwartz.size k φ := Schwartz.size_le_iff.2 fun j l u => by
    rw [show ⇑(twistS φ) = φ ∘ twistE n from rfl, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, ← (twistE n).norm_map u]
    exact Schwartz.size_le_iff.1 le_rfl j l _
  (h φ).antisymm (by simpa using h (twistS φ))

theorem Test.slice_twist_zero (θ : Test (Fin n) E) : (twist n • θ).slice 0 = twistS (θ.slice 0) := by
  ext u
  rw [slice_apply, twist_apply, Chain.mulVec_vec, mulVec_zero]; rfl

theorem Window.Fits.twist {θ : Test (Fin n) E} (h : N.Fits θ) : N.Fits ⇑(twist n • θ) where
  support e := (finite_twist_mem n).1 (h.support (by rwa [Test.twist_apply] at e))
  periodic {x y} a b := by
    rw [Test.twist_apply, Test.twist_apply]
    refine h.periodic (by rw [real_mulVec, real_mulVec, a]) ?_
    have := (finite_twist_mem n (x := x - y)).2 b
    rwa [mulVec_sub] at this

namespace BallForms

theorem Q_twist (F : BallForms n j) : (F.act (twistIn n ℝ)).Q = F.Q := by
  have i : (twistIn n ℝ).1⁻¹ = (twistIn n ℝ).1 := inv_eq_left_inv (val_twistIn_mul_self ..)
  have e : 1 + (twistIn n ℝ).1 * F.q' * (twistIn n ℝ).1 = (twistIn n ℝ).1 * (1 + F.q') * (twistIn n ℝ).1 := by
    rw [mul_add, add_mul, mul_one, val_twistIn_mul_self]
  have c (A : Matrix (Fin n) (Fin j) ℝ) : (twistIn n ℝ).1 * ((twistIn n ℝ).1 * A) = A := by rw [← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul]
  simp only [Q, form, act, transpose_mul, transpose_twistIn, e]
  simp only [Matrix.mul_inv_rev, i, Matrix.mul_assoc, c]

theorem shapeLE_twist {F : BallForms n n} (h : F.coords.ShapeLE R) : (F.act (twistIn n ℝ)).coords.ShapeLE R :=
  ⟨(proper _).1, h.one_le, by simpa only [coords_Q, Q_twist] using h.lower, by simpa only [coords_Q, Q_twist] using h.upper⟩

theorem heightLE_twist {F : BallForms n n} (h : F.coords.HeightLE R) : (F.act (twistIn n ℝ)).coords.HeightLE R := ⟨shapeLE_twist h.1, fun ξ => by
  have := h.blur ((twistIn n ℝ).1 *ᵥ ξ)
  rw [← quad_conj, dotProduct_mulVec, ← mulVec_transpose, transpose_twistIn, mulVec_mulVec, val_twistIn_mul_self, one_mulVec] at this
  simpa only [coords_q', act, transpose_twistIn] using this⟩

end BallForms

namespace AtomicBall

variable (B : AtomicBall n N)

def twisted : AtomicBall n N := B.act (twistIn n ℝ) (twistIn n (ZMod N.size))

theorem twisted_ball (f : FramedBall n N j) : f.ball.twisted = (f.act (twistIn n ℝ) (twistIn n (ZMod N.size))).ball := rfl

@[simp] theorem twisted_zero : (0 : AtomicBall n N).twisted = 0 := Chain.act_zero_ball ..

@[simp] theorem twisted_twisted : B.twisted.twisted = B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine congrArg FramedBall.ball (FramedBall.ext ?_ rfl ?_ ?_ ?_) <;> simp only [FramedBall.act, BallForms.act, transpose_twistIn]
  · rw [← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul]
  · rw [← mul_assoc, ← mul_assoc, val_twistIn_mul_self, one_mul, mul_assoc, val_twistIn_mul_self, mul_one]
  · ext a; simp
  · rw [← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul]

@[simp] theorem rank_twisted : B.twisted.rank = B.rank := by obtain ⟨j, f, rfl⟩ := B.exists_frame; rfl

theorem q'_twisted : B.twisted.q' = (twistIn n ℝ).1 * B.q' * (twistIn n ℝ).1ᵀ := by obtain ⟨j, f, rfl⟩ := B.exists_frame; rfl

@[simp] theorem isSharp_twisted : B.twisted.IsSharp ↔ B.IsSharp :=
  ⟨fun h => B.twisted_twisted ▸ (Chain.sharp_act _ _ h).1, fun h => (Chain.sharp_act _ _ h).1⟩

@[simp] theorem density_twisted : B.twisted.density = B.density := by
  by_cases h : B.rank = n
  · obtain ⟨j, f, rfl⟩ := B.exists_frame
    obtain rfl : j = n := h
    rw [twisted_ball, density_ball, density_ball]
    refine congrArg₂ (fun (a : ℕ) (Q : Matrix (Fin j) (Fin j) ℝ) => a * (√Q.det)⁻¹) ?_ f.Q_twist
    exact AddSubgroup.card_map_of_injective (mulVec_injective_of_isUnit (twistIn j _).isUnit)
  · rw [density_of_rank h, density_of_rank (by simpa)]

theorem move_twisted (a) : B.twisted.move a = (B.move a).twisted := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [twisted_ball, move_ball, move_ball, twisted_ball]
  exact congrArg FramedBall.ball (FramedBall.ext rfl rfl (by simp [FramedBall.move, FramedBall.act, BallForms.flow, BallForms.act]) rfl rfl)

@[simp] theorem shapeLE_twisted : B.twisted.ShapeLE R ↔ B.ShapeLE R :=
  have h (B : AtomicBall n N) : B.ShapeLE R → B.twisted.ShapeLE R := fun ⟨f, e, h⟩ => ⟨_, e ▸ (twisted_ball f).symm, BallForms.shapeLE_twist h⟩
  ⟨fun k => B.twisted_twisted ▸ h _ k, h B⟩

@[simp] theorem heightLE_twisted : B.twisted.HeightLE R ↔ B.HeightLE R :=
  have h (B : AtomicBall n N) : B.HeightLE R → B.twisted.HeightLE R := fun ⟨f, e, h⟩ => ⟨_, e ▸ (twisted_ball f).symm, BallForms.heightLE_twist h⟩
  ⟨fun k => B.twisted_twisted ▸ h _ k, h B⟩

theorem zeroMass_twisted (φ : Euc (Fin n) → ℝ) : B.twisted.zeroMass φ = B.zeroMass fun u => φ (twistE n u) := by
  have p : B.q'.PosSemidef := by obtain ⟨j, f, rfl⟩ := B.exists_frame; exact f.q'_nonneg
  rw [zeroMass, q'_twisted, ← BallForms.map_gauss p, show ⇑(toEuclideanLin (twistIn n ℝ).1) = twistE n from funext fun u => (twistE_eq_mulVec u).symm]
  exact (twistE n).toHomeomorph.measurableEmbedding.integral_map φ

end AtomicBall

@[simp] theorem Tube.exactCut_twisted (k a) (B : AtomicBall n N) : exactCut N k a B.twisted = exactCut N k a B := by
  rw [exactCut, AtomicBall.move_twisted, AtomicBall.density_twisted, exactCut]

end Grand
