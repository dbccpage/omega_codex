import Gln.GaussianModel.AllRanks.Limit.TwistBall
import Gln.GaussianModel.AllRanks.Chain.Fixed

namespace Grand

open MeasureTheory Matrix 𝔸 Set
open scoped SchwartzMap

variable {n : ℕ} [HasField n] {N : Window} {R : ℝ}

namespace Chain

variable (c : Chain n) (N) (M : ℕ) [NeZero M]

variable (n) in
theorem join_twistIn : join (twistIn n ℝ) (twistIn n Zhat) = twist n := by
  rw [join, map_twistIn, ← realGL_twist, ← finiteGL_twist]; rfl

@[simp] theorem times_twist : (twist n • c).times M = c.times M := Set.ext fun t => by
  simpa [join_twistIn] using c.mem_times_smul (t := t) M (twistIn n ℝ) (twistIn n Zhat)

theorem mass_twist (t φ) : (twist n • c).mass M t φ = c.mass M t (twist n • φ) := by
  simpa [join_twistIn] using c.smul_mass M (twistIn n ℝ) (twistIn n Zhat) t φ

theorem mem_group_twist {t x} : x ∈ (twist n • c).group M t ↔ (twist n).1 *ᵥ x ∈ c.group M t := by
  simpa [join_twistIn] using c.mem_group_smul (t := t) (x := (twist n).1 *ᵥ x) M (twistIn n ℝ) (twistIn n Zhat)

theorem atoms_twist (t) : (twist n • c).atoms N t = (c.atoms N t).map (movePoint (twistIn n ℝ) (twistIn n (ZMod N.size))) := by
  simpa [join_twistIn] using c.smul_atoms N (twistIn n ℝ) (twistIn n Zhat) t

@[simp] theorem ball_twist (t) : (twist n • c).ball N t = (c.ball N t).twisted := by
  simpa [join_twistIn, AtomicBall.twisted] using c.smul_ball N (twistIn n ℝ) (twistIn n Zhat) t

theorem total_twist (F) : (twist n • c).total N F = c.total N fun B => F B.twisted := by simp [total]

@[simp] theorem fullTimes_twist : (twist n • c).fullTimes M = c.fullTimes M := by simp [fullTimes]

@[simp] theorem inTube_twist : (twist n • c).InTube ↔ c.InTube := by simp [InTube]

@[simp] theorem times_fieldMirror : c.fieldMirror.times M = c.mirror.times M := times_twist ..

theorem mass_fieldMirror (t φ) : c.fieldMirror.mass M t φ = c.mirror.mass M t (twist n • φ) := mass_twist ..

@[simp] theorem ball_fieldMirror (t) : c.fieldMirror.ball N t = (c.mirror.ball N t).twisted := ball_twist ..

@[simp] theorem total_fieldMirror (F) : c.fieldMirror.total N F = c.mirror.total N fun B => F B.twisted := total_twist ..

@[simp] theorem fullTimes_fieldMirror : c.fieldMirror.fullTimes M = c.mirror.fullTimes M := fullTimes_twist ..

@[simp] theorem inTube_fieldMirror : c.fieldMirror.InTube ↔ c.InTube := (inTube_twist _).trans c.inTube_mirror

end Chain

namespace Tube

variable {c : Chain n}

@[simp] theorem twist_mem_Omega : twist n • c ∈ Omega N R ↔ c ∈ Omega N R := by simp [Omega]

@[simp] theorem twist_mem_OmegaStar : twist n • c ∈ OmegaStar N R ↔ c ∈ OmegaStar N R := by simp [OmegaStar]

@[simp] theorem fmirror_mem_Omega : c.fieldMirror ∈ Omega N R ↔ c.mirror ∈ Omega N R := twist_mem_Omega

@[simp] theorem fmirror_mem_OmegaStar : c.fieldMirror ∈ OmegaStar N R ↔ c.mirror ∈ OmegaStar N R := twist_mem_OmegaStar

variable (c)

@[simp] theorem stay_twist : stay N R (twist n • c) = stay N R c := by
  rw [stay, Chain.total_twist]; exact congrArg _ (funext fun B => by rw [B.heightLE_twisted])

@[simp] theorem stay_fmirror : stay N R c.fieldMirror = stay N R c.mirror := stay_twist _

@[simp] theorem total_exactCut_twist (k a) : (twist n • c).total N (exactCut N k a) = c.total N (exactCut N k a) := by simp [Chain.total_twist]

theorem total_exactCut_fmirror (k a) : c.fieldMirror.total N (exactCut N k a) = c.mirror.total N (exactCut N k a) := total_exactCut_twist ..

theorem hodge_twist_cut (χ : AtomicBall n N → ℝ) (φ) : hodge χ φ (twist n • c) = hodge (fun B => χ B.twisted) (fun u => φ (twistE n u)) c := by
  simp only [hodge, Chain.total_twist, AtomicBall.zeroMass_twisted]

@[simp] theorem hodge_twist (k a) (φ : 𝓢(Euc (Fin n), ℝ)) : hodge (exactCut N k a) φ (twist n • c) = hodge (exactCut N k a) (twistS φ) c := by
  simp only [hodge_twist_cut, exactCut_twisted, coe_twistS]

@[simp] theorem hodge_fmirror (k a) (φ : 𝓢(Euc (Fin n), ℝ)) : hodge (exactCut N k a) φ c.fieldMirror = hodge (exactCut N k a) (twistS φ) c.mirror := hodge_twist ..

theorem hodge'_eq_fmirror (k) (φ : 𝓢(Euc (Fin n), ℝ)) : hodge' N k φ c = hodge (exactCut N (-k) 0) (twistS φ) c.fieldMirror := by
  rw [hodge_fmirror, twistS_twistS, hodge']

theorem half_twist_cut (χ : AtomicBall n N → ℝ) {θ : Test (Fin n) ℝ} (f : N.Fits θ) : half χ θ (twist n • c) = half (fun B => χ B.twisted) (twist n • θ) c := by
  have z (θ : Test (Fin n) ℝ) : (0 : AtomicBall n N).mass θ = θ 0 := by
    refine (AtomicBall.mass_ball _ _).trans ((tsum_eq_single 0 fun a h => (h (Prod.ext (Subsingleton.elim _ _) (Subtype.ext a.2.2))).elim).trans ?_)
    simp only [map_zero, BallForms.m]; simp [BallForms.quad, Prod.mk_zero_zero]
  simp only [half, Chain.total, Chain.times_twist, AtomicBall.twisted_zero, z, Test.act_apply, mulVec_zero]
  rw [indicator_congr fun t m => ?_]
  rw [← Chain.mass_eq_ball _ N (by simpa) f, Chain.mass_twist, c.mass_eq_ball N m f.twist, Chain.ball_twist]

theorem half_twist (k a) {θ : Test (Fin n) ℝ} (f : N.Fits θ) : half (exactCut N k a) θ (twist n • c) = half (exactCut N k a) (twist n • θ) c := by
  simp only [half_twist_cut c _ f, exactCut_twisted]

theorem half_fmirror (k a) {θ : Test (Fin n) ℝ} (f : N.Fits θ) : half (exactCut N k a) θ c.fieldMirror = half (exactCut N k a) (twist n • θ) c.mirror := half_twist _ k a f

end Tube

end Grand
