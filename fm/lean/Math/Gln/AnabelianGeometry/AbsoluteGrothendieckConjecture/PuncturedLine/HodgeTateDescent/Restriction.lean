import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.TwistedAction

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

def semilinearIsometricActionComap {𝕜 X K K' : Type} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Group K]
    [TopologicalSpace K] [Group K'] [TopologicalSpace K'] (A : semilinearIsometricAction 𝕜 X K) (f : K' →* K)
    (hf : Continuous f) : semilinearIsometricAction 𝕜 X K' where
  g σ c := A.g (f σ) c
  a σ x := A.a (f σ) x
  g_mul σ τ c := by simp only [map_mul, A.g_mul]
  a_mul σ τ x := by simp only [map_mul, A.a_mul]
  g_norm σ c := A.g_norm _ c
  a_add σ x y := A.a_add _ x y
  a_smul σ c x := A.a_smul _ c x
  a_norm σ x := A.a_norm _ x
  cont x := (A.cont x).comp hf

variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]

def continuousHomSubmodule₄ (V : Subgroup F) [CompactSpace V] : Submodule ℂ_[p] C(V, ℂ_[p]) where
  carrier := {f | ∀ u v : V, f (u * v) = f u + f v}
  add_mem' := by
    intro f g hf hg u v
    simp only [ContinuousMap.add_apply, hf u v, hg u v]; ring
  zero_mem' := by intro u v; simp
  smul_mem' := by
    intro c f hf u v
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hf u v]; ring

theorem isClosed_continuousHomSubmodule (V : Subgroup F) [CompactSpace V] : IsClosed ((continuousHomSubmodule₄ (p := p) V : Submodule ℂ_[p] _) : Set C(V, ℂ_[p])) := by
  have : ((continuousHomSubmodule₄ (p := p) V : Submodule ℂ_[p] _) : Set C(V, ℂ_[p])) =
      ⋂ u : V, ⋂ v : V, {f | f (u * v) = f u + f v} := by
    ext f; simp [continuousHomSubmodule₄]
  rw [this]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_eq (continuous_eval_const _)
      ((continuous_eval_const _).add (continuous_eval_const _))

theorem cyclotomicTwistedAction_mem_continuousHomSubmodule {ρ1 : G1 →* MulAut F} {V : Subgroup F} {K : Subgroup G1} (hK : isContinuousStabilizingAction ρ1 V K) [CompactSpace V]
    (k : ℤ) (σ : K) (f : C(V, ℂ_[p])) (hf : f ∈ continuousHomSubmodule₄ V) : cyclotomicTwistedAction₄ hK k σ f ∈ continuousHomSubmodule₄ V := by
  intro u v
  simp only [cyclotomicTwistedAction_apply, inverseActionOnSubgroup_map_mul, hf _ _, padicGalois_smul_add]; ring

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
