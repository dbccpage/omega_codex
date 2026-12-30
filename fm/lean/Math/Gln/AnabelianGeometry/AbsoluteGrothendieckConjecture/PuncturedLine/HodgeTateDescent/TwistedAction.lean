import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.SemilinearIsometricAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.CyclotomicCharacter
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]

theorem padicGalois_smul_mul (g : padicAbsGaloisGroup p) (a b : ℂ_[p]) : g • (a * b) = g • a * g • b := by
  simp only [padicAbsGalois_smul_def]; exact map_mul _ a b

theorem padicGalois_smul_add (g : padicAbsGaloisGroup p) (a b : ℂ_[p]) : g • (a + b) = g • a + g • b := by
  simp only [padicAbsGalois_smul_def]; exact map_add _ a b

theorem padicGalois_mul_smul₂ (g h : padicAbsGaloisGroup p) (x : ℂ_[p]) : (g * h) • x = g • h • x := mul_smul g h x

theorem padicGalois_one_smul (x : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • x = x := one_smul _ x

structure isContinuousStabilizingAction (ρ1 : G1 →* MulAut F) (V : Subgroup F) (K : Subgroup G1) : Prop where
  cont : Continuous fun q : G1 × F => ρ1 q.1 q.2
  keep : ∀ σ ∈ K, ∀ u, ρ1 σ u ∈ V ↔ u ∈ V

variable {ρ1 : G1 →* MulAut F} {V : Subgroup F} {K : Subgroup G1} (hK : isContinuousStabilizingAction ρ1 V K)

def inverseActionOnSubgroup (σ : K) (u : V) : V := ⟨ρ1 ((σ : G1)⁻¹) u, (hK.keep _ (K.inv_mem σ.2) u).mpr u.2⟩

theorem continuous_inverseActionOnSubgroup : Continuous fun q : K × V => inverseActionOnSubgroup hK q.1 q.2 := by
  have h : Continuous fun q : K × V => ρ1 ((q.1 : G1)⁻¹) (q.2 : F) :=
    hK.cont.comp ((continuous_subtype_val.comp continuous_fst).inv.prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact h.subtype_mk _

theorem inverseActionOnSubgroup_mul (σ τ : K) (u : V) : inverseActionOnSubgroup hK (σ * τ) u = inverseActionOnSubgroup hK τ (inverseActionOnSubgroup hK σ u) := by
  apply Subtype.ext
  simp [inverseActionOnSubgroup, mul_inv_rev, map_mul, MulAut.mul_apply]

theorem inverseActionOnSubgroup_one (u : V) : inverseActionOnSubgroup hK 1 u = u := by
  apply Subtype.ext; simp [inverseActionOnSubgroup]

theorem inverseActionOnSubgroup_map_mul (σ : K) (u v : V) : inverseActionOnSubgroup hK σ (u * v) = inverseActionOnSubgroup hK σ u * inverseActionOnSubgroup hK σ v := by
  apply Subtype.ext; simp [inverseActionOnSubgroup]

variable [CompactSpace V] (k : ℤ)

def cyclotomicTwistedAction₄ (σ : K) (f : C(V, ℂ_[p])) : C(V, ℂ_[p]) :=
  ⟨fun u => chi p ((σ : G1) : padicAbsGaloisGroup p) ^ k * (((σ : G1) : padicAbsGaloisGroup p) • f (inverseActionOnSubgroup hK σ u)),
    continuous_const.mul ((continuous_const_smul _).comp
      (f.continuous.comp ((continuous_inverseActionOnSubgroup hK).comp (continuous_const.prodMk continuous_id))))⟩

theorem cyclotomicTwistedAction_apply (σ : K) (f : C(V, ℂ_[p])) (u : V) :
    cyclotomicTwistedAction₄ hK k σ f u = chi p ((σ : G1) : padicAbsGaloisGroup p) ^ k * (((σ : G1) : padicAbsGaloisGroup p) • f (inverseActionOnSubgroup hK σ u)) := rfl

theorem cyclotomicTwistedAction_mul (σ τ : K) (f : C(V, ℂ_[p])) : cyclotomicTwistedAction₄ hK k (σ * τ) f = cyclotomicTwistedAction₄ hK k σ (cyclotomicTwistedAction₄ hK k τ f) := by
  ext u
  simp only [cyclotomicTwistedAction_apply, inverseActionOnSubgroup_mul, Subgroup.coe_mul, padicComplex_chi_mul, mul_zpow, padicGalois_smul_mul, padicGalois_smul_chi_zpow,
    padicGalois_mul_smul₂]
  ring

theorem cyclotomicTwistedAction_one (f : C(V, ℂ_[p])) : cyclotomicTwistedAction₄ hK k 1 f = f := by
  ext u
  simp only [cyclotomicTwistedAction_apply, inverseActionOnSubgroup_one, OneMemClass.coe_one, padicComplex_chi_one, one_zpow, one_mul, padicGalois_one_smul]

theorem norm_cyclotomicTwistedAction_le (σ : K) (f : C(V, ℂ_[p])) : ‖cyclotomicTwistedAction₄ hK k σ f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => by
    rw [cyclotomicTwistedAction_apply, norm_mul, chi_zpow_norm, one_mul, norm_padicAbsGalois_smul]
    exact f.norm_coe_le_norm _

theorem continuous_cyclotomicTwistedAction (f : C(V, ℂ_[p])) : Continuous fun σ : K => cyclotomicTwistedAction₄ hK k σ f := by
  let Fu : C(K × V, ℂ_[p]) :=
    ⟨fun q => chi p ((q.1 : G1) : padicAbsGaloisGroup p) ^ k * (((q.1 : G1) : padicAbsGaloisGroup p) • f (inverseActionOnSubgroup hK q.1 q.2)),
      ((continuous_chi_zpow k).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).smul
          (f.continuous.comp (continuous_inverseActionOnSubgroup hK)))⟩
  have : (fun σ : K => cyclotomicTwistedAction₄ hK k σ f) = fun σ => Fu.curry σ := by
    funext σ; ext u; rfl
  rw [this]
  exact Fu.curry.continuous

def twistedSemilinearIsometricAction : semilinearIsometricAction ℂ_[p] C(V, ℂ_[p]) K where
  g σ c := ((σ : G1) : padicAbsGaloisGroup p) • c
  a σ f := cyclotomicTwistedAction₄ hK k σ f
  g_mul σ τ c := by simp only [Subgroup.coe_mul]; exact padicGalois_mul_smul₂ _ _ _
  a_mul σ τ f := cyclotomicTwistedAction_mul hK k σ τ f
  g_norm σ c := norm_padicAbsGalois_smul _ c
  a_add σ f g := by ext u; simp only [cyclotomicTwistedAction_apply, ContinuousMap.add_apply, padicGalois_smul_add, mul_add]
  a_smul σ c f := by
    ext u; simp only [cyclotomicTwistedAction_apply, ContinuousMap.smul_apply, smul_eq_mul, padicGalois_smul_mul]; ring
  a_norm σ f := le_antisymm (norm_cyclotomicTwistedAction_le hK k σ f) (by
    have h := norm_cyclotomicTwistedAction_le hK k σ⁻¹ (cyclotomicTwistedAction₄ hK k σ f)
    rwa [← cyclotomicTwistedAction_mul, inv_mul_cancel, cyclotomicTwistedAction_one] at h)
  cont f := continuous_cyclotomicTwistedAction hK k f

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
