import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LevelConjugation.CupProductLeibniz
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LevelConjugation.ConjugatedLevel
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology NumberField
open scoped Classical
namespace ArtinGaloisProofs.StandardLevelReduction
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
variable (a : FiniteAdelicGeneralLinear₂ K N)

def tr : AdelicCochain K N ℂ δ →ₗ[ℂ] AdelicCochain K N ℂ δ where
  toFun θ := fun s b => θ s (b * a⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trI : AdelicCochain K N ℂ δ →ₗ[ℂ] AdelicCochain K N ℂ δ where
  toFun θ := fun s b => θ s (b * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transportInv_transport₂ (θ : AdelicCochain K N ℂ δ) : trI a (tr a θ) = θ := by
  funext s b
  show θ s (b * a * a⁻¹) = θ s b
  rw [mul_inv_cancel_right]

theorem transport_transportInv₂ (θ : AdelicCochain K N ℂ δ) : tr a (trI a θ) = θ := by
  funext s b
  show θ s (b * a⁻¹ * a) = θ s b
  rw [inv_mul_cancel_right]

theorem cob_tr (θ : AdelicCochain K N ℂ δ) : cob (tr a θ) = tr a (cob θ) := by
  funext s b
  show cob (fun t b => θ t (b * a⁻¹)) s b = cob θ s (b * a⁻¹)
  rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]

theorem coboundary_transportInv (θ : AdelicCochain K N ℂ δ) : cob (trI a θ) = trI a (cob θ) := by
  funext s b
  show cob (fun t b => θ t (b * a)) s b = cob θ s (b * a)
  rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]

variable {a} {V : GL (Fin N) K →* Matrix δ δ ℂ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)}

theorem isCochain_transport {θ : AdelicCochain K N ℂ δ} (h : IsComplexCochain V U θ) : IsComplexCochain V (cj a U) (tr a θ) := by
  refine ⟨?_, fun γ s b => ?_, fun v hv s b => ?_⟩
  · funext b; exact congrFun h.nil _
  · show θ (s.map (γ * ·)) (iK K N γ * b * a⁻¹) ᵥ* V γ = θ s (b * a⁻¹)
    rw [mul_assoc]; exact h.left _ _ _
  · show θ s (b * v * a⁻¹) = θ s (b * a⁻¹)
    rw [show b * v * a⁻¹ = b * a⁻¹ * (a * v * a⁻¹) by group]
    exact h.right _ hv _ _

theorem isCochain_transportInv {θ : AdelicCochain K N ℂ δ} (h : IsComplexCochain V (cj a U) θ) : IsComplexCochain V U (trI a θ) := by
  refine ⟨?_, fun γ s b => ?_, fun u hu s b => ?_⟩
  · funext b; exact congrFun h.nil _
  · show θ (s.map (γ * ·)) (iK K N γ * b * a) ᵥ* V γ = θ s (b * a)
    rw [mul_assoc]; exact h.left _ _ _
  · show θ s (b * u * a) = θ s (b * a)
    rw [show b * u * a = b * a * (a⁻¹ * u * a) by group]
    exact h.right _ ((mem_cj' a U).2 hu) _ _

theorem isAbsoluteCochain_conjLevel {r : ℕ} {c : Ker K N ℂ δ δ} (h : IsAbsoluteCochain V U r c) :
    IsAbsoluteCochain V (cj a U) r (fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)) := by
  refine ⟨fun t ht => ?_, fun γ γ' t b b' => ?_, fun v hv v' hv' t b b' => ?_⟩
  · funext b b'; rw [h.deg t ht]; rfl
  · show c (t.map ((γ, γ') * ·)) (iK K N γ * b * a⁻¹) (iK K N γ' * b' * a⁻¹) * V γ = _
    rw [mul_assoc, mul_assoc]; exact h.left _ _ _ _ _
  · show c t (b * v * a⁻¹) (b' * v' * a⁻¹) = c t (b * a⁻¹) (b' * a⁻¹)
    rw [show b * v * a⁻¹ = b * a⁻¹ * (a * v * a⁻¹) by group,
      show b' * v' * a⁻¹ = b' * a⁻¹ * (a * v' * a⁻¹) by group]
    exact h.right _ hv _ hv' _ _ _

def Sph (w : RamanujanSelberg.Pl K) (θ : AdelicCochain K N ℂ δ) : Prop :=
  ∀ k ∈ RamanujanSelberg.KO w N, ∀ s b, θ s (b * finitePlaceInclusion₂ w k) = θ s b

theorem out_smul {w : RamanujanSelberg.Pl K} {θ : AdelicCochain K N ℂ δ} (hθ : Sph w θ) (k : RamanujanSelberg.KO w N)
    (h : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N) (s : List (GL (Fin N) K)) (b : FiniteAdelicGeneralLinear₂ K N) :
    θ s (b * finitePlaceInclusion₂ w (k • h).out) = θ s (b * finitePlaceInclusion₂ w k.1 * finitePlaceInclusion₂ w h.out) := by
  have e : k • h = QuotientGroup.mk (k.1 * h.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' h]
    rfl
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (k.1 * h.out)
  rw [e, hk', localEmbedding_mul₄, localEmbedding_mul₄, ← mul_assoc, hθ _ k'.2, mul_assoc]

theorem sph_inv {w : RamanujanSelberg.Pl K} {θ : AdelicCochain K N ℂ δ} (hθ : Sph w θ) (y : GL (Fin N) (w.adicCompletion K)) :
    Sph w (sph w y θ) := by
  intro k hk s b
  show ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), θ s (b * finitePlaceInclusion₂ w k * finitePlaceInclusion₂ w h.out) =
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), θ s (b * finitePlaceInclusion₂ w h.out)
  refine finsum_mem_eq_of_bijOn (fun h => (⟨k, hk⟩ : RamanujanSelberg.KO w N) • h) ?_
    fun h _ => (out_smul hθ ⟨k, hk⟩ h s b).symm
  refine ⟨fun h hh => ?_, (MulAction.injective _).injOn, fun h hh => ?_⟩
  · exact MulAction.mem_orbit_of_mem_orbit _ hh
  · exact ⟨(⟨k, hk⟩ : RamanujanSelberg.KO w N)⁻¹ • h, MulAction.mem_orbit_of_mem_orbit _ hh, smul_inv_smul _ _⟩

theorem sph_tr {w : RamanujanSelberg.Pl K} {θ : AdelicCochain K N ℂ δ} (hθ : Sph w θ) (ha : cpt w a ∈ RamanujanSelberg.KO w N)
    (y : GL (Fin N) (w.adicCompletion K)) : sph w y (tr a θ) = tr a (sph w y θ) := by
  funext s b
  show ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), θ s (b * finitePlaceInclusion₂ w h.out * a⁻¹) =
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), θ s (b * a⁻¹ * finitePlaceInclusion₂ w h.out)
  refine finsum_mem_eq_of_bijOn (fun h => (⟨cpt w a, ha⟩ : RamanujanSelberg.KO w N) • h) ?_ fun h _ => ?_
  · refine ⟨fun h hh => MulAction.mem_orbit_of_mem_orbit _ hh, (MulAction.injective _).injOn, fun h hh => ?_⟩
    exact ⟨(⟨cpt w a, ha⟩ : RamanujanSelberg.KO w N)⁻¹ • h, MulAction.mem_orbit_of_mem_orbit _ hh, smul_inv_smul _ _⟩
  · rw [out_smul hθ]
    have e : b * finitePlaceInclusion₂ w h.out * a⁻¹ = b * a⁻¹ * finitePlaceInclusion₂ w (cpt w a) * finitePlaceInclusion₂ w h.out * (finitePlaceInclusion₂ w (cpt w a))⁻¹ := by
      have hc := conj_localEmbedding₃ a⁻¹ w h.out
      simp only [inv_inv, map_inv] at hc
      rw [localEmbedding_mul₄, localEmbedding_mul₄, localEmbedding_inv₂] at hc
      calc b * finitePlaceInclusion₂ w h.out * a⁻¹ = b * a⁻¹ * (a * finitePlaceInclusion₂ w h.out * a⁻¹) := by group
        _ = _ := by rw [hc]; group
    rw [e, ← localEmbedding_inv₂, hθ _ (inv_mem ha)]

theorem class_tr {H : RamanujanSelberg.Pl K → Polynomial ℂ} {η : AdelicCochain K N ℂ δ} (hU : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)))
    (h : IsClass (IsComplexCochain V U) H η) : IsClass (IsComplexCochain V (cj a U)) H (tr a η) := by
  refine ⟨isCochain_transport h.mem, fun s hs => ?_, ?_, ?_⟩
  · funext b; show η s (b * a⁻¹) = 0; rw [h.deg s hs]; rfl
  · rw [cob_tr, h.closed]; rfl
  · filter_upwards [h.eig, eventually_component_mem_maximalCompact a, eventually_localEmbedding_maximalCompact_mem hU] with w he ha hk ϖ hϖ j hj
    obtain ⟨n, θ₀, hθ₀, hcob⟩ := he ϖ hϖ j hj
    refine ⟨n, tr a θ₀, isCochain_transport hθ₀, ?_⟩
    rw [cob_tr, hcob]
    clear hcob
    suffices e : ∀ m, Sph w ((fun θ => sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - eigen w (H w) j • θ)^[m] η) ∧
        (fun θ => sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - eigen w (H w) j • θ)^[m] (tr a η) =
          tr a ((fun θ => sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - eigen w (H w) j • θ)^[m] η) from (e n).2.symm
    intro m
    induction m with
    | zero => exact ⟨fun k hk' s b => h.mem.right _ (hk k hk') s b, rfl⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨fun k hk' s b => ?_, ?_⟩
      · simp only [Pi.sub_apply, Pi.smul_apply]
        rw [sph_inv ih.1 _ k hk' s b, ih.1 k hk' s b]
      · rw [ih.2, sph_tr ih.1 ha, map_sub, map_smul]

end ArtinGaloisProofs.StandardLevelReduction
