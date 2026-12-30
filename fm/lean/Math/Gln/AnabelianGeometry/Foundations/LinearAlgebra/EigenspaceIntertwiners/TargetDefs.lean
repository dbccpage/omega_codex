import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Determinant
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

structure D2 (F L : Type) [Field F] [Field L] [Algebra F L] extends EigenspaceMatrixDatum F L where
  w' : ℕ
  P' : Matrix (Fin w') (Fin w') F
  M' : ι → Matrix (Fin w') (Fin w') F
  N : ℕ
  NF : (N : F) ≠ 0
  nB : ℕ
  B : Fin nB → Matrix (Fin w') (Fin 2) L
  ScaledEigenvectorEquation : ∀ n, P'.map (algebraMap F L) * B n = ((N : L) * θ) • B n
  Bsp : ∀ v, P'.map (algebraMap F L) *ᵥ v = ((N : L) * θ) • v → ∃ c : Fin nB → Fin 2 → L, v = ∑ n, B n *ᵥ c n
  BM : ∀ i n, (M' i).map (algebraMap F L) * B n = B n * ρ i
  g' : Option ι → Module.End F (LinearMap.ker (aeval (Matrix.toLin' P') (minpoly F ((N : L) * θ))))
  gn' : ∀ v, (g' none v).1 = P' *ᵥ v.1
  gs' : ∀ i v, (g' (some i) v).1 = M' i *ᵥ v.1

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D2 F L)

abbrev D2.W' := LinearMap.ker (aeval (Matrix.toLin' D.P') (minpoly F ((D.N : L) * D.θ)))
abbrev D2.PK' : Matrix (Fin D.w') (Fin D.w') D.K := D.P'.map (algebraMap F D.K)
abbrev D2.PL' : Matrix (Fin D.w') (Fin D.w') L := D.P'.map (algebraMap F L)
abbrev D2.μ : D.K := (D.N : D.K) * D.t
abbrev D2.EK' : Submodule D.K (Fin D.w' → D.K) := Module.End.eigenspace (Matrix.toLin' D.PK') D.μ
abbrev D2.E' : Submodule L (Fin D.w' → L) := Module.End.eigenspace (Matrix.toLin' D.PL') ((D.N : L) * D.θ)

theorem D2.cast_N_ne_zero : (D.N : L) ≠ 0 := by
  have := (algebraMap F L).injective.ne D.NF
  simpa using this

theorem D2.target_cast_N_ne_zero : (D.N : D.K) ≠ 0 := by
  have := (algebraMap F D.K).injective.ne D.NF
  simpa using this

theorem D2.μ_coe : ((D.μ : D.K) : L) = (D.N : L) * D.θ := by
  simp [D2.μ]

theorem D2.hθ' : IsIntegral F ((D.N : L) * D.θ) := by
  have h : IsIntegral F (algebraMap F L (D.N : F)) := isIntegral_algebraMap
  rw [map_natCast] at h
  exact h.mul D.hθ

theorem D2.adj_eq : F⟮(D.N : L) * D.θ⟯ = D.K := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact mul_mem (_root_.natCast_mem _ _) (mem_adjoin_simple_self F D.θ)
  · rw [adjoin_simple_le_iff]
    have h1 : (D.N : L) * D.θ ∈ F⟮(D.N : L) * D.θ⟯ := mem_adjoin_simple_self F _
    have h2 : ((D.N : L))⁻¹ ∈ F⟮(D.N : L) * D.θ⟯ := inv_mem (_root_.natCast_mem _ _)
    have := mul_mem h2 h1
    rwa [← mul_assoc, inv_mul_cancel₀ D.cast_N_ne_zero, one_mul] at this

theorem D2.deg' : (minpoly F ((D.N : L) * D.θ)).natDegree = D.d := by
  rw [← adjoin.finrank D.hθ', D.adj_eq, adjoin.finrank D.hθ]

theorem D2.lv_mem_target_W (u : D.EK') : lv D.K D.w' u.1 ∈ D.W' := by
  rw [LinearMap.mem_ker, ← lv_aeval_map]
  have e : aeval (Matrix.toLin' D.PK') ((minpoly F ((D.N : L) * D.θ)).map (algebraMap F D.K)) u.1 = 0 := by
    by_cases hu : u.1 = 0
    · rw [hu, map_zero]
    · have hev : Module.End.HasEigenvector (Matrix.toLin' D.PK') D.μ u.1 := ⟨u.2, hu⟩
      rw [Module.End.aeval_apply_of_hasEigenvector hev, eval_map, ← aeval_def]
      have h0 : aeval D.μ (minpoly F ((D.N : L) * D.θ)) = 0 := by
        apply (algebraMap D.K L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        have : algebraMap D.K L D.μ = (D.N : L) * D.θ := D.μ_coe
        rw [this]
        exact minpoly.aeval F _
      rw [h0, zero_smul]
  rw [e, map_zero]

def D2.Lm' : D.EK' →ₗ[F] D.W' where
  toFun u := ⟨lv D.K D.w' u.1, D.lv_mem_target_W u⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, LinearMap.map_add]
  map_smul' c u := by
    apply Subtype.ext
    show lv D.K D.w' (c • u.1) = c • lv D.K D.w' u.1
    exact LinearMap.map_smul _ _ _

theorem D2.Lm'_apply (u : D.EK') : (D.Lm' u).1 = lv D.K D.w' u.1 := rfl

theorem D2.t_pow_smul (u : D.EK') (k : ℕ) :
    D.t ^ k • u.1 = algebraMap F D.K (((D.N : F))⁻¹ ^ k) • ((Matrix.toLin' D.PK' ^ k) u.1) := by
  rw [eig_pow D.PK' D.μ u.1 u.2 k, smul_smul]
  congr 1
  rw [map_pow, map_inv₀, map_natCast, D2.μ, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ D.target_cast_N_ne_zero,
    one_pow, one_mul]

theorem D2.Lm'_inj : Function.Injective D.Lm' := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  have h0 : lv D.K D.w' u.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
  have : u.1 = 0 := eq_zero_of_functional_mul_pow_eq_zero D.hθ u.1 fun k => by
    show lv D.K D.w' (D.t ^ k • u.1) = 0
    rw [D.t_pow_smul, algebraMap_smul, LinearMap.map_smul, functionalOnVector_toLin_pow, h0, map_zero, smul_zero]
  exact Subtype.ext this

instance D2.finiteDimensional_eigenspace_second : FiniteDimensional F D.EK' := Module.Finite.trans D.K D.EK'

theorem D2.finrank_eq' : Module.finrank F D.EK' = Module.finrank F D.W' := by
  have hmem : (D.N : L) * D.θ ∈ D.K := mul_mem (_root_.natCast_mem _ _) (mem_adjoin_simple_self F D.θ)
  have hK : Module.finrank F D.K = (minpoly F ((D.N : L) * D.θ)).natDegree := by
    rw [D.deg', adjoin.finrank D.hθ]
  have h1 := finrank_ker_minpoly_le_mul_finrank_eigenspace D.P' D.K ((D.N : L) * D.θ) hmem D.hθ' hK
  have e : (⟨(D.N : L) * D.θ, hmem⟩ : D.K) = D.μ := Subtype.ext D.μ_coe.symm
  rw [e, D.deg'] at h1
  have h2 : Module.finrank F D.EK' ≤ Module.finrank F D.W' :=
    LinearMap.finrank_le_finrank_of_injective D.Lm'_inj
  have h3 : Module.finrank F D.K * Module.finrank D.K D.EK' = Module.finrank F D.EK' :=
    Module.finrank_mul_finrank F D.K D.EK'
  rw [adjoin.finrank D.hθ] at h3
  change Module.finrank F D.W' ≤ D.d * Module.finrank D.K D.EK' at h1
  change D.d * Module.finrank D.K D.EK' = Module.finrank F D.EK' at h3
  omega

def D2.Le' : D.EK' ≃ₗ[F] D.W' :=
  LinearEquiv.ofBijective D.Lm' ⟨D.Lm'_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    D.finrank_eq').mp D.Lm'_inj⟩

theorem D2.Le'_apply (u : D.EK') : D.Le' u = D.Lm' u := LinearEquiv.ofBijective_apply _ _

end PadicSections.G.EigenspaceIntertwinerData
