import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InvariantPairingHecke

theorem invariantForm_hecke_sum_eq {K : Type} [Field K] [NumberField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (B : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ) →ₗ⋆[ℂ] ℂ) (W : Submodule ℂ (RamanujanSelberg.GK K n → ℂ))
    (hπW : π.1 ≤ W)
    (inv : ∀ x, ∀ a ∈ W, ∀ b ∈ π.1, B (SymplecticTransfer.rt x a) (SymplecticTransfer.rt x b) = B a b)
    (pos : ∀ b ∈ π.1, b ≠ 0 → 0 < (B b b).re)
    (v : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.GK K n → ℂ) (hφ : φ ∈ W) (hK : ∀ k ∈ RamanujanSelberg.KO v n, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) φ = φ)
    (ϖ : (v.adicCompletion K)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) (i : ℕ) (hi : i ≤ n)
    (hfin : (MulAction.orbit (RamanujanSelberg.KO v n)
      ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n)).Finite) :
    ∀ χ ∈ π.fin, B (∑ c ∈ hfin.toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v c.out) φ) χ =
      ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) * (RamanujanSelberg.satR π v).esymm i * B φ χ := by
  intro χ hχ
  obtain ⟨ρ, hg, ha, hsp⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  have hko : RamanujanSelberg.KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (RamanujanSelberg.hkL K n v).1
  refine Submodule.span_induction (p := fun x _ => B (∑ c ∈ hfin.toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v c.out) φ) x =
      ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) * (RamanujanSelberg.satR π v).esymm i * B φ x) ?_ (by simp)
    (fun a b _ _ ha hb => by simp only [map_add, ha, hb, mul_add])
    (fun c a _ ha => by simp only [map_smulₛₗ, ha, smul_eq_mul]; ring) (hsp hχ)
  rintro x ⟨j, hjf, hji, y₀, rfl⟩
  by_cases hj0 : j = 0
  · simp [hj0]
  have hj1 : ∀ y, j y ∈ π.1 := fun y => (hjf y).1
  have hjW : ∀ y, j y ∈ W := fun y => hπW (hj1 y)
  have hker : LinearMap.ker j = ⊥ := by
    refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 ?_
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [hji, hx]; funext g; rfl
    · exact LinearMap.ker_eq_top.1 h
  let P : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((B.comp j).flip.comp j).flip
  have hP : ∀ a b, P a b = B (j a) (j b) := fun _ _ => rfl
  let l : ρ.Y →ₗ⋆[ℂ] ℂ := (B φ).comp j
  have hlv : ∀ b, l b = B φ (j b) := fun _ => rfl
  have pinv : ∀ g a b, P (ρ.π g a) (ρ.π g b) = P a b := fun g a b => by
    rw [hP, hP, hji, hji]; exact inv _ _ (hjW a) _ (hj1 b)
  have ppos : ∀ a, a ≠ 0 → P a a ≠ 0 := fun a ha0 h => by
    have h1 : j a ≠ 0 := fun h' => ha0 (LinearMap.ker_eq_bot.1 hker (by simpa using h'))
    have := pos _ (hj1 a) h1
    rw [← hP, h] at this
    simp at this
  have hl : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ x, l (ρ.π k x) = l x := fun k hk x => by
    have h1 : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) φ = φ := hK k (hko ▸ hk)
    have h2 := inv (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) φ hφ _ (hj1 x)
    rw [h1] at h2
    rw [hlv, hlv, hji, h2]
  obtain ⟨y, hyK, hy⟩ := GT.InvariantFormRiesz.rep_form ha SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact P pinv ppos l hl
  have hρ : ∀ g x, ρ.π g (ρ.π g⁻¹ x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hterm : ∀ g x, P (ρ.π g y) x = B (SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) φ) (j x) := fun g x => by
    have h1 : P (ρ.π g y) x = P y (ρ.π g⁻¹ x) := by
      conv_lhs => rw [← hρ g x]
      exact pinv _ _ _
    rw [h1, hy, hlv, ← inv (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) φ hφ _ (hj1 _), ← hji, hρ]
  have key : ∑ c ∈ hfin.toFinset, ρ.π c.out y =
      (((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) * (RamanujanSelberg.satR π v).esymm i) • y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.1 ρ ⟨hg, j, hj0, hj1, hji⟩
    have hey : e y ≠ 0 := fun h => hy0 (e.injective (by simpa using h))
    have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (π.loc v).π k (e y) = e y := fun k hk => by
      rw [← he, hyK k hk]
    obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.1).1 ⟨e y, hey, hfix⟩
    have hsat := (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.2 α hα
    have hh := ((RamanujanSelberg.hkL K n v).2.2.2 ϖ hϖ i hi).2 (π.loc v) α (e y) hα (fun k hk => hfix k (hko ▸ hk))
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hh
    apply e.injective
    rw [map_sum, map_smul, hsat]
    simpa only [he] using hh
  have hsum : B (∑ c ∈ hfin.toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v c.out) φ) (j y₀) =
      P (∑ c ∈ hfin.toFinset, ρ.π c.out y) y₀ := by
    rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => (hterm _ _).symm
  rw [hsum, key, map_smul, LinearMap.smul_apply, hy, hlv, smul_eq_mul]

end ArtinGaloisProofs.InvariantPairingHecke
