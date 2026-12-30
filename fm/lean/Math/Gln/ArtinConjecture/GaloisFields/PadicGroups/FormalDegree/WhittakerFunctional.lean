import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ConductorShift
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem exists_fun (hW2 : ExplicitWhittakerVector) {e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin (m + 1)) (Fin (m + 1)) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {L : Lam x (m + 1)} {σ : LocalCorrespondence.Irr x (m + 1)}
    (he : 2 ≤ e) (hu : RamanujanSelberg.Unif x.v ϖ) (hψ₀ : ψ₀ ≠ 1) (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β)
    (M : CompactInductionModel σ L) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (t : x.G (m + 1)) (d : Fin (m + 1) → x.Kˣ), IsWhittakerFunctional ψ σ Λ ∧ Λ ≠ 0 ∧
      t.val = Matrix.diagonal (fun i => (d i : x.K)) ∧
      ∀ v g, Λ (σ.π g v) ≠ 0 → ∃ u : x.G (m + 1), IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    haveI := L.nontriv
    haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨a, ha⟩ := exists_ne (0 : L.V)
    have hv : M.iota a ≠ 0 := fun h => ha (by
      have := congrFun (congrArg M.T h) 1
      rw [M.T_iota, cosetVector_apply_one, map_zero] at this
      exact this)
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : Module.Dual ℂ σ.V, Λ (M.iota a) ≠ 0 := by
      by_contra h
      push Not at h
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
    refine ⟨Λ, 1, fun _ => 1, ?_, fun h => hΛ (by rw [h]; rfl), by simp, fun v g hg => ⟨1, one_mem (Uni x 1), ?_⟩⟩
    · intro u h2 h3 b
      have : u = 1 := Units.ext (Matrix.ext fun i j => by
        rw [Subsingleton.elim i j, h3, Units.val_one, Matrix.one_apply_eq])
      subst this
      simp [Subsingleton.elim]
    · rw [inv_one, one_mul, one_mul]
      intro h0
      have hz : ∀ g : x.G 1, g ∈ CenterMulIntegralPoints x 1 := fun g => by
        have hd : g.val 0 0 ≠ 0 := by
          have := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
          rwa [Matrix.det_fin_one] at this
        refine ⟨Units.mk0 _ hd, 1, mem_maximalCompact_iff_mem_integralGL.2 (one_mem _), Units.ext (Matrix.ext fun i j => ?_)⟩
        rw [mul_one, scalarMatrix_val_eq_smul, Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp
      have hv0 : v = 0 := M.inj (funext fun h => by
        rw [show h = h * g⁻¹ * g by group, (M.mem v).1 _ (hz _), h0, map_zero, map_zero, Pi.zero_apply])
      exact hg (by simp [hv0])
  · obtain ⟨c, hcu⟩ := ArtinGaloisProofs.DeepPlaceData.unr_shift ψ hc h1
    obtain ⟨D, hD⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds x).2 (AddChar.mulShift ψ c.val) (ArtinGaloisProofs.DeepPlaceData.shift_cont ψ hc _)
      (ArtinGaloisProofs.DeepPlaceData.unr_ne hcu)
    obtain ⟨t', Λ', v', ⟨d, hd, -⟩, hW, hone, -, -, hs, -⟩ :=
      hW2 x D (m + 1) e ϖ ψ₀ β L σ M.T (by omega) he hu hψ₀ hβ hL (by rw [hD]; exact hcu) M.inj M.rng M.tr
    let δ : x.G (m + 1) := ⟨Matrix.diagonal fun i => ((c ^ i.val : x.Kˣ) : x.K),
      Matrix.diagonal fun i => (((c ^ i.val)⁻¹ : x.Kˣ) : x.K),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact Units.mul_inv _,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact Units.inv_mul _⟩
    have hconj : ∀ u : x.G (m + 1), IsUpperUnitriangularLocal u → IsUpperUnitriangularLocal (δ⁻¹ * u * δ) ∧ IsUpperUnitriangularLocal (δ * u * δ⁻¹) := fun u hu' => by
      refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j hij => ?_, fun i => ?_⟩ <;>
        simp only [Units.val_mul, δ, Units.inv_mk, Matrix.diagonal_mul, Matrix.mul_diagonal]
      · rw [hu'.1 hij, mul_zero, zero_mul]
      · rw [hu'.2, mul_one, Units.inv_mul]
      · rw [hu'.1 hij, mul_zero, zero_mul]
      · rw [hu'.2, mul_one, Units.mul_inv]
    refine ⟨Λ' ∘ₗ σ.π δ, δ⁻¹ * t', fun i => (c ^ i.val)⁻¹ * d i, ?_, ?_, ?_, ?_⟩
    · intro u h2 h3 b
      obtain ⟨g2, g3⟩ := (hconj u ⟨h2, h3⟩).2
      have := hW (δ * u * δ⁻¹) g2 g3 (σ.π δ b)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, hD,
        AddChar.mulShift_apply, Finset.mul_sum] at this
      simp only [LinearMap.comp_apply]
      rw [this]
      congr 3
      refine congrArg _ (funext fun i => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · simp only [Units.val_mul, δ, Units.inv_mk, Matrix.diagonal_mul, Matrix.mul_diagonal, ← h, pow_succ,
          _root_.mul_inv_rev, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        have := pow_ne_zero i.val c.ne_zero
        have := c.ne_zero
        field_simp
      · rw [mul_zero]
    · intro h
      have := LinearMap.congr_fun h (σ.π δ⁻¹ v')
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
        hone] at this
      exact one_ne_zero this
    · simp only [Units.val_mul, δ, Units.inv_mk, hd, Matrix.diagonal_mul_diagonal]
    · intro v g hg
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul] at hg
      obtain ⟨u, hu', h2⟩ := hs v _ hg
      refine ⟨δ⁻¹ * u * δ, (hconj u hu').1, ?_⟩
      rwa [show (δ⁻¹ * t')⁻¹ * (δ⁻¹ * u * δ) * g = t'⁻¹ * u * (δ * g) by group]

end ArtinGaloisProofs.SchurOrthogonalityConstant
