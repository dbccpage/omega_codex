import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.StepInfinitesimalCharacter

theorem multiset_eq_of_esymm_eq₆ {n : ℕ} {s t : Multiset ℂ} (hs : Multiset.card s = n) (ht : Multiset.card t = n)
    (h : ∀ i ≤ n, s.esymm i = t.esymm i) : s = t := by
  have hp : (s.map fun r => Polynomial.X + Polynomial.C r).prod =
      (t.map fun r => Polynomial.X + Polynomial.C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, hs, ht]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have key : ∀ u : Multiset ℂ, (u.map fun r => Polynomial.X + Polynomial.C r).prod =
      ((u.map fun r => -r).map fun r => Polynomial.X - Polynomial.C r).prod := fun u => by
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [sub_eq_add_neg]
  have := congrArg Polynomial.roots hp
  rw [key, key, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem q_pos (v : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))

theorem sat_fin (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : RamanujanSelberg.Pl k)
    {ψ : RamanujanSelberg.GK k n → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) (hS : (π.loc v).Sph)
    (hc : Multiset.card (RamanujanSelberg.satR π v) = n) {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v (fun g => ψ (e g)) a) :
    a = RamanujanSelberg.satR π v := by
  obtain ⟨-, hjF, -, -, -⟩ := RamanujanSelberg.isoB k n e hE
  obtain ⟨hK, -, ⟨ϖ, hϖ⟩, -⟩ := RamanujanSelberg.hkL k n v
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n π v
  obtain ⟨α, hα⟩ := hsph.1 hS
  obtain ⟨ha, hfix, hH⟩ := hs
  have fix : ∀ kk ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v kk) ψ = ψ := fun kk hk => funext fun x => by
    have := hfix kk (by rw [hK]; exact hk) (e.symm x)
    simpa only [SymplecticTransfer.rt, map_mul, hjF, ContinuousMulEquiv.apply_symm_apply] using this
  rw [hsat α hα] at hc ⊢
  refine multiset_eq_of_esymm_eq₆ ha hc fun i hi => ?_
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (funext hne)
  have h1 := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n π v α hα ψ hψ fix ϖ hϖ i hi x
  have h2 := hH ϖ hϖ i hi (e.symm x)
  have e1 : ∀ kk, e (e.symm x * RamanujanSelberg.finitePlaceEmbedding v kk) = x * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v kk := fun kk => by
    rw [map_mul, hjF, ContinuousMulEquiv.apply_symm_apply]
  simp only [RamanujanSelberg.hecke, e1, ContinuousMulEquiv.apply_symm_apply] at h2
  rw [h1] at h2
  have hq : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (q_pos v)).ne'
  exact (mul_left_cancel₀ (pow_ne_zero _ hq) (mul_right_cancel₀ hx h2)).symm

end ArtinGaloisProofs.StepInfinitesimalCharacter
