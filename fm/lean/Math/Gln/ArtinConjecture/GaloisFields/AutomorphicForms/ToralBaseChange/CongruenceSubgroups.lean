import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.WeightAndOrdinarity
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightGroupNeighborhoods
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix Topology
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

section ball
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)

def Ball (ρ : WithZero (Multiplicative ℤ)) : Subgroup (GL (Fin n) (v.adicCompletion K)) where
  carrier := {g | g ∈ ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ v n ∧ ∀ i j, Valued.v (g.val i j - if i = j then 1 else 0) ≤ ρ}
  one_mem' := ⟨one_mem _, fun i j => by simp [Matrix.one_apply]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, fun i j => ?_⟩
    have e : (a * b).val i j - (if i = j then 1 else 0)
        = (∑ l, (a.val i l - if i = l then 1 else 0) * b.val l j) + (b.val i j - if i = j then 1 else 0) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Units.val_mul, Matrix.mul_apply]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_sum_le _ fun l _ => ?_) (hb.2 i j)
    rw [map_mul]
    exact (mul_le_mul' (ha.2 i l) (hb.1.1 l j)).trans (mul_one ρ).le
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, fun i j => ?_⟩
    have e : (a⁻¹).val i j - (if i = j then 1 else 0) = -∑ l, (a⁻¹).val i l * (a.val l j - if l = j then 1 else 0) := by
      have h : ∑ l, (a⁻¹).val i l * a.val l j = if i = j then 1 else 0 := by
        rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, h]
      ring
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    exact (mul_le_mul' (ha.1.2 i l) (ha.2 l j)).trans (one_mul ρ).le

theorem ball_open_compact {x : v.adicCompletion K} (hx : x ≠ 0) :
    IsOpen (Ball v n (Valued.v x) : Set (GL (Fin n) (v.adicCompletion K))) ∧
      IsCompact (Ball v n (Valued.v x) : Set (GL (Fin n) (v.adicCompletion K))) := by
  have hcl : ∀ i j, IsClopen {g : GL (Fin n) (v.adicCompletion K) |
      Valued.v (g.val i j - if i = j then 1 else 0) ≤ Valued.v x} := fun i j =>
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_ball (if i = j then 1 else 0) (fun s => s ≤ Valued.v x) (fun _ _ h h' => h.trans h') hx le_rfl).preimage
      (Units.continuous_val.matrix_elem i j)
  have e : (Ball v n (Valued.v x) : Set (GL (Fin n) (v.adicCompletion K))) = (ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ v n : Set _) ∩
      ⋂ i, ⋂ j, {g : GL (Fin n) (v.adicCompletion K) | Valued.v (g.val i j - if i = j then 1 else 0) ≤ Valued.v x} := by
    ext g; simp [Ball]
  obtain ⟨ho, hc⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO (v := v) (n := n)
  rw [e]
  exact ⟨ho.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (hcl i j).isOpen),
    hc.inter_right (isClosed_iInter fun i => isClosed_iInter fun j => (hcl i j).isClosed)⟩

end ball

theorem continuousAt_nm_one {x y : LF} (e : Ext x y) : ContinuousAt (e.nm) 1 := by
  by_cases hfin : (letI := e.f.toAlgebra; Module.Finite x.K y.K)
  · letI := e.f.toAlgebra
    haveI : Module.Finite x.K y.K := hfin
    haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
    have hc : Continuous (fun b : y.K => Algebra.norm x.K b) := by
      simp only [Algebra.norm_eq_matrix_det (Module.finBasis x.K y.K)]
      exact ((Algebra.leftMulMatrix (Module.finBasis x.K y.K)).toLinearMap.continuous_of_finiteDimensional).matrix_det
    exact hc.continuousAt
  · letI := e.f.toAlgebra
    have h : e.nm = fun _ => 1 := funext fun b => Algebra.norm_eq_one_of_not_module_finite hfin b
    rw [h]; exact continuousAt_const

theorem exists_valued_nm_sub_one_le {x y : LF} (e : Ext x y) {c : x.K} (hc : c ≠ 0) :
    ∃ k : ℕ, ∀ b : y.K, Valued.v (b - 1) ≤ WithZero.exp (-(k : ℤ)) → Valued.v (e.nm b - 1) ≤ Valued.v c := by
  have h1 : e.nm 1 = 1 := by
    letI := e.f.toAlgebra
    show Algebra.norm x.K (1 : y.K) = 1
    simp
  have hb : {z : x.K | Valued.v (z - 1) ≤ Valued.v c} ∈ 𝓝 (e.nm 1) := by
    rw [h1]
    exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_ball (1 : x.K) (fun s => s ≤ Valued.v c) (fun _ _ h h' => h.trans h') hc le_rfl).isOpen.mem_nhds
      (by simp)
  obtain ⟨g, hg⟩ := Valued.mem_nhds.1 ((continuousAt_nm_one e).preimage_mem_nhds hb)
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.restrict_small g
  exact ⟨k, fun b hb => hg (hk _ hb)⟩

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
