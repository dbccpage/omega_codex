import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConvolutionOperators
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CongruenceSubgroups
set_option autoImplicit false
open Matrix LocalCorrespondence Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

def el (i j : Fin n) (h : i ≠ j) (a : x.K) : x.G n where
  val := Matrix.transvection i j a
  inv := Matrix.transvection i j (-a)
  val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ h, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel, Matrix.transvection_zero]

theorem continuous_elementaryMatrix (i j : Fin n) (h : i ≠ j) : Continuous (el (x := x) i j h) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
  · refine continuous_matrix fun a b => ?_
    simp only [Function.comp_apply, el, Units.inv_mk, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop

theorem not_fin (hn : 2 ≤ n) (σ : LocalCorrespondence.Irr x n) (hσ : σ.Generic) : ¬ FiniteDimensional ℂ σ.V := by
  intro hfd
  obtain ⟨ψ, hψ, hψ1⟩ := QuaternionJacquetLanglands.HolomorphicFormsSubspace.exists_psi x.v
  obtain ⟨w, ⟨Λ, a, hΛ, rfl⟩, hW⟩ := hσ ψ hψ hψ1
  let b := Module.finBasis ℂ σ.V
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  let U : Set (x.G n) := ⋂ k, {g | σ.π g (b k) = b k}
  have hU : IsOpen U := isOpen_iInter_of_finite fun k => σ.smooth (b k)
  have hU1 : ∀ g ∈ U, σ.π g = 1 := fun g hg => b.ext fun k => Set.mem_iInter.1 hg k
  have hV : IsOpen (el (x := x) i0 i1 h01 ⁻¹' U) := hU.preimage (continuous_elementaryMatrix i0 i1 h01)
  have e0 : el (x := x) i0 i1 h01 0 = 1 := Units.ext (Matrix.transvection_zero _ _)
  have h0 : (0 : x.K) ∈ el (x := x) i0 i1 h01 ⁻¹' U := by
    rw [Set.mem_preimage, e0]
    exact Set.mem_iInter.2 fun k => by simp
  obtain ⟨t, ht, ht0⟩ : ∃ t : x.K, t ∈ el (x := x) i0 i1 h01 ⁻¹' U ∧ t ≠ 0 := by
    have h := (hV.mem_nhds h0)
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds h)
      (self_mem_nhdsWithin : {(0 : x.K)}ᶜ ∈ 𝓝[≠] (0 : x.K)))
    exact ⟨t, ht.1, ht.2⟩
  have hall : ∀ s : x.K, s ≠ 0 → σ.π (el i0 i1 h01 (s * t)) = 1 := fun s hs => by
    let d : x.G n := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun k => if k = i0 then s else 1)
      (by rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.2 fun k _ => ?_; split_ifs <;> simp [hs])
    have e : el i0 i1 h01 (s * t) * d = d * el i0 i1 h01 t := by
      refine Units.ext ?_
      show Matrix.transvection i0 i1 (s * t) * Matrix.diagonal (fun k => if k = i0 then s else 1) =
        Matrix.diagonal (fun k => if k = i0 then s else 1) * Matrix.transvection i0 i1 t
      simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one]
      congr 1
      ext p q
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
      by_cases h : i0 = p ∧ i1 = q
      · rw [if_pos h, if_pos h, if_neg (fun e => h01 (h.2.trans e).symm), if_pos h.1.symm, mul_one]
      · rw [if_neg h, if_neg h, zero_mul, mul_zero]
    have := congrArg σ.π (eq_mul_inv_of_mul_eq e)
    rwa [map_mul, map_mul, hU1 _ ht, mul_one, ← map_mul, mul_inv_cancel, map_one] at this
  obtain ⟨s0, hs0⟩ : ∃ s, ψ s ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ1 (DFunLike.ext _ _ fun s => by simpa using h s)
  have hs1 : s0 ≠ 0 := fun h => hs0 (by rw [h]; exact ψ.map_zero_eq_one)
  have hel : σ.π (el i0 i1 h01 s0) = 1 := by
    have := hall (s0 / t) (div_ne_zero hs1 ht0)
    rwa [div_mul_cancel₀ _ ht0] at this
  have hlt : i0 < i1 := by simp [i0, i1, Fin.lt_def]
  have hsum : (∑ i, ∑ j, if (i : Fin n).val + 1 = (j : Fin n).val then (el i0 i1 h01 s0).val i j else 0) = s0 := by
    rw [Finset.sum_eq_single i0, Finset.sum_eq_single i1]
    · simp [i0, i1, el, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
    · intro j _ hj
      rw [if_neg]
      intro h; exact hj (Fin.ext (by simpa [i0, i1] using h.symm))
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have : i ≠ j := fun e => by subst e; omega
        simp [el, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, this, Ne.symm hi]
      · rfl
    · simp
  have hz : ∀ v, Λ v = 0 := fun v => by
    have h := hΛ (el i0 i1 h01 s0) (fun i j hij => by
        have h1 : i ≠ j := (ne_of_lt hij).symm
        simp only [el, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, if_neg h1, zero_add]
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact absurd hij (not_lt.2 hlt.le))
      (fun i => by
        simp only [el, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, if_true]
        rw [if_neg, add_zero]
        rintro ⟨e1, e2⟩; exact h01 (e1.trans e2.symm)) v
    rw [hel, hsum, Module.End.one_apply] at h
    have : ((ψ s0 : ℂ) - 1) * Λ v = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (Subtype.ext (by simpa using sub_eq_zero.1 h')) hs0
    · exact h'
  exact hW (funext fun g => hz _)

end ArtinGaloisProofs.PrincipalSeriesFixedDimension
