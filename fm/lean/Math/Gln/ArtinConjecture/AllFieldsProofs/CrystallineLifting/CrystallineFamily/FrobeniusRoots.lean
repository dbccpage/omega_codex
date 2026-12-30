import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Characters.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem residueDegreeDvd_fixingSubgroup_resDeg (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  obtain ⟨g, hg, f, f0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open (p := p) (U := 𝒦.fixingSubgroup) (IntermediateField.fixingSubgroup_isOpen 𝒦)
  have h : ({f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} : Set ℕ).Nonempty :=
    ⟨f, f0, g, hg, fun x hx => by simpa [PadicHodge.Deg] using hd x hx⟩
  obtain ⟨f0', s, hs, hsd⟩ := Nat.sInf_mem h
  exact PeriodModule.UnitValueMap.residueDegree_of_frobenius hs f0' fun x hx => by
    rw [pow_zero, pow_one]
    exact hsd x hx

theorem roots_unique {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {n : ℕ} {V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)}
    {α β : Fin (n + 1) → PadicAlgCl p} (ha : Roots 𝒦 V α) (hb : Roots 𝒦 V β) :
    ∏ i, (Polynomial.X - Polynomial.C (α i)) = ∏ i, (Polynomial.X - Polynomial.C (β i)) := by
  obtain ⟨A, hA, eA⟩ := ha
  obtain ⟨B, hB, eB⟩ := hb
  obtain ⟨X, e⟩ := (EichlerShimuraIwahori.laws_holds p).uniq _ _ _ _ _ _ (IntermediateField.fixingSubgroup_isOpen 𝒦) (residueDegreeDvd_fixingSubgroup_resDeg 𝒦) hA hB
  rw [← eA, ← eB]
  have : B = X.val * A * X⁻¹.val := by rw [← e, Units.mul_inv_cancel_right]
  rw [this, Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj X A).symm

theorem root_le {R : Type} [CommRing R] (f : R →+* PadicAlgCl p) (hf : ∀ a, ‖f a‖ ≤ 1) {P : Polynomial R} (hP : P.Monic)
    {r : PadicAlgCl p} (h : (P.map f).IsRoot r) : ‖r‖ ≤ 1 := by
  by_contra hr
  push Not at hr
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at h
  have e := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_pow] at e
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · simp [h0] at e
  have bd : ‖∑ i ∈ Finset.range P.natDegree, f (P.coeff i) * r ^ i‖ ≤ ‖r‖ ^ (P.natDegree - 1) :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (hf _)).trans (pow_le_pow_right₀ hr.le ?_)
      have := Finset.mem_range.1 hi
      omega
  rw [← e] at bd
  exact absurd bd (not_le.2 (pow_lt_pow_right₀ hr (by omega)))

def idx {m : ℕ} (l : Fin (m + 1)) : Fin (m + 1) := if h : l = Fin.last m then 0 else ⟨l.val + 1, by
  have : l.val ≠ m := fun e => h (Fin.ext e)
  omega⟩

theorem psiRoots_mul (C : Const p) (𝒦 : PField p) (w : ℕ) (z : Fin C.N → PadicAlgCl p) (x : Fin C.N → PadicAlgCl p)
    (i : Fin C.N) : psiRoots C 𝒦 w (fun l => z l * x (idx l)) i = psiRoots C 𝒦 w z i * x i := by
  unfold psiRoots
  by_cases h : i.val = 0
  · have e : idx (Fin.last (2 * C.b)) = i := by simp [idx]; exact Fin.ext h.symm
    simp only [h, if_true, e]
    ring
  · have hi : i.val < 2 * C.b + 1 := i.isLt
    have ne : (⟨i.val - 1, by omega⟩ : Fin C.N) ≠ Fin.last (2 * C.b) := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have e : idx (⟨i.val - 1, by omega⟩ : Fin C.N) = i := by
      unfold idx
      rw [dif_neg ne]
      exact Fin.ext (by simp; omega)
    simp only [if_neg h]
    rw [e]; ring
end ArtinAllFieldsProofs.FiniteAlgebraDilation
