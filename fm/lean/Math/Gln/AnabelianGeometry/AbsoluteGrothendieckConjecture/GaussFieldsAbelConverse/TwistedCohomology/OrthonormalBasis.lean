import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.OrthonormalFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

def unramifiedImage (A : GaussFieldArithmeticForm S) : Subfield CC := (completedMaxUnramified p).map A.io

def unramifiedGaussField (A : GaussFieldArithmeticForm S) : Subfield CC :=
  (Subfield.closure ((unramifiedImage A : Set CC) ∪ Set.range S.y)).topologicalClosure

theorem unramifiedImage_le_constants (A : GaussFieldArithmeticForm S) : unramifiedImage A ≤ S.C' := by
  rintro _ ⟨z, -, rfl⟩; exact (A.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩

theorem unramifiedImage_le_unramifiedGaussField (A : GaussFieldArithmeticForm S) : unramifiedImage A ≤ unramifiedGaussField A := fun _ h =>
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl h))

theorem variable_mem_unramifiedGaussField (A : GaussFieldArithmeticForm S) (i : Fin S.g) : S.y i ∈ unramifiedGaussField A :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem H00_le (A : GaussFieldArithmeticForm S) : unramifiedGaussField A ≤ A.H := by
  intro z hz
  have h1 : z ∈ (A.H0 : Set CC) := by
    rw [A.H0_eq]
    refine closure_mono ?_ hz
    refine Subfield.closure_mono (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, fun u _ => completedMaxUnramified_fix u w hw, rfl⟩
  rw [A.H_eq]
  exact Subfield.subset_closure (Or.inl h1)

theorem H00_le0 (A : GaussFieldArithmeticForm S) : unramifiedGaussField A ≤ S.FF0 := by
  intro z hz
  change z ∈ (S.FF0 : Set CC)
  rw [S.FF0_eq]
  exact closure_mono (Subfield.closure_mono (Set.union_subset_union_left _ (unramifiedImage_le_constants A))) hz

theorem exists_mem_unramifiedImage_norm_sub_lt_one (A : GaussFieldArithmeticForm S) : ∀ c ∈ S.C', ‖c‖ ≤ 1 → ∃ k ∈ unramifiedImage A, ‖c - k‖ < 1 := by
  intro c hc h1
  obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding _).1 hc
  obtain ⟨b, hb, h2⟩ := AbsoluteGrothendieck.GaussPointSenTheory.G.exists_completedMaxUnramified_norm_sub_lt_one z (by rwa [A.io_norm] at h1)
  exact ⟨A.io b, ⟨b, hb, rfl⟩, by rwa [← map_sub, A.io_norm]⟩

theorem norm_coeff_le_mvPolynomialGaussNorm_of_mem_support (P : MvPolynomial (Fin S.g) S.C') (m : Fin S.g →₀ ℕ) (hm : m ∈ P.support) :
    ‖((P.coeff m : S.C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
  have := Finset.le_sup (f := fun m => ‖((P.coeff m : S.C') : CC)‖₊) hm
  exact_mod_cast this

theorem exists_mvPolynomialGaussNorm_eq_norm_coeff (P : MvPolynomial (Fin S.g) S.C') :
    ∃ m, mvPolynomialGaussNorm P = ‖((P.coeff m : S.C') : CC)‖ := by
  rcases P.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    rw [MvPolynomial.support_eq_empty] at h
    simp [mvPolynomialGaussNorm, h]
  · obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup _ h (fun m => ‖((P.coeff m : S.C') : CC)‖₊)
    exact ⟨m, by rw [mvPolynomialGaussNorm, hm]; rfl⟩

theorem exists_norm_eq_norm_unramified_of_mem_closure (A : GaussFieldArithmeticForm S) (a : CC)
    (ha : a ∈ Subring.closure ((unramifiedImage A : Set CC) ∪ Set.range S.y)) :
    ∃ k ∈ completedMaxUnramified p, ‖a‖ = ‖k‖ := by
  let ι : completedMaxUnramified p →+* S.C' := (A.io.comp (completedMaxUnramified p).subtype).codRestrict S.C'
    (fun k => (A.memIffMemRangeEmbedding _).2 ⟨k, rfl⟩)
  let φ : MvPolynomial (Fin S.g) (completedMaxUnramified p) →+* CC :=
    (MvPolynomial.eval₂Hom S.C'.subtype S.y).comp (MvPolynomial.map ι)
  have hle : Subring.closure ((unramifiedImage A : Set CC) ∪ Set.range S.y) ≤ φ.range := by
    rw [Subring.closure_le]
    rintro _ (⟨k, hk, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨k, hk⟩, by simp [φ, ι]⟩
    · exact ⟨MvPolynomial.X i, by simp [φ]⟩
  obtain ⟨Q, rfl⟩ := hle ha
  obtain ⟨m, hm⟩ := exists_mvPolynomialGaussNorm_eq_norm_coeff (MvPolynomial.map ι Q)
  refine ⟨(MvPolynomial.coeff m Q : completedMaxUnramified p).1, (MvPolynomial.coeff m Q : completedMaxUnramified p).2, ?_⟩
  rw [← A.io_norm]
  refine (S.gauss _).trans (hm.trans ?_)
  rw [CompatibilityTheory.MvPolynomial.coeff_map]
  rfl

theorem exists_orthonormal_basis_unramifiedGaussField (A : GaussFieldArithmeticForm S) : ∃ m : Set CC, m ⊆ unramifiedGaussField A ∧ isOrthonormalOver S.C' m ∧
    (unramifiedGaussField A : Set CC) ⊆ closure (Submodule.span S.C' m : Set CC) := by
  obtain ⟨π, hπ, h0, h1, hv⟩ := discrete_of (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K0_discrete
  refine exists_isOrthonormalOver_subset_closure_span S.C' (unramifiedImage A) (unramifiedGaussField A) (unramifiedImage_le_constants A) (unramifiedImage_le_unramifiedGaussField A) (exists_mem_unramifiedImage_norm_sub_lt_one A) (A.io π)
    ⟨π, hπ, rfl⟩ (by rw [← norm_pos_iff, A.io_norm]; exact h0) (by rwa [A.io_norm]) ?_
  intro z hz hz1
  rw [A.io_norm]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact h0.le
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hz ‖z‖ hpos
  have haz : ‖a‖ = ‖z‖ := by
    have hd' : ‖a - z‖ < ‖z‖ := by rw [← dist_eq_norm, dist_comm]; exact hd
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd'.ne'
    rwa [add_sub_cancel, max_eq_left hd'.le] at this
  obtain ⟨a1, h3, a2, h4, rfl⟩ := Subfield.mem_closure_iff.1 ha
  obtain ⟨k1, hk1, e1⟩ := exists_norm_eq_norm_unramified_of_mem_closure A a1 h3
  obtain ⟨k2, hk2, e2⟩ := exists_norm_eq_norm_unramified_of_mem_closure A a2 h4
  have e3 : ‖k1 / k2‖ = ‖z‖ := by rw [← haz, norm_div, norm_div, e1, e2]
  obtain ⟨n, hn⟩ := hv (k1 / k2) ((completedMaxUnramified p).div_mem hk1 hk2)
    (by rw [← norm_pos_iff, e3]; exact hpos)
  rw [← e3, hn] at hz1 ⊢
  have hn1 : 1 ≤ n := by
    by_contra hc
    exact absurd hz1 (not_lt.2 (one_le_zpow_of_nonpos₀ h0 h1.le (by omega)))
  simpa using zpow_le_zpow_right_of_le_one₀ h0 h1.le hn1

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
