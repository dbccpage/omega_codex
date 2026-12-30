import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.GeneratorChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

def gh_Ab (K : Subfield CC) : Subfield CC := (algebraicClosure K CC).toSubfield.topologicalClosure

theorem gh_Ab_closed (K : Subfield CC) : IsClosed (gh_Ab K : Set CC) :=
  Subfield.isClosed_topologicalClosure _

theorem gh_alg_of (K : Subfield CC) (s : CC) (h : IsAlgebraic K s) : isAlgebraicOverSubfield K s := by
  obtain ⟨q, hq0, hq⟩ := h
  refine ⟨q.map (algebraMap K CC), (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hq0,
    fun n => by rw [coeff_map]; exact (q.coeff n).2, ?_⟩
  rw [eval_map, ← aeval_def]; exact hq

theorem gh_mem_A (K : Subfield CC) (s : CC) (h : isAlgebraicOverSubfield K s) : s ∈ gh_Ab K :=
  Subfield.le_topologicalClosure _ (mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield K s h))

theorem gh_le_Ab (K : Subfield CC) : K ≤ gh_Ab K := fun s hs =>
  gh_mem_A K s ⟨X - C s, X_sub_C_ne_zero s, fun n => by
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> simp_all [sub_mem, one_mem, zero_mem, neg_mem], by simp⟩

theorem gh_Ab_alg (K : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) : IsAlgClosed (gh_Ab K) := by
  set A := algebraicClosure K CC
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let j : A →+* gh_Ab K :=
    { toFun := fun a => ⟨a.1, Subfield.le_topologicalClosure _ a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hd : DenseRange j := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 x.2 r hr
    exact ⟨⟨y, hy⟩, hdist⟩
  let _ : NontriviallyNormedField (gh_Ab K) :=
    { (inferInstance : NormedField (gh_Ab K)) with
      non_trivial := ⟨(p : gh_Ab K)⁻¹, by
        have : (((p : gh_Ab K)⁻¹ : gh_Ab K) : CC) = (p : CC)⁻¹ := by simp
        change 1 < ‖(((p : gh_Ab K)⁻¹ : gh_Ab K) : CC)‖
        rw [this, norm_inv, hp, inv_inv]; exact hp1⟩ }
  have : CompleteSpace (gh_Ab K) := (gh_Ab_closed K).completeSpace_coe
  have : IsUltrametricDist (gh_Ab K) := IsUltrametricDist.subtype _
  letI : Algebra A (gh_Ab K) := j.toAlgebra
  exact IsAlgClosed.of_denseRange (K := A) (L := gh_Ab K) hd

theorem gh_Ab_mem (K : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (s : CC)
    (hs : isAlgebraicOverSubfield (gh_Ab K) s) : s ∈ gh_Ab K := by
  haveI := gh_Ab_alg K hp
  have hi : IsIntegral (gh_Ab K) s := AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂.ho_isIntegral _ s hs
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (gh_Ab K) (minpoly.irreducible hi)
  have h2 : (minpoly (gh_Ab K) s).natDegree = 1 := natDegree_eq_of_degree_eq_some h1
  obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h2
  rw [← ha]; exact a.2

theorem gh_dense (K F : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hF : closure {s : CC | isAlgebraicOverSubfield F s} = Set.univ) (hFK : F ≤ gh_Ab K) :
    closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ := by
  have h1 : Set.univ ⊆ (gh_Ab K : Set CC) := by
    rw [← hF]
    refine closure_minimal (fun s hs => gh_Ab_mem K hp s (AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono hFK hs))
      (gh_Ab_closed K)
  refine Set.eq_univ_of_univ_subset fun s _ => ?_
  have hs : s ∈ closure ((algebraicClosure K CC : Set CC)) := h1 (Set.mem_univ s)
  exact closure_mono (fun t ht => gh_alg_of K t (mem_algebraicClosure_iff.1 ht)) hs

end AbsoluteGrothendieck.W71.GaussFamilies
