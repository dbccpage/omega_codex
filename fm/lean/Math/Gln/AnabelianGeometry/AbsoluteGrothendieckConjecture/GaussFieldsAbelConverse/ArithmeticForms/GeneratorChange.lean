import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC]

theorem isClosed_FF0₂ (S : gaussFieldSetting p CC) : IsClosed (S.FF0 : Set CC) := by
  rw [S.FF0_eq]
  exact isClosed_closure

theorem inv_prime_mem_FF0_and_one_lt_norm (S : gaussFieldSetting p CC) : (p : CC)⁻¹ ∈ S.FF0 ∧ 1 < ‖(p : CC)⁻¹‖ := by
  refine ⟨inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, S.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem ho_lift (K : Subfield CC) (q : Polynomial CC) (hq : ∀ n, q.coeff n ∈ K) :
    ∃ q' : Polynomial K, q'.map K.subtype = q := by
  have h : q ∈ Polynomial.lifts K.subtype :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩
  exact (Polynomial.mem_lifts q).1 h

theorem ho_isIntegral (K : Subfield CC) (x : CC) (hx : isAlgebraicOverSubfield K x) : IsIntegral K x := by
  obtain ⟨q, hq0, hqK, hqx⟩ := hx
  obtain ⟨q', rfl⟩ := ho_lift K q hqK
  refine (IsAlgebraic.isIntegral ⟨q', fun h => hq0 (by rw [h, Polynomial.map_zero]), ?_⟩)
  rw [Polynomial.aeval_def]
  rw [Polynomial.eval_map] at hqx
  exact hqx

theorem ho_minpoly_coeff (S : gaussFieldSetting p CC) (x : CC) (hx : IsIntegral S.FF0 x)
    (h1 : ‖x‖ ≤ 1) (n : ℕ) : ‖((minpoly S.FF0 x).coeff n : CC)‖ ≤ 1 := by
  let E : IntermediateField S.FF0 CC := IntermediateField.adjoin S.FF0 {x}
  have : FiniteDimensional S.FF0 E := IntermediateField.adjoin.finiteDimensional hx
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self S.FF0 x⟩
  let : NontriviallyNormedField S.FF0 :=
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ S.FF0 _ (inv_prime_mem_FF0_and_one_lt_norm S).1 (inv_prime_mem_FF0_and_one_lt_norm S).2
  have : CompleteSpace S.FF0 := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed _ (isClosed_FF0₂ S)
  have : IsUltrametricDist S.FF0 := IsUltrametricDist.subtype _
  have : Algebra.IsAlgebraic S.FF0 E := Algebra.IsAlgebraic.of_finite _ E
  have hspec : ‖(y : CC)‖ = spectralNorm S.FF0 E y :=
    spectralNorm_unique_field_norm_ext (K := S.FF0) (L := E)
      (f := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.ringHomPullbackAbsValue (algebraMap E CC)) (fun x => rfl) y
  have hm : (minpoly S.FF0 y).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
  have hmy : minpoly S.FF0 y = minpoly S.FF0 x :=
    (minpoly.algebraMap_eq (A := S.FF0) (algebraMap E CC).injective y).symm
  have h2 : spectralNorm S.FF0 E y ≤ 1 := hspec ▸ h1
  have h3 := (spectralValue_le_one_iff hm).1 h2 n
  rw [hmy] at h3
  exact h3

def ho_F (S : gaussFieldSetting p CC) (x : CC) : Polynomial CC := (minpoly S.FF0 x).map S.FF0.subtype

theorem ho_Alg_mono {K L : Subfield CC} (h : K ≤ L) {s : CC} (hs : isAlgebraicOverSubfield K s) :
    isAlgebraicOverSubfield L s := by
  obtain ⟨q, hq0, hqK, hqs⟩ := hs
  exact ⟨q, hq0, fun n => h (hqK n), hqs⟩

def settingWithGenerator (S : gaussFieldSetting p CC) (hS : S.x ∈ S.FF0) (x' : CC) (hx : isAlgebraicOverSubfield S.FF0 x')
    (h1 : ‖x'‖ ≤ 1) : gaussFieldSetting p CC :=
  { S with
    x := x'
    F := ho_F S x'
    F_monic := (minpoly.monic (ho_isIntegral S.FF0 x' hx)).map _
    F_coeff := fun n => by
      rw [ho_F, Polynomial.coeff_map]
      exact ⟨((minpoly S.FF0 x').coeff n).2,
        ho_minpoly_coeff S x' (ho_isIntegral S.FF0 x' hx) h1 n⟩
    F_root := by
      rw [ho_F, Polynomial.eval_map]
      have h := minpoly.aeval S.FF0 x'
      rw [Polynomial.aeval_def] at h
      exact h
    F_min := fun q hq0 hqK hqx => by
      obtain ⟨q', rfl⟩ := ho_lift S.FF0 q hqK
      have hq'0 : q' ≠ 0 := fun h => hq0 (by rw [h, Polynomial.map_zero])
      have hq'x : Polynomial.aeval x' q' = 0 := by
        rw [Polynomial.aeval_def]
        rw [Polynomial.eval_map] at hqx
        exact hqx
      rw [ho_F, Polynomial.natDegree_map_eq_of_injective S.FF0.subtype_injective,
        Polynomial.natDegree_map_eq_of_injective S.FF0.subtype_injective]
      exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq'0 hq'x)
    FF := Subfield.closure ((S.FF0 : Set CC) ∪ {x'})
    FF_eq := rfl
    dense := by
      apply Set.eq_univ_of_univ_subset
      rw [← S.dense]
      apply closure_mono
      intro s hs
      refine ho_Alg_mono ?_ hs
      rw [S.FF_eq, Subfield.closure_le]
      rintro z (hz | hz)
      · exact Subfield.subset_closure (Or.inl hz)
      · rw [Set.mem_singleton_iff.1 hz]
        exact Subfield.subset_closure (Or.inl hS) }

theorem settingWithGenerator_x (S : gaussFieldSetting p CC) (hS : S.x ∈ S.FF0) (x' : CC) (hx : isAlgebraicOverSubfield S.FF0 x')
    (h1 : ‖x'‖ ≤ 1) : (settingWithGenerator S hS x' hx h1).x = x' := rfl

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
