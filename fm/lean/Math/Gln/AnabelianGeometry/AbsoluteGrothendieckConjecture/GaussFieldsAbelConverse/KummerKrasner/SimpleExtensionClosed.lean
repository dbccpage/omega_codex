import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem FF0_closed (S : gaussFieldSetting p CC) : IsClosed (S.FF0 : Set CC) := by
  rw [S.FF0_eq]; exact isClosed_closure

theorem prime_inv_mem_FF0_and_one_lt_norm (S : gaussFieldSetting p CC) : (p : CC)⁻¹ ∈ S.FF0 ∧ 1 < ‖(p : CC)⁻¹‖ := by
  refine ⟨inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, S.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem minpoly_coeff (S : gaussFieldSetting p CC) (x : CC) (hx : IsIntegral S.FF0 x)
    (h1 : ‖x‖ ≤ 1) (n : ℕ) : ‖((minpoly S.FF0 x).coeff n : CC)‖ ≤ 1 := by
  let E : IntermediateField S.FF0 CC := IntermediateField.adjoin S.FF0 {x}
  have : FiniteDimensional S.FF0 E := IntermediateField.adjoin.finiteDimensional hx
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self S.FF0 x⟩
  let : NontriviallyNormedField S.FF0 :=
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ S.FF0 _ (prime_inv_mem_FF0_and_one_lt_norm S).1 (prime_inv_mem_FF0_and_one_lt_norm S).2
  have : CompleteSpace S.FF0 := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed _ (FF0_closed S)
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

def simpleExtensionSetting (S : gaussFieldSetting p CC) (z : CC) (hz : IsIntegral S.FF0 z) (h1 : ‖z‖ ≤ 1) :
    gaussFieldSetting p CC where
  norm_p := S.norm_p
  zp := S.zp
  zp_cont := S.zp_cont
  g := S.g
  C' := S.C'
  C'_closed := S.C'_closed
  C'_algClosed := S.C'_algClosed
  y := S.y
  gauss := S.gauss
  FF0 := S.FF0
  FF0_eq := S.FF0_eq
  x := z
  F := (minpoly S.FF0 z).map S.FF0.subtype
  F_monic := (minpoly.monic hz).map _
  F_coeff := fun n => by
    rw [Polynomial.coeff_map]
    exact ⟨((minpoly S.FF0 z).coeff n).2, minpoly_coeff S z hz h1 n⟩
  F_root := by
    rw [Polynomial.eval_map]
    exact minpoly.aeval S.FF0 z
  F_min := fun q hq0 hqK hqx => by
    have hl : q ∈ Polynomial.lifts S.FF0.subtype :=
      (Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, hqK n⟩, rfl⟩
    obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts q).1 hl
    have hq'0 : q' ≠ 0 := fun h => hq0 (by rw [h, Polynomial.map_zero])
    have hq'x : Polynomial.aeval z q' = 0 := by
      rw [Polynomial.aeval_def]
      rw [Polynomial.eval_map] at hqx
      exact hqx
    rw [Polynomial.natDegree_map_eq_of_injective S.FF0.subtype_injective,
      Polynomial.natDegree_map_eq_of_injective S.FF0.subtype_injective]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq'0 hq'x)
  FF := Subfield.closure ((S.FF0 : Set CC) ∪ {z})
  FF_eq := rfl
  dense := by
    apply Set.eq_univ_of_univ_subset
    rw [← AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S]
    apply closure_mono
    intro s hs
    obtain ⟨q, hq0, hqK, hqs⟩ := hs
    exact ⟨q, hq0, fun n => Subfield.subset_closure (Or.inl (hqK n)), hqs⟩

theorem isClosed_adjoin_of_isIntegral_FF0 (S : gaussFieldSetting p CC) (z : CC) (hz : IsIntegral S.FF0 z) :
    IsClosed (Subfield.closure ((S.FF0 : Set CC) ∪ {z}) : Set CC) := by
  have hp1 : ‖(p : CC)‖ < 1 := by
    rw [S.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖z‖ + 1) by positivity) hp1
  set z' := (p : CC) ^ m * z with hz'
  have hz'1 : ‖z'‖ ≤ 1 := by
    rw [hz', norm_mul, norm_pow]
    have h0 : 0 < ‖z‖ + 1 := by positivity
    rw [lt_div_iff₀ h0] at hm
    nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg (p : CC)) m]
  have hpm : (p : CC) ^ m ∈ S.FF0 := pow_mem (natCast_mem _ p) m
  have hz'i : IsIntegral S.FF0 z' :=
    (isIntegral_algebraMap (x := (⟨_, hpm⟩ : S.FF0))).mul hz
  have hp0 : (p : CC) ^ m ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have heq : Subfield.closure ((S.FF0 : Set CC) ∪ {z}) =
      Subfield.closure ((S.FF0 : Set CC) ∪ {z'}) := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro w (hw | hw)
      · exact Subfield.subset_closure (Or.inl hw)
      · rw [Set.mem_singleton_iff.1 hw]
        have e : z = ((p : CC) ^ m)⁻¹ * z' := by rw [hz', ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
        rw [e]
        exact mul_mem (inv_mem (Subfield.subset_closure (Or.inl hpm)))
          (Subfield.subset_closure (Or.inr rfl))
    · rw [Subfield.closure_le]
      rintro w (hw | hw)
      · exact Subfield.subset_closure (Or.inl hw)
      · rw [Set.mem_singleton_iff.1 hw, hz']
        exact mul_mem (Subfield.subset_closure (Or.inl hpm)) (Subfield.subset_closure (Or.inr rfl))
  rw [heq]
  exact isClosed_FF (simpleExtensionSetting S z' hz'i hz'1)

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
