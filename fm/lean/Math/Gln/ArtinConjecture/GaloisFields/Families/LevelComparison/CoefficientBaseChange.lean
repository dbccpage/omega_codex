import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenspaceEmbedding
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem descendedBasicLattice_galois_fixed {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ DescendedBasicLattice c W0) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p)
    (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)) (hf : IsGalV c W0 s f) : f x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy.2 s f hf
  | zero => exact map_zero f
  | add y z _ _ h1 h2 => rw [map_add, h1, h2]
  | smul o y _ h =>
    rw [Subring.smul_def, hf.1, h]
    have e : s (o : Ql B.p) = (o : Ql B.p) := s.commutes ⟨(o : Ql B.p), o.2.1⟩
    rw [e]

theorem mem_coefficientField_of_fixed {a : Ql B.p} (h : ∀ s : Ql B.p ≃ₐ[c.Ep] Ql B.p, s a = a) : a ∈ c.Ep := by
  have h1 : a ∈ IntermediateField.fixedField (⊥ : IntermediateField c.Ep (Ql B.p)).fixingSubgroup :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun s _ => h s
  rw [InfiniteGalois.fixedField_fixingSubgroup] at h1
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.1 h1
  rw [← he]
  exact e.2

theorem mem_Oof {x : Ql B.p} (h1 : x ∈ c.Ep) (h2 : ‖x‖ ≤ 1) : x ∈ Oof B c.Ep :=
  Subring.mem_inf.2 ⟨h1, (Valuation.mem_valuationSubring_iff _ _).2 (NNReal.coe_le_coe.1 h2)⟩

theorem prime_pow_mem_coefficientField (k : ℕ) : (B.p : Ql B.p) ^ k ∈ c.Ep :=
  pow_mem (c.Ep.natCast_mem B.p) k

theorem p_mul_mem (k : ℕ) {x : Ql B.p} (h1 : x ∈ c.Ep) (h2 : ‖(B.p : Ql B.p) ^ k * x‖ ≤ 1) :
    (B.p : Ql B.p) ^ k * x ∈ Oof B c.Ep :=
  mem_Oof (c.Ep.mul_mem (prime_pow_mem_coefficientField k) h1) h2

theorem sub_smul' (a b : Ql B.p) (v : AmbientWeightTensorSpace (WFb W0)) : (a - b) • v = a • v - b • v := sub_smul a b v

set_option maxHeartbeats 800000 in
theorem linearIndependent_coe_descendedBasicLattice {ι : Type} (b : ι → DescendedBasicLattice c W0) (hb : LinearIndependent c.O b) :
    LinearIndependent (Ql B.p) fun j => ((b j : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0)) := by
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.induction_on with
  | empty => intro a _ i hi; simp at hi
  | @insert j0 S hj ih =>
    intro a ha
    by_cases h0 : a j0 = 0
    · rw [Finset.sum_insert hj, h0, zero_smul, zero_add] at ha
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h0
      · exact ih a ha i hi
    · exfalso
      let a' : ι → Ql B.p := fun i => (a j0)⁻¹ * a i
      have h1 : a' j0 = 1 := inv_mul_cancel₀ h0
      have ha' : ∑ i ∈ insert j0 S, a' i • ((b i : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0)) = 0 := by
        simp only [a', mul_smul]
        rw [← Finset.smul_sum, ha, smul_zero]
      have hfix : ∀ i ∈ insert j0 S, a' i ∈ c.Ep := by
        intro i hi
        refine mem_coefficientField_of_fixed fun s => ?_
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h1]; exact map_one s
        · obtain ⟨f, hf⟩ := basicWeightGaloisActionExists_holds D c W0 s
          have e : ∑ i ∈ insert j0 S, s (a' i) • ((b i : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0)) = 0 := by
            have := congrArg f ha'
            rw [map_sum, map_zero] at this
            refine (Finset.sum_congr rfl fun l _ => ?_).trans this
            rw [hf.1, descendedBasicLattice_galois_fixed (b l).2 s f hf]
          have e2 : ∑ i ∈ S, (s (a' i) - a' i) • ((b i : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0)) = 0 := by
            rw [Finset.sum_insert hj, h1, map_one] at e
            rw [Finset.sum_insert hj, h1] at ha'
            refine (Finset.sum_congr rfl fun l _ => sub_smul' _ _ _).trans ?_
            refine (Finset.sum_sub_distrib _ _).trans (sub_eq_zero.2 ?_)
            exact add_left_cancel (e.trans ha'.symm)
          exact sub_eq_zero.1 (ih _ e2 i hi)
      obtain ⟨k, hk⟩ := ArtinGaloisProofs.CoefficientLatticeFiniteness.pow_norm_fin (B := B) fun i : (insert j0 S : Finset ι) => a' i.1
      have hO : ∀ i ∈ insert j0 S, (B.p : Ql B.p) ^ k * a' i ∈ Oof B c.Ep := fun i hi => by
        refine p_mul_mem k (hfix i hi) ?_
        generalize ha'' : a' = aa at hk
        exact hk ⟨i, hi⟩
      clear_value a'
      let o : ι → c.O := fun i => if hi : i ∈ insert j0 S then
        ⟨(B.p : Ql B.p) ^ k * a' i, hO i hi⟩
        else 0
      have ho : ∑ i ∈ insert j0 S, o i • b i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero, ← smul_zero ((B.p : Ql B.p) ^ k), ← ha', Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [o, dif_pos hi, Submodule.coe_smul, Subring.smul_def, smul_smul]
      have ho' : ∑ i ∈ insert j0 S, o i • b i = ∑ i ∈ insert j0 S, (fun _ => (0 : c.O)) i • b i :=
        ho.trans (Finset.sum_eq_zero fun i _ => zero_smul c.O (b i)).symm
      have := congrArg Subtype.val ((linearIndependent_iff'ₛ.1 hb) _ o _ ho' j0 (Finset.mem_insert_self _ _))
      simp only [o, dif_pos (Finset.mem_insert_self j0 S), h1, mul_one] at this
      exact pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime B.p).ne_zero) this

theorem latticeBaseChangeMap_tmul₂ (a : Ql B.p) (v : DescendedBasicLattice c W0) :
    latticeBaseChangeMap W0 (TensorProduct.tmul c.O a v) = a • (v : AmbientWeightTensorSpace (WFb W0)) := by
  simp [latticeBaseChangeMap]

theorem latticeBaseChangeMap_injective₂ : Function.Injective (latticeBaseChangeMap W0 (c := c)) := by
  have := (descendedLatticeFreeSpanning_holds D c W0).1
  let b := Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)
  have hli := linearIndependent_coe_descendedBasicLattice _ b.linearIndependent
  rw [injective_iff_map_eq_zero]
  intro x hx
  let bb := Algebra.TensorProduct.basis (Ql B.p) b
  have e : latticeBaseChangeMap W0 (c := c) = bb.constr (Ql B.p) fun j => ((b j : DescendedBasicLattice c W0) : AmbientWeightTensorSpace (WFb W0)) :=
    bb.ext fun j => by rw [Basis.constr_basis, Algebra.TensorProduct.basis_apply, latticeBaseChangeMap_tmul₂, one_smul]
  rw [e, Basis.constr_apply] at hx
  have h0 : bb.repr x = 0 := linearIndependent_iff.1 hli _ hx
  exact bb.repr.map_eq_zero_iff.1 h0

theorem range_latticeBaseChangeMap : LinearMap.range (latticeBaseChangeMap W0 (c := c)) = WeylModuleTensorSpan (WFb W0) := by
  rw [← (descendedLatticeFreeSpanning_holds D c W0).2.2]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a v => rw [latticeBaseChangeMap_tmul₂]; exact Submodule.smul_mem _ _ (Submodule.subset_span v.2)
    | add x y h1 h2 => rw [map_add]; exact add_mem h1 h2
  · refine Submodule.span_le.2 fun v hv => ⟨TensorProduct.tmul c.O 1 ⟨v, hv⟩, ?_⟩
    rw [latticeBaseChangeMap_tmul₂, one_smul]

theorem latticeBaseChangeMap_mem (x : LatticeScalarExtension W0 (c := c)) : latticeBaseChangeMap W0 x ∈ WeylModuleTensorSpan (WFb W0) := by
  rw [← range_latticeBaseChangeMap (c := c)]; exact ⟨x, rfl⟩

def jE (c : Coef B) (W0 : BasicWeightData D) : LatticeScalarExtension W0 (c := c) ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0) :=
  LinearEquiv.ofBijective ((latticeBaseChangeMap W0).codRestrict _ latticeBaseChangeMap_mem)
    ⟨fun _ _ h => latticeBaseChangeMap_injective₂ (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ : (y : AmbientWeightTensorSpace (WFb W0)) ∈ LinearMap.range (latticeBaseChangeMap W0 (c := c)) := by rw [range_latticeBaseChangeMap]; exact y.2
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem coe_latticeBaseChangeEquiv (x : LatticeScalarExtension W0 (c := c)) : (jE c W0 x : AmbientWeightTensorSpace (WFb W0)) = latticeBaseChangeMap W0 x := rfl

theorem basic_coefficient_rep_mem_subspace (g : PadicGeneralLinearProduct D) {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleTensorSpan (WFb W0)) : WeylModulePadicRepresentation (WFb W0) g x ∈ WeylModuleTensorSpan (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    refine Submodule.subset_span ⟨fun i => (WFb W0 i.tau).ξ (embeddingFactorHom D i g) (f i), fun i => (WFb W0 i.tau).stab _ _ (hf i), ?_⟩
    exact PiTensorProduct.map_tprod _ _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul a y _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end ArtinGaloisProofs.EigenspaceEmbedding
