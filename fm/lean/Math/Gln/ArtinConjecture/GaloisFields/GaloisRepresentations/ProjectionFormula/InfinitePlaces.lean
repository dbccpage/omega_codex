import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.WeilDeligneSatakeParameters

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField Complex SymmetricPowerDeduction
open ArtinGalois.Aut (orient)
open ArtinGalois.Par
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.WeilDeligneProjectionFormula

theorem real_tensor_parameter_eq_bind (P Q : Multiset (RI × ℝ)) :
    tensorReal P Q = P.bind fun a => Q.bind fun b => (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2) := rfl

theorem tensor_real_multiset_comm (P Q : Multiset (RI × ℝ)) : tensorReal P Q = tensorReal Q P := WeilDeligneTheory.laws_real.tensorComm₂ P Q
theorem real_tensor_parameter_add_left (P P' Q : Multiset (RI × ℝ)) : tensorReal (P + P') Q = tensorReal P Q + tensorReal P' Q := by
  simp only [real_tensor_parameter_eq_bind, Multiset.add_bind]
theorem real_tensor_parameter_add_right (P Q Q' : Multiset (RI × ℝ)) : tensorReal P (Q + Q') = tensorReal P Q + tensorReal P Q' := by
  rw [tensor_real_multiset_comm, real_tensor_parameter_add_left, tensor_real_multiset_comm Q, tensor_real_multiset_comm Q']
theorem complex_tensor_parameter_add_left (P P' Q : Multiset (ℤ × ℂ)) : tensorComplex (P + P') Q = tensorComplex P Q + tensorComplex P' Q := by
  simp [tensorComplex, Multiset.add_bind]
theorem complex_tensor_parameter_add_right (P Q Q' : Multiset (ℤ × ℂ)) : tensorComplex P (Q + Q') = tensorComplex P Q + tensorComplex P Q' := by
  simp [tensorComplex, Multiset.bind_add]
theorem restrict_real_complex_add (P Q : Multiset (RI × ℝ)) : restrictRealParameterToComplex (P + Q) = restrictRealParameterToComplex P + restrictRealParameterToComplex Q := Multiset.add_bind ..
theorem weilInductionComplexReal_add (P Q : Multiset (ℤ × ℂ)) : weilInductionComplexReal (P + Q) = weilInductionComplexReal P + weilInductionComplexReal Q := Multiset.add_bind ..
theorem real_tensor_parameter_zero_right (P : Multiset (RI × ℝ)) : tensorReal P 0 = 0 := by simp [real_tensor_parameter_eq_bind]
theorem tensor_complex_zero (P : Multiset (ℤ × ℂ)) : tensorComplex P 0 = 0 := by simp [tensorComplex]

theorem tensor_complex_assoc (P Q R : Multiset (ℤ × ℂ)) : tensorComplex (tensorComplex P Q) R = tensorComplex P (tensorComplex Q R) := by
  simp [tensorComplex, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, add_assoc]

theorem real_tensor_parameter_assoc (P Q R : Multiset (RI × ℝ)) : tensorReal (tensorReal P Q) R = tensorReal P (tensorReal Q R) :=
  WeilDeligneTheory.laws_real.tensorAssoc₂ P Q R

theorem res_D (n : ℕ) (t x : ℝ) : restrictRealParameterToComplex ((RI.D n t).map fun c => (c, x)) =
    {((n : ℤ), (x : ℂ) + t * I), (-(n : ℤ), (x : ℂ) + t * I)} := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [RI.D, restrictRealParameterToComplex]
  · simp [RI.D, h, restrictRealParameterToComplex]

theorem induced_tensor_character (k : ℕ) (t : ℝ) (e : Bool) (u : ℝ) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inl (e, u))) = RI.D k (t + u) := by
  unfold RI.D; split_ifs
  · simp [RI.realWeilTensorDecomposition]
  · cases e <;> simp [RI.realWeilTensorDecomposition]
    exact Multiset.pair_comm _ _

theorem induced_tensor_induced (k : ℕ) (t : ℝ) (l : ℕ+) (u : ℝ) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inr (l, u)))
    = RI.D (k + l) (t + u) + RI.D ((k : ℤ) - (l : ℕ)).natAbs (t + u) := by
  rcases k with _ | k
  · simp [RI.D, RI.realWeilTensorDecomposition]; rfl
  · simp [RI.D, RI.realWeilTensorDecomposition]

theorem res_one (a b : RI × ℝ) : restrictRealParameterToComplex (tensorReal {a} {b}) = tensorComplex (restrictRealParameterToComplex {a}) (restrictRealParameterToComplex {b}) := by
  obtain ⟨r, x⟩ := a
  obtain ⟨r', y⟩ := b
  simp only [real_tensor_parameter_eq_bind, Multiset.singleton_bind]
  rcases r with ⟨e, t⟩ | ⟨m, t⟩ <;> rcases r' with ⟨e', t'⟩ | ⟨k, t'⟩
  · simp [RI.realWeilTensorDecomposition, restrictRealParameterToComplex, tensorComplex]; ring
  · simp [RI.realWeilTensorDecomposition, restrictRealParameterToComplex, tensorComplex, add_assoc, add_left_comm, add_mul]
  · simp [RI.realWeilTensorDecomposition, restrictRealParameterToComplex, tensorComplex, add_assoc, add_left_comm, add_mul]
  · simp only [RI.realWeilTensorDecomposition, Multiset.map_add, restrict_real_complex_add, res_D]
    have hc : ((x + y : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * I = (x : ℂ) + t * I + ((y : ℂ) + t' * I) := by push_cast; ring
    simp only [restrictRealParameterToComplex, tensorComplex, Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.map_cons,
      Multiset.map_singleton, hc, Nat.cast_add, neg_add]
    rcases Int.natAbs_eq (((m : ℕ) : ℤ) - ((k : ℕ) : ℤ)) with h | h
    · rw [← h, show -(((m : ℕ) : ℤ) - (k : ℕ)) = -((m : ℕ) : ℤ) + (k : ℕ) by ring]
      simp only [← Multiset.singleton_add, sub_eq_add_neg]; abel
    · rw [show (((((m : ℕ) : ℤ) - (k : ℕ)).natAbs : ℕ) : ℤ) = -((m : ℕ) : ℤ) + (k : ℕ) by omega,
        show -(-((m : ℕ) : ℤ) + (k : ℕ)) = ((m : ℕ) : ℤ) + -(k : ℕ) by ring]
      simp only [← Multiset.singleton_add]; abel

theorem restriction_tensor₂ (P Q : Multiset (RI × ℝ)) : restrictRealParameterToComplex (tensorReal P Q) = tensorComplex (restrictRealParameterToComplex P) (restrictRealParameterToComplex Q) := by
  induction P using Multiset.induction_on with
  | empty => simp [real_tensor_parameter_eq_bind, restrictRealParameterToComplex, tensorComplex]
  | cons a P ih =>
    rw [← Multiset.singleton_add, real_tensor_parameter_add_left, restrict_real_complex_add, restrict_real_complex_add, complex_tensor_parameter_add_left, ih]
    congr 1
    induction Q using Multiset.induction_on with
    | empty => simp [real_tensor_parameter_eq_bind, restrictRealParameterToComplex, tensorComplex]
    | cons b Q ih2 =>
      clear ih
      rw [← Multiset.singleton_add, real_tensor_parameter_add_right, restrict_real_complex_add, restrict_real_complex_add, complex_tensor_parameter_add_right, res_one]
      congr 1
      clear ih2
      induction Q using Multiset.induction_on with
      | empty => simp [real_tensor_parameter_eq_bind, restrictRealParameterToComplex, tensorComplex]
      | cons c Q ih3 => rw [← Multiset.singleton_add, real_tensor_parameter_add_right, restrict_real_complex_add, restrict_real_complex_add, complex_tensor_parameter_add_right, res_one, ih3]

theorem proj_one (a : RI × ℝ) (b : ℤ × ℂ) : tensorReal {a} (weilInductionComplexReal {b}) = weilInductionComplexReal (tensorComplex (restrictRealParameterToComplex {a}) {b}) := by
  obtain ⟨r, x⟩ := a
  obtain ⟨l, u⟩ := b
  have e : tensorReal (weilInductionComplexReal {(l, u)}) {(r, x)} =
      ((RI.D l.natAbs u.im).bind (RI.realWeilTensorDecomposition · r)).map fun c => (c, u.re + x) := by
    simp [real_tensor_parameter_eq_bind, weilInductionComplexReal, Multiset.bind_map, Multiset.map_bind]
  rw [tensor_real_multiset_comm, e]
  rcases r with ⟨d, t⟩ | ⟨k, t⟩
  · rw [induced_tensor_character]
    simp [restrictRealParameterToComplex, tensorComplex, weilInductionComplexReal, add_comm]
  · rw [induced_tensor_induced, Multiset.map_add]
    simp only [restrictRealParameterToComplex, tensorComplex, weilInductionComplexReal, Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.map_singleton,
      Multiset.add_bind, Multiset.singleton_add, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    rcases Int.natAbs_eq l with h | h
    · rw [show (((k : ℕ) : ℤ) + l).natAbs = l.natAbs + (k : ℕ) by omega,
        show (-((k : ℕ) : ℤ) + l).natAbs = ((l.natAbs : ℤ) - (k : ℕ)).natAbs by omega, add_comm u.re, add_comm u.im]
    · rw [show (((k : ℕ) : ℤ) + l).natAbs = ((l.natAbs : ℤ) - (k : ℕ)).natAbs by omega,
        show (-((k : ℕ) : ℤ) + l).natAbs = l.natAbs + (k : ℕ) by omega, add_comm u.re, add_comm u.im, add_comm]

theorem projection_formula_real_place (P : Multiset (RI × ℝ)) (Q : Multiset (ℤ × ℂ)) : tensorReal P (weilInductionComplexReal Q) = weilInductionComplexReal (tensorComplex (restrictRealParameterToComplex P) Q) := by
  induction Q using Multiset.induction_on with
  | empty => simp [real_tensor_parameter_eq_bind, weilInductionComplexReal, tensorComplex]
  | cons b Q ih =>
    rw [← Multiset.singleton_add, weilInductionComplexReal_add, real_tensor_parameter_add_right, complex_tensor_parameter_add_right, weilInductionComplexReal_add, ih]
    congr 1
    clear ih
    induction P using Multiset.induction_on with
    | empty => simp [real_tensor_parameter_eq_bind, restrictRealParameterToComplex, weilInductionComplexReal, tensorComplex]
    | cons a P ih2 => rw [← Multiset.singleton_add, real_tensor_parameter_add_left, restrict_real_complex_add, complex_tensor_parameter_add_left, weilInductionComplexReal_add, ih2, proj_one]

def negateWeights (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun a => (-a.1, a.2)

theorem flip_flip (P : Multiset (ℤ × ℂ)) : negateWeights (negateWeights P) = P := by simp [negateWeights, Multiset.map_map, Function.comp_def]
theorem flip_ind (P : Multiset (ℤ × ℂ)) : weilInductionComplexReal (negateWeights P) = weilInductionComplexReal P := by simp [negateWeights, weilInductionComplexReal, Multiset.bind_map]
theorem flip_res (P : Multiset (RI × ℝ)) : negateWeights (restrictRealParameterToComplex P) = restrictRealParameterToComplex P := by
  simp only [negateWeights, restrictRealParameterToComplex, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩
  · simp
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, neg_neg]
    exact Multiset.pair_comm _ _
theorem negateWeights_tensor (P Q : Multiset (ℤ × ℂ)) : negateWeights (tensorComplex P Q) = tensorComplex (negateWeights P) (negateWeights Q) := by
  simp [negateWeights, tensorComplex, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, add_comm]

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (v : InfinitePlace F) (w : InfinitePlace K)

theorem or_eq (P : Multiset (ℤ × ℂ)) :
    orient v w P = if w.embedding.comp (algebraMap F K) = v.embedding then P else negateWeights P := rfl
theorem or_or (P : Multiset (ℤ × ℂ)) : orient v w (orient v w P) = P := by
  simp only [or_eq]; split_ifs <;> simp [flip_flip]
theorem or_ind (P : Multiset (ℤ × ℂ)) : weilInductionComplexReal (orient v w P) = weilInductionComplexReal P := by
  simp only [or_eq]; split_ifs <;> simp [flip_ind]
theorem or_res (P : Multiset (RI × ℝ)) : orient v w (restrictRealParameterToComplex P) = restrictRealParameterToComplex P := by
  simp only [or_eq]; split_ifs <;> simp [flip_res]
theorem orient_complex_tensor_parameter (P Q : Multiset (ℤ × ℂ)) : orient v w (tensorComplex P Q) = tensorComplex (orient v w P) (orient v w Q) := by
  simp only [or_eq]; split_ifs <;> simp [negateWeights_tensor]
theorem or_add (P Q : Multiset (ℤ × ℂ)) : orient v w (P + Q) = orient v w P + orient v w Q := by
  simp only [or_eq]; split_ifs <;> simp [negateWeights]
theorem or_zero : orient v w (0 : Multiset (ℤ × ℂ)) = 0 := by
  simp only [or_eq]; split_ifs <;> simp [negateWeights]

theorem emb_cases (h : w.comap (algebraMap F K) = v) :
    w.embedding.comp (algebraMap F K) = v.embedding ∨
      w.embedding.comp (algebraMap F K) = ComplexEmbedding.conjugate v.embedding := by
  have : InfinitePlace.mk v.embedding = InfinitePlace.mk (w.embedding.comp (algebraMap F K)) := by
    rw [InfinitePlace.mk_embedding, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, h]
  rcases InfinitePlace.mk_eq_iff.1 this with a | a
  · exact .inl a.symm
  · exact .inr a.symm

end

section
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

theorem or_trans {v : InfinitePlace F} {u : InfinitePlace K} {x : InfinitePlace M} (hu : u.comap (algebraMap F K) = v)
    (hx : x.comap (algebraMap K M) = u) (hv : v.IsComplex) (P : Multiset (ℤ × ℂ)) :
    orient u x (orient v u P) = orient v x P := by
  have hne : ComplexEmbedding.conjugate v.embedding ≠ v.embedding := fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.2 hv) (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 h))
  simp only [or_eq, IsScalarTower.algebraMap_eq F K M, ← RingHom.comp_assoc]
  rcases emb_cases u x hx with a | a
  · rw [a, if_pos rfl]
  · have hxne : ComplexEmbedding.conjugate u.embedding ≠ u.embedding := fun h => by
      have h' : ComplexEmbedding.conjugate (u.embedding.comp (algebraMap F K)) = u.embedding.comp (algebraMap F K) :=
        congrArg (fun f : K →+* ℂ => f.comp (algebraMap F K)) h
      rcases emb_cases v u hu with b | b <;> rw [b] at h'
      · exact hne h'
      · exact hne (h'.symm.trans (star_star _))
    rw [a, if_neg hxne]
    have key : (ComplexEmbedding.conjugate u.embedding).comp (algebraMap F K) =
        ComplexEmbedding.conjugate (u.embedding.comp (algebraMap F K)) := rfl
    rcases emb_cases v u hu with b | b
    · rw [key, b, if_pos rfl, if_neg hne]
    · have cc : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate v.embedding) = v.embedding := star_star _
      rw [key, b, cc, if_neg hne, if_pos rfl, flip_flip]

end
end ArtinGaloisProofs.WeilDeligneProjectionFormula
end
