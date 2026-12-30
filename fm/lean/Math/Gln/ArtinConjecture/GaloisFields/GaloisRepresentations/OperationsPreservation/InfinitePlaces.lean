import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
set_option autoImplicit false
open ArtinGalois.Par SymmetricPowerDeduction
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false

def ng (c : ℤ × ℂ) : ℤ × ℂ := (c.1, -star c.2)

theorem smallR_iff (P : RealParameter₄) : SmallR P ↔ IsSmallSymmetricParameter (l := WeilDeligneTheory.locR) P := Iff.rfl

theorem smallC_dual {P : ComplexParameter₅} (h : SmallC P) : SmallC (dualComplex P) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
    simpa using h.1 b hb
  · conv_rhs => rw [← h.2]
    simp [dualComplex, Multiset.map_map]

theorem smallC_tensor_of_re_zero {P Q : ComplexParameter₅} (h : SmallC P) (h0 : ∀ c ∈ Q, c.2.re = 0) : SmallC (tensorComplex P Q) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 hc
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
    simpa [h0 d hd] using h.1 b hb
  · conv_rhs => rw [tensorComplex, ← h.2]
    simp only [tensorComplex, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun d hd => ?_
    refine Prod.ext rfl ?_
    apply Complex.ext <;> simp [h0 d hd] <;> ring

theorem smallR_tensor_of_zero {P Q : RealParameter₄} (h : SmallR P) (h0 : ∀ c ∈ Q, c.2 = 0) : SmallR (tensorReal P Q) :=
  (smallR_iff _).2 (((smallR_iff P).1 h).tensor₉ h0)

theorem smallR_dual {P : RealParameter₄} (h : SmallR P) : SmallR (dualReal P) := (smallR_iff _).2 ((smallR_iff P).1 h).dual

theorem smallR_weilInductionComplexReal {P : ComplexParameter₅} (h : SmallC P) : SmallR (AutomorphicRepresentationsGL.weilInductionComplexReal P) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨b, hb, hd⟩ := Multiset.mem_bind.1 hc
    obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hd
    exact h.1 b hb
  · conv_rhs => rw [AutomorphicRepresentationsGL.weilInductionComplexReal, ← h.2]
    simp [AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]

theorem small_restrict_real_complex {P : RealParameter₄} (h : SmallR P) : SmallC (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨⟨a | a, u⟩, hb, hd⟩ := Multiset.mem_bind.1 hc
    · obtain rfl := Multiset.mem_singleton.1 hd
      simpa using h.1 _ hb
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simpa using h.1 _ hb
  · conv_rhs => rw [AutomorphicRepresentationsGL.restrictRealParameterToComplex, ← h.2]
    rw [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun b _ => ?_
    rcases b with ⟨a | a, u⟩ <;> simp [add_comm]

theorem smallC_sum {ι : Type} (s : Finset ι) (g : ι → ComplexParameter₅) (h : ∀ i ∈ s, SmallC (g i)) : SmallC (∑ i ∈ s, g i) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.1 ha
    exact (h i hi).1 a hm
  · rw [map_sum']
    exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem smallR_sum {ι : Type} (s : Finset ι) (g : ι → RealParameter₄) (h : ∀ i ∈ s, SmallR (g i)) : SmallR (∑ i ∈ s, g i) :=
  (smallR_iff _).2 (IsSmallSymmetricParameter.sum _ _ fun i hi => (smallR_iff _).1 (h i hi))

theorem smallC_orient {F K : Type} [Field F] [Field K] [Algebra F K] (v : NumberField.InfinitePlace F)
    (w : NumberField.InfinitePlace K) {P : ComplexParameter₅} (h : SmallC P) : SmallC (ArtinGalois.Aut.orient v w P) := by
  unfold ArtinGalois.Aut.orient
  split_ifs
  · exact h
  · refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
      exact h.1 b hb
    · conv_rhs => rw [← h.2]
      simp [Multiset.map_map]

def mu (a b : ℤ × ℂ) : ℤ × ℂ := (a.1 * b.1, a.2 + b.2)

def pw (a : ℤ × ℂ) (n : ℕ) : ℤ × ℂ := (a.1 ^ n, n * a.2)

theorem det_real_cons (c : RI × ℝ) (P : RealParameter₄) : detReal (c ::ₘ P) = mu (detReal {c}) (detReal P) := by
  simp [detReal, mu]

theorem det_real_add (P Q : RealParameter₄) : detReal (P + Q) = mu (detReal P) (detReal Q) := by
  simp [detReal, mu]

theorem det_complex_add (P Q : ComplexParameter₅) : detComplex (P + Q) = detComplex P + detComplex Q := Multiset.sum_add _ _

theorem sum_dim_real_cons (c : RI × ℝ) (P : RealParameter₄) :
    ((c ::ₘ P).map fun c => RI.dim c.1).sum = RI.dim c.1 + (P.map fun c => RI.dim c.1).sum := by simp

theorem det_dual_real (P : RealParameter₄) : detReal (dualReal P) = ((detReal P).1, -(detReal P).2) := by
  induction P using Multiset.induction_on with
  | empty => simp [dualReal, detReal, Loc.dualP]
  | cons c P ih =>
    have e : dualReal (c ::ₘ P) = ((RI.dual c.1, -c.2) : RI × ℝ) ::ₘ dualReal P := Multiset.map_cons _ _ _
    rw [e, det_real_cons, ih, det_real_cons c]
    rcases c with ⟨a | a, u⟩ <;> simp [detReal, mu, RI.dual] <;> ring

theorem det_dual_complex (P : ComplexParameter₅) : detComplex (dualComplex P) = -detComplex P := by
  induction P using Multiset.induction_on with
  | empty => simp [dualComplex, detComplex]
  | cons c P ih =>
    rw [show dualComplex (c ::ₘ P) = (-c.1, -c.2) ::ₘ dualComplex P from Multiset.map_cons _ _ _]
    simp only [detComplex, Multiset.sum_cons] at *
    rw [ih]
    simp [Prod.ext_iff]
    constructor <;> ring

theorem sign_sq (n : ℕ) : ((-1 : ℤ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp

theorem det_real_induced_parameter (k : ℕ) (t u : ℝ) :
    detReal ((RI.D k t).map fun c => (c, u)) = ((-1 : ℤ) ^ (k + 1), 2 * ((u : ℂ) + t * Complex.I)) := by
  unfold RI.D
  split_ifs with h
  · simp [detReal]
  · obtain rfl : k = 0 := by omega
    simp [detReal]
    ring

theorem detR_tensor_singleton (c d : RI × ℝ) : detReal ((RI.realWeilTensorDecomposition c.1 d.1).map fun e => (e, c.2 + d.2)) =
    mu (pw (detReal {c}) (RI.dim d.1)) (pw (detReal {d}) (RI.dim c.1)) := by
  rcases c with ⟨a | a, u⟩ <;> rcases d with ⟨b | b, v⟩
  · rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩
    cases a <;> cases b <;> simp [RI.realWeilTensorDecomposition, RI.dim, detReal, mu, pw] <;> ring
  · rcases a with ⟨a, s⟩
    cases a <;> simp [RI.realWeilTensorDecomposition, RI.dim, detReal, mu, pw] <;> ring
  · rcases b with ⟨b, s⟩
    cases b <;> simp [RI.realWeilTensorDecomposition, RI.dim, detReal, mu, pw] <;> ring
  · simp only [RI.realWeilTensorDecomposition, Multiset.map_add, det_real_add, det_real_induced_parameter]
    simp only [RI.dim, detReal, mu, pw, Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_singleton,
      Sum.elim_inr, sign_sq]
    refine Prod.ext ?_ ?_
    · simp only [← pow_add, mul_one]
      apply Even.neg_one_pow
      have : Even ((a.1 : ℕ) + (b.1 : ℕ) + (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs) := by
        rcases le_total (a.1 : ℕ) (b.1 : ℕ) with h | h
        · rw [show (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs = (b.1 : ℕ) - a.1 by omega]
          exact ⟨b.1, by omega⟩
        · rw [show (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs = (a.1 : ℕ) - b.1 by omega]
          exact ⟨a.1, by omega⟩
      obtain ⟨j, hj⟩ := this
      exact ⟨j + 1, by omega⟩
    · push_cast
      ring

theorem detR_real_tensor_parameter (P Q : RealParameter₄) : detReal (tensorReal P Q) =
    mu (pw (detReal P) (Q.map fun c => RI.dim c.1).sum) (pw (detReal Q) (P.map fun c => RI.dim c.1).sum) := by
  induction P using Multiset.induction_on with
  | empty => simp [tensorReal, Loc.tenP, detReal, mu, pw]
  | cons c P ih =>
    have hc : detReal (Q.bind fun d => (RI.realWeilTensorDecomposition c.1 d.1).map fun e => (e, c.2 + d.2)) =
        mu (pw (detReal {c}) (Q.map fun c => RI.dim c.1).sum) (pw (detReal Q) (RI.dim c.1)) := by
      clear ih
      induction Q using Multiset.induction_on with
      | empty => simp [detReal, mu, pw]
      | cons d Q ih =>
        rw [Multiset.cons_bind, det_real_add, ih, detR_tensor_singleton, det_real_cons d, sum_dim_real_cons]
        simp only [mu, pw, pow_add, mul_pow, Nat.cast_add]
        refine Prod.ext ?_ ?_ <;> ring
    rw [show tensorReal (c ::ₘ P) Q = (Q.bind fun d => (RI.realWeilTensorDecomposition c.1 d.1).map fun e => (e, c.2 + d.2)) + tensorReal P Q from
      Multiset.cons_bind _ _ _, det_real_add, hc, ih, det_real_cons c, sum_dim_real_cons]
    simp only [mu, pw, pow_add, mul_pow, Nat.cast_add]
    refine Prod.ext ?_ ?_ <;> ring

theorem detC_complex_tensor_parameter (P Q : ComplexParameter₅) : detComplex (tensorComplex P Q) = Q.card • detComplex P + P.card • detComplex Q := by
  induction P using Multiset.induction_on with
  | empty => simp [tensorComplex, detComplex]
  | cons c P ih =>
    rw [show tensorComplex (c ::ₘ P) Q = (Q.map fun d => (c.1 + d.1, c.2 + d.2)) + tensorComplex P Q from Multiset.cons_bind _ _ _,
      det_complex_add, ih, show detComplex (c ::ₘ P) = c + detComplex P from Multiset.sum_cons _ _, Multiset.card_cons]
    have : detComplex (Q.map fun d => (c.1 + d.1, c.2 + d.2)) = Q.card • c + detComplex Q := by
      rw [detComplex, show (fun d : ℤ × ℂ => (c.1 + d.1, c.2 + d.2)) = fun d => c + d from rfl, Multiset.sum_map_add,
        Multiset.map_const', Multiset.sum_replicate, Multiset.map_id']
      rfl
    rw [this]
    module

theorem det_restrict_real_complex (P : RealParameter₄) : detComplex (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) = (0, (detReal P).2) := by
  induction P using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, detComplex, detReal]; rfl
  | cons c P ih =>
    rw [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.cons_bind, det_complex_add]
    rw [AutomorphicRepresentationsGL.restrictRealParameterToComplex] at ih
    rw [ih, det_real_cons c]
    rcases c with ⟨a | a, u⟩ <;> simp [detComplex, detReal, mu, Prod.ext_iff]
    ring

theorem det_complex_orient_congr {F K : Type} [Field F] [Field K] [Algebra F K] (v : NumberField.InfinitePlace F)
    (w : NumberField.InfinitePlace K) {P Q : ComplexParameter₅} (h : detComplex P = detComplex Q) :
    detComplex (ArtinGalois.Aut.orient v w P) = detComplex (ArtinGalois.Aut.orient v w Q) := by
  unfold ArtinGalois.Aut.orient
  split_ifs
  · exact h
  · have key : ∀ R : ComplexParameter₅, detComplex (R.map fun a => (-a.1, a.2)) = (-(detComplex R).1, (detComplex R).2) := by
      intro R
      induction R using Multiset.induction_on with
      | empty => simp [detComplex]; rfl
      | cons c R ih =>
        rw [Multiset.map_cons]
        simp only [detComplex, Multiset.sum_cons] at *
        rw [ih]
        simp [Prod.ext_iff]
        ring
    rw [key, key, h]

end ArtinGaloisProofs.SmallnessUnderOperations
