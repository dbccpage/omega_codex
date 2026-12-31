import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArtinGaloisProofs.F8_zero

theorem exists_tensorEquiv {R R' T S S' : Type} [CommRing R] [CommRing R'] [CommRing T] [CommRing S] [CommRing S']
    [Algebra R T] [Algebra R S] [Algebra R' T] [Algebra R' S'] (e : R ≃+* R') (eS : S ≃+* S')
    (hT : ∀ r, algebraMap R' T (e r) = algebraMap R T r) (hS : ∀ r, algebraMap R' S' (e r) = eS (algebraMap R S r)) :
    ∃ E : T ⊗[R] S ≃+* T ⊗[R'] S', ∀ t s, E (t ⊗ₜ s) = t ⊗ₜ eS s := by
  let f1 : T →ₐ[R] T ⊗[R'] S' :=
    { (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R'] S') with
      commutes' := fun r => by
        rfl }
  let g1 : S →ₐ[R] T ⊗[R'] S' :=
    { ((Algebra.TensorProduct.includeRight (R := R') (A := T)).toRingHom.comp eS.toRingHom) with
      commutes' := fun r => by
        show (1 : T) ⊗ₜ[R'] (eS (algebraMap R S r)) = (algebraMap R T r) ⊗ₜ[R'] (1 : S')
        rw [← hS r, ← hT r, ← Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply'] }
  let f2 : T →ₐ[R'] T ⊗[R] S :=
    { (Algebra.TensorProduct.includeLeftRingHom : T →+* T ⊗[R] S) with
      commutes' := fun r => by
        rfl }
  let g2 : S' →ₐ[R'] T ⊗[R] S :=
    { ((Algebra.TensorProduct.includeRight (R := R) (A := T)).toRingHom.comp eS.symm.toRingHom) with
      commutes' := fun r => by
        show (1 : T) ⊗ₜ[R] (eS.symm (algebraMap R' S' r)) = (algebraMap R' T r) ⊗ₜ[R] (1 : S)
        rw [← e.apply_symm_apply r, hS, hT, eS.symm_apply_apply, ← Algebra.TensorProduct.algebraMap_apply,
          ← Algebra.TensorProduct.algebraMap_apply'] }
  let F := Algebra.TensorProduct.lift f1 g1 fun _ _ => .all _ _
  let F' := Algebra.TensorProduct.lift f2 g2 fun _ _ => .all _ _
  have hF : ∀ t s, F (t ⊗ₜ s) = t ⊗ₜ eS s := fun t s => by
    simp [F, f1, g1, Algebra.TensorProduct.tmul_mul_tmul]
  have hF' : ∀ t s, F' (t ⊗ₜ s) = t ⊗ₜ eS.symm s := fun t s => by
    simp [F', f2, g2, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨RingEquiv.ofBijective F.toRingHom (Function.bijective_iff_has_inverse.2 ⟨F', fun x => ?_, fun x => ?_⟩), hF⟩
  · show F' (F x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t s => simp [hF, hF']
    | add a b ha hb => simp [ha, hb]
  · show F (F' x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t s => simp [hF, hF']
    | add a b ha hb => simp [ha, hb]

set_option synthInstance.maxHeartbeats 100000 in
theorem exists_lift {S T K : Type} [CommRing S] [CommRing T] [Field K] [IsAlgClosed K] [Algebra S T]
    [Module.Finite S T] (hinj : Function.Injective (algebraMap S T)) (f : S →+* K) :
    ∃ x : T →+* K, x.comp (algebraMap S T) = f := by
  have : Algebra.IsIntegral S T := Algebra.IsIntegral.of_finite S T
  let P := RingHom.ker f
  have hP : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := T) P ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have : IsDomain (T ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
  letI : Algebra (S ⧸ P) K := (RingHom.kerLift f).toAlgebra
  have : FaithfulSMul (S ⧸ P) (T ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab => by
    induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b =>
        refine Ideal.Quotient.eq.2 ?_
        have hab' : Ideal.Quotient.mk Q (algebraMap S T a) = Ideal.Quotient.mk Q (algebraMap S T b) := hab
        rw [Ideal.Quotient.eq, ← map_sub] at hab'
        rw [show P = Q.comap (algebraMap S T) from hQP.symm]
        exact hab'
  have : FaithfulSMul (S ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : Algebra.IsIntegral (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.tower_top S
  have : Algebra.IsAlgebraic (S ⧸ P) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (S ⧸ P) (T ⧸ Q) :=
    FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := T ⧸ Q)
  have : Module.IsTorsionFree (S ⧸ P) K := FaithfulSMul.to_isTorsionFree (R := S ⧸ P) (A := K)
  let ψ : T ⧸ Q →ₐ[S ⧸ P] K := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun s => ψ.commutes (Ideal.Quotient.mk P s)⟩

theorem exists_mul_eq {S T : Type} [CommRing S] [CommRing T] [IsDomain T] (ι : S →+* T) (hf : ι.Finite) (a : T)
    (ha : a ≠ 0) : ∃ s : S, ι s ≠ 0 ∧ ∃ b, a * b = ι s := by
  letI := ι.toAlgebra
  have : Module.Finite S T := hf
  have : Algebra.IsIntegral S T := Algebra.IsIntegral.of_finite S T
  obtain ⟨Pl, hP1, hP2⟩ : ∃ q : Polynomial S, (Polynomial.aeval a q = 0) ∧ ι (q.coeff 0) ≠ 0 := by
    obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := S) a
    by_contra hcon
    push_neg at hcon
    have key : ∀ n, ∀ q : Polynomial S, q.natDegree ≤ n → Polynomial.aeval a q = 0 → ι q.leadingCoeff = 0 := by
      intro n
      induction n with
      | zero =>
        intro q hn hq
        have := hcon q hq
        rwa [Polynomial.leadingCoeff, Nat.le_zero.1 hn]
      | succ n ih =>
        intro q hn hq
        by_cases h0 : q.natDegree ≤ n
        · exact ih q h0 hq
        have e1 := Polynomial.X_mul_divX_add q
        have h2 : Polynomial.aeval a q.divX = 0 := by
          have h3 := congrArg (Polynomial.aeval a) e1
          rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hq] at h3
          have h4 : algebraMap S T (q.coeff 0) = 0 := hcon q hq
          rw [h4, add_zero] at h3
          exact (mul_eq_zero.1 h3).resolve_left ha
        have h5 := ih q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) h2
        have h6 : q.divX.leadingCoeff = q.leadingCoeff := by
          simp only [Polynomial.leadingCoeff, Polynomial.natDegree_divX_eq_natDegree_tsub_one, Polynomial.coeff_divX]
          congr 1
          omega
        rwa [h6] at h5
    have := key _ q le_rfl hq0
    rw [hq.leadingCoeff, map_one] at this
    exact one_ne_zero this
  refine ⟨Pl.coeff 0, hP2, -Polynomial.aeval a Pl.divX, ?_⟩
  have h3 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add Pl)
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hP1] at h3
  show a * _ = algebraMap S T (Pl.coeff 0)
  linear_combination -h3

theorem existsUnique_lift {R T S L : Type} [CommRing R] [CommRing T] [CommRing S] [CommRing L] [Algebra R T]
    [Algebra R S] (α : T →+* L) (β : S →+* L) (h : α.comp (algebraMap R T) = β.comp (algebraMap R S)) :
    ∃! X : T ⊗[R] S →+* L, X.comp Algebra.TensorProduct.includeLeftRingHom = α ∧
      X.comp (Algebra.TensorProduct.includeRight (R := R) (A := T)).toRingHom = β := by
  let a : Algebra R L := (α.comp (algebraMap R T)).toAlgebra
  let f1 : T →ₐ[R] L := { α with commutes' := fun _ => rfl }
  let g1 : S →ₐ[R] L := { β with commutes' := fun r => (RingHom.congr_fun h r).symm }
  let X := Algebra.TensorProduct.lift f1 g1 fun _ _ => Commute.all _ _
  have hX : ∀ t s, X (t ⊗ₜ s) = α t * β s := fun t s => Algebra.TensorProduct.lift_tmul _ _ _ t s
  refine ⟨X.toRingHom, ⟨RingHom.ext fun t => (hX t 1).trans (by rw [map_one, mul_one]),
    RingHom.ext fun s => (hX 1 s).trans (by rw [map_one, one_mul])⟩, fun Y ⟨hY1, hY2⟩ => RingHom.ext fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul t s =>
    have h1 : t ⊗ₜ[R] s = (t ⊗ₜ[R] (1 : S)) * ((1 : T) ⊗ₜ[R] s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    refine Eq.trans ?_ (hX t s).symm
    rw [h1, map_mul, ← RingHom.congr_fun hY1 t, ← RingHom.congr_fun hY2 s]
    rfl

end ArtinGaloisProofs.F8_zero
