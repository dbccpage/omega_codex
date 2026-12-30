import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
set_option autoImplicit false
open scoped TensorProduct

namespace ArtinGaloisProofs.qrmod

section Gen
variable {S R Q : Type} [CommRing S] [CommRing R] [CommRing Q] [Algebra S R] [Algebra S Q]

lemma mul_left_eq_rTensor (a : R) (w : R ⊗[S] Q) :
    (a ⊗ₜ[S] (1 : Q)) * w = LinearMap.rTensor Q (LinearMap.mulLeft S a) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r q => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add u v hu hv => rw [mul_add, map_add, hu, hv]

lemma mul_right_eq_lTensor (b : Q) (w : R ⊗[S] Q) :
    ((1 : R) ⊗ₜ[S] b) * w = LinearMap.lTensor R (LinearMap.mulLeft S b) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r q => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add u v hu hv => rw [mul_add, map_add, hu, hv]

theorem reg_b (xR : R) (xQ : Q) (P : Submodule S Q)
    (hP : ∀ (r : R) (q : Q), q ∈ P → r ⊗ₜ[S] q ∈ Ideal.span {xR ⊗ₜ[S] (1 : Q)})
    (lam : Q →ₗ[S] Q ⧸ P) (hlam : ∀ q, lam (xQ * q) = P.mkQ q)
    (a w : R ⊗[S] Q) (h : ((1 : R) ⊗ₜ[S] xQ) * a = (xR ⊗ₜ[S] (1 : Q)) * w) :
    a ∈ Ideal.span {xR ⊗ₜ[S] (1 : Q)} := by
  have hc : lam.comp (LinearMap.mulLeft S xQ) = P.mkQ := by
    ext q; simp [hlam]
  have e1 : ∀ (g : Q →ₗ[S] Q ⧸ P) (v : R ⊗[S] Q), LinearMap.lTensor R g (LinearMap.rTensor Q
      (LinearMap.mulLeft S xR) v) = LinearMap.rTensor (Q ⧸ P) (LinearMap.mulLeft S xR) (LinearMap.lTensor R g v) := by
    intro g v
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    rfl
  obtain ⟨w', hw'⟩ := LinearMap.lTensor_surjective R (Submodule.mkQ_surjective P) (LinearMap.lTensor R lam w)
  have key : LinearMap.lTensor R P.mkQ (a - (xR ⊗ₜ[S] (1 : Q)) * w') = 0 := by
    have h1 : LinearMap.lTensor R lam (((1 : R) ⊗ₜ[S] xQ) * a) = LinearMap.lTensor R P.mkQ a := by
      rw [mul_right_eq_lTensor, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hc]
    have h2 : LinearMap.lTensor R lam ((xR ⊗ₜ[S] (1 : Q)) * w) =
        LinearMap.lTensor R P.mkQ ((xR ⊗ₜ[S] (1 : Q)) * w') := by
      rw [mul_left_eq_rTensor, mul_left_eq_rTensor, e1, e1, ← hw']
    rw [map_sub, ← h1, h, h2, sub_self]
  rw [← LinearMap.mem_ker, lTensor_mkQ] at key
  obtain ⟨v, hv⟩ := key
  have hmem : ∀ v : R ⊗[S] P, LinearMap.lTensor R P.subtype v ∈ Ideal.span {xR ⊗ₜ[S] (1 : Q)} := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul r q => exact hP r q q.2
    | add u v hu hv => rw [map_add]; exact Ideal.add_mem _ hu hv
  have := Ideal.add_mem _ (hmem v) (Ideal.mul_mem_right w' _ (Ideal.mem_span_singleton_self (xR ⊗ₜ[S] (1 : Q))))
  rwa [hv, sub_add_cancel] at this

end Gen

section Main
variable {S R Q : Type} [CommRing S] [CommRing R] [CommRing Q] [Algebra S R] [Algebra S Q]
  [Algebra (Polynomial S) R] [Algebra (Polynomial S) Q]

theorem inj_main (hCR : ∀ c : S, algebraMap (Polynomial S) R (Polynomial.C c) = algebraMap S R c)
    (hCQ : ∀ c : S, algebraMap (Polynomial S) Q (Polynomial.C c) = algebraMap S Q c)
    (ha : ∀ w : R ⊗[S] Q, (algebraMap (Polynomial S) R Polynomial.X ⊗ₜ[S] (1 : Q)) * w = 0 → w = 0)
    (hb : ∀ a w : R ⊗[S] Q, ((1 : R) ⊗ₜ[S] algebraMap (Polynomial S) Q Polynomial.X) * a =
        (algebraMap (Polynomial S) R Polynomial.X ⊗ₜ[S] (1 : Q)) * w →
        a ∈ Ideal.span {algebraMap (Polynomial S) R Polynomial.X ⊗ₜ[S] (1 : Q)})
    (t : R ⊗[Polynomial S] Q)
    (ht : (algebraMap (Polynomial S) R Polynomial.X ⊗ₜ[Polynomial S] (1 : Q)) * t = 0) : t = 0 := by
  classical
  set xR := algebraMap (Polynomial S) R Polynomial.X with hxR
  set xQ := algebraMap (Polynomial S) Q Polynomial.X with hxQ
  set x : R ⊗[S] Q := xR ⊗ₜ[S] (1 : Q) with hx
  set y : R ⊗[S] Q := (1 : R) ⊗ₜ[S] xQ with hy
  set J : Ideal (R ⊗[S] Q) := Ideal.span {x - y} with hJ
  let f : R →+ Q →+ R ⊗[Polynomial S] Q :=
    AddMonoidHom.mk' (fun r => (TensorProduct.mk (Polynomial S) R Q r).toAddMonoidHom)
      (fun r r' => by ext q; simp)
  have hf : ∀ (c : S) (r : R) (q : Q), f (c • r) q = f r (c • q) := by
    intro c r q
    simp only [f, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
    rw [Algebra.smul_def, ← hCR, ← Algebra.smul_def, Algebra.smul_def c q, ← hCQ, ← Algebra.smul_def,
      TensorProduct.smul_tmul]
  let h0 : R ⊗[S] Q →+ R ⊗[Polynomial S] Q := TensorProduct.liftAddHom f hf
  have h0_tmul : ∀ r q, h0 (r ⊗ₜ[S] q) = r ⊗ₜ[Polynomial S] q := fun r q =>
    TensorProduct.liftAddHom_tmul _ _ _ _
  have hpoly : ∀ a : Polynomial S, Ideal.Quotient.mk J (algebraMap (Polynomial S) R a ⊗ₜ[S] (1 : Q)) =
      Ideal.Quotient.mk J ((1 : R) ⊗ₜ[S] algebraMap (Polynomial S) Q a) := by
    intro a
    let φ₁ : Polynomial S →+* R ⊗[S] Q ⧸ J := (Ideal.Quotient.mk J).comp
      ((Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap (Polynomial S) R))
    let φ₂ : Polynomial S →+* R ⊗[S] Q ⧸ J := (Ideal.Quotient.mk J).comp
      ((Algebra.TensorProduct.includeRight : Q →ₐ[S] R ⊗[S] Q).toRingHom.comp (algebraMap (Polynomial S) Q))
    have hφ : φ₁ = φ₂ := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [φ₁, φ₂, RingHom.comp_apply, hCR, hCQ, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        congr 1
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul]
      · simp only [φ₁, φ₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
    have := congrArg (fun φ : Polynomial S →+* R ⊗[S] Q ⧸ J => φ a) hφ
    simpa [φ₁, φ₂] using this
  let f' : R →+ Q →+ (R ⊗[S] Q ⧸ J) :=
    AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun q => Ideal.Quotient.mk J (r ⊗ₜ[S] q))
      (fun q q' => by simp [TensorProduct.tmul_add])) (fun r r' => by ext q; simp [TensorProduct.add_tmul])
  have hf' : ∀ (a : Polynomial S) (r : R) (q : Q), f' (a • r) q = f' r (a • q) := by
    intro a r q
    simp only [f', AddMonoidHom.mk'_apply]
    have e1 : (a • r) ⊗ₜ[S] q = (algebraMap (Polynomial S) R a ⊗ₜ[S] (1 : Q)) * (r ⊗ₜ[S] q) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
    have e2 : r ⊗ₜ[S] (a • q) = ((1 : R) ⊗ₜ[S] algebraMap (Polynomial S) Q a) * (r ⊗ₜ[S] q) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
    rw [e1, e2, map_mul, map_mul, hpoly]
  let g0 : R ⊗[Polynomial S] Q →+ (R ⊗[S] Q ⧸ J) := TensorProduct.liftAddHom f' hf'
  have hg0h0 : ∀ w, g0 (h0 w) = Ideal.Quotient.mk J w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r q => rw [h0_tmul]; exact TensorProduct.liftAddHom_tmul _ _ _ _
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  have sR : ∀ r : R, r * xR = (Polynomial.X : Polynomial S) • r := fun r => by
    rw [mul_comm]; exact (Algebra.smul_def _ _).symm
  have sQ : ∀ q : Q, q * xQ = (Polynomial.X : Polynomial S) • q := fun q => by
    rw [mul_comm]; exact (Algebra.smul_def _ _).symm
  have h0J : ∀ b : R ⊗[S] Q, h0 (b * x) = h0 (b * y) := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul r q =>
      rw [hx, hy, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
        h0_tmul, h0_tmul, sR, sQ, TensorProduct.smul_tmul]
    | add u v hu hv => rw [add_mul, add_mul, map_add, map_add, hu, hv]
  have hsurj : ∀ t : R ⊗[Polynomial S] Q, ∃ w, h0 w = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul r q => exact ⟨r ⊗ₜ[S] q, h0_tmul r q⟩
    | add u v hu hv =>
      obtain ⟨a, ha1⟩ := hu
      obtain ⟨b, hb1⟩ := hv
      exact ⟨a + b, by rw [map_add, ha1, hb1]⟩
  obtain ⟨w, rfl⟩ := hsurj t
  have hxw : ∀ w : R ⊗[S] Q, h0 (x * w) = (xR ⊗ₜ[Polynomial S] (1 : Q)) * h0 w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r q =>
      rw [hx, Algebra.TensorProduct.tmul_mul_tmul, h0_tmul, h0_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
  have hJw : x * w ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg0h0, hxw, ht, map_zero]
  obtain ⟨a, ha'⟩ := Ideal.mem_span_singleton'.mp hJw
  have hya : y * a = x * (a - w) := by rw [mul_sub, ← ha']; ring
  obtain ⟨b, hb'⟩ := Ideal.mem_span_singleton'.mp (hb a (a - w) hya)
  have hw0 : w = b * (x - y) := by
    apply sub_eq_zero.mp
    apply ha
    rw [mul_sub, ← ha', ← hb']; ring
  rw [hw0, mul_sub, map_sub, h0J, sub_self]

theorem compl_noTors {M : Type} [CommRing M] (x : M) (hx : ∀ m : M, x * m = 0 → m = 0)
    (y : AdicCompletion (Ideal.span {x}) M) (h : algebraMap M (AdicCompletion (Ideal.span {x}) M) x * y = 0) : y = 0 := by
  rw [← Algebra.smul_def] at h
  apply AdicCompletion.ext
  intro n
  rw [AdicCompletion.val_zero_apply]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  have h1 : x • y.val (n + 1) = 0 := by
    have := congrArg (fun z : AdicCompletion (Ideal.span {x}) M => z.val (n + 1)) h
    simpa [AdicCompletion.val_smul_apply] using this
  rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul,
    Ideal.mul_top, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  have hm' : m = c * x ^ n := by
    apply sub_eq_zero.mp
    apply hx
    rw [mul_sub, ← hc]; ring
  rw [← y.prop (Nat.le_succ n), ← hm]
  simp only [AdicCompletion.transitionMap]
  change Submodule.Quotient.mk (p := (Ideal.span {x} ^ n • ⊤ : Submodule M M)) m = 0
  rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, hm']
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem compl_complete {M : Type} [CommRing M] (x : M) :
    IsAdicComplete (Ideal.span {algebraMap M (AdicCompletion (Ideal.span {x}) M) x})
      (AdicCompletion (Ideal.span {x}) M) := by
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {x}) (Submodule.fg_span_singleton x)
  rwa [Ideal.map_span, Set.image_singleton] at h

end Main
end ArtinGaloisProofs.qrmod
