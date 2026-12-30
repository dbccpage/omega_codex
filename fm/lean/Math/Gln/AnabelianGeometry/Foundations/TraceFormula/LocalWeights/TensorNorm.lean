import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.Idempotent
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.CharacterExtension
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

variable {p : ℕ} [Fact p.Prime] {ka R k : Type} [Field ka] [Fintype ka] [CommRing R] [Algebra (ZMod p) R] [CommRing k] [Algebra (ZMod p) k]

def TensorMapOverZMod (p : ℕ) (R : Type) {A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra (ZMod p) R] [Algebra (ZMod p) A] [Algebra (ZMod p) B] (φ : A →+* B) :
    A ⊗[ZMod p] R →ₐ[ZMod p] B ⊗[ZMod p] R :=
  Algebra.TensorProduct.map ⟨φ, fun c => RingHom.congr_fun (RingHom.ext_zmod (φ.comp (algebraMap _ A)) (algebraMap _ B)) c⟩ (AlgHom.id _ R)

theorem tensorMapOverZMod_tmul {A : Type} [CommRing A] [Algebra (ZMod p) A] (φ : A →+* k) (a : A) (b : R) : TensorMapOverZMod p R φ (a ⊗ₜ b) = φ a ⊗ₜ b := rfl

variable (p) in
def TensorAgreementIdempotent (j : ka →+* k) (ρ : ka →+* R) : k ⊗[ZMod p] R :=
  AgreementIdempotent (Algebra.TensorProduct.includeLeftRingHom.comp j) ((Algebra.TensorProduct.includeRight (R := ZMod p)).toRingHom.comp ρ)

theorem tensorAgreementIdempotent_eq (j : ka →+* k) (ρ : ka →+* R) : TensorAgreementIdempotent p j ρ = -∑ c : kaˣ, j c ⊗ₜ ρ ((c⁻¹ : kaˣ) : ka) := by
  simp [TensorAgreementIdempotent, AgreementIdempotent, -Units.val_inv_eq_inv_val, -map_units_inv]

theorem tensorAgreementIdempotent_mul_sum_mem_baseChange (j : ka →+* k) (ρ : ka →+* R) (J : Ideal R) {r : ℕ} (x : Fin r → k) {b : Fin r → R} (hb : ∀ u, b u ∈ J) :
    TensorAgreementIdempotent p j ρ * ∑ u, x u ⊗ₜ[ZMod p] b u ∈ (J.restrictScalars (ZMod p)).baseChange k := by
  rw [tensorAgreementIdempotent_eq, neg_mul, Finset.sum_mul_sum]
  refine neg_mem (sum_mem fun c _ => sum_mem fun u _ => ?_)
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem _ (J.mul_mem_left _ (hb u))

theorem exists_mvPolynomial_eq_zero_iff_prod_aeval_tmul_eq [Algebra (ZMod p) ka] [Finite R] (j : ka →+* k) (ρ : ka →+* R) {r s : ℕ} (b : Fin r → R) (ε : Fin s → R) (E : (ZMod p)[X]) :
    ∃ (m : ℕ) (fs : Fin m → MvPolynomial (Fin r ⊕ Fin s) ka), ∀ (x : Fin r → k) (z : Fin s → k),
      (∀ i, MvPolynomial.eval (Sum.elim x z) (MvPolynomial.map j (fs i)) = 0) ↔
        ∏ v, aeval (z v ⊗ₜ[ZMod p] ε v) E = 1 + TensorAgreementIdempotent p j ρ * ∑ u, x u ⊗ₜ[ZMod p] b u := by
  let β := Module.finBasis (ZMod p) R
  let Pl := MvPolynomial (Fin r ⊕ Fin s) ka
  let U : Pl ⊗[ZMod p] R := ∏ v, aeval ((MvPolynomial.X (Sum.inr v) : Pl) ⊗ₜ[ZMod p] ε v) E -
    (1 + TensorAgreementIdempotent p MvPolynomial.C ρ * ∑ u, (MvPolynomial.X (Sum.inl u) : Pl) ⊗ₜ[ZMod p] b u)
  refine ⟨_, fun i => (Algebra.TensorProduct.basis Pl β).repr U i, fun x z => ?_⟩
  let φ : Pl →+* k := MvPolynomial.eval₂Hom j (Sum.elim x z)
  have h1 : ∀ (W : Pl ⊗[ZMod p] R) i, (Algebra.TensorProduct.basis k β).repr (TensorMapOverZMod p R φ W) i = φ ((Algebra.TensorProduct.basis Pl β).repr W i) := fun W i => by
    induction W with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
    | tmul a b =>
      simp only [tensorMapOverZMod_tmul, Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul]
      congr 1
      exact RingHom.congr_fun (RingHom.ext_zmod (algebraMap _ k) (φ.comp (algebraMap _ Pl))) _
  have h2 : TensorMapOverZMod p R φ U = ∏ v, aeval (z v ⊗ₜ[ZMod p] ε v) E - (1 + TensorAgreementIdempotent p j ρ * ∑ u, x u ⊗ₜ[ZMod p] b u) := by
    simp only [U, tensorAgreementIdempotent_eq, map_sub, map_add, map_mul, map_one, map_prod, map_sum, map_neg, ← aeval_algHom_apply, tensorMapOverZMod_tmul]
    simp only [φ, Pl, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
  rw [← sub_eq_zero, ← h2, ← (Algebra.TensorProduct.basis k β).repr.map_eq_zero_iff, Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [h1, MvPolynomial.eval_map]; rfl

variable [CharP k p]

theorem iterate_tensor_frobenius_tmul (i : ℕ) (a : k) (b : R) : (TensorMapOverZMod p R (frobenius k p)).toRingHom^[i] (a ⊗ₜ b) = (a ^ p ^ i) ⊗ₜ b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; rfl

theorem iterate_tensorFrobenius_sum_tmul (i : ℕ) {r : ℕ} (x : Fin r → k) (b : Fin r → R) :
    (TensorMapOverZMod p R (frobenius k p)).toRingHom^[i] (∑ u, x u ⊗ₜ[ZMod p] b u) = ∑ u, (x u ^ p ^ i) ⊗ₜ[ZMod p] b u := by
  rw [← RingHom.coe_pow, map_sum]; simp only [RingHom.coe_pow, iterate_tensor_frobenius_tmul]

theorem iterate_tensorFrobenius_prod_aeval_tmul (i : ℕ) {r : ℕ} (x : Fin r → k) (b : Fin r → R) (E : (ZMod p)[X]) :
    (TensorMapOverZMod p R (frobenius k p)).toRingHom^[i] (∏ u, aeval (x u ⊗ₜ[ZMod p] b u) E) = ∏ u, aeval ((x u ^ p ^ i) ⊗ₜ[ZMod p] b u) E := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    change TensorMapOverZMod p R (frobenius k p) _ = _
    simp only [map_prod, ← aeval_algHom_apply, tensorMapOverZMod_tmul, frobenius_def, pow_succ, pow_mul]

theorem tensorMapOverZMod_frobenius_includeLeft (j : ka →+* k) (c : ka) : (TensorMapOverZMod p R (frobenius k p)).toRingHom (Algebra.TensorProduct.includeLeftRingHom.comp j c) =
    Algebra.TensorProduct.includeLeftRingHom.comp j (c ^ p) := by
  change (j c ^ p) ⊗ₜ 1 = j (c ^ p) ⊗ₜ 1
  rw [map_pow]

theorem tensorMapOverZMod_frobenius_one_tmul (c : R) : (TensorMapOverZMod p R (frobenius k p)).toRingHom (1 ⊗ₜ c) = 1 ⊗ₜ c := by
  simpa using iterate_tensor_frobenius_tmul (p := p) 1 (1 : k) c

theorem prod_aeval_pow_tmul_eq_one_add_idempotent_mul {f n : ℕ} (hq : Fintype.card ka = p ^ f) (j : ka →+* k) (ρ : ka →+* R) {r s : ℕ} {b : Fin r → R} {ε : Fin s → R} {E : (ZMod p)[X]}
    {x : Fin r → k} {z : Fin s → k} (hx : ∀ u, x u ^ p ^ (f * n) = x u)
    (h : ∏ v, aeval (z v ⊗ₜ[ZMod p] ε v) E = 1 + TensorAgreementIdempotent p j ρ * ∑ u, x u ⊗ₜ[ZMod p] b u) :
    ∏ v, aeval ((z v ^ p ^ (f * n)) ⊗ₜ[ZMod p] ε v) E = 1 + TensorAgreementIdempotent p j ρ * ∑ u, x u ⊗ₜ[ZMod p] b u := by
  rw [← iterate_tensorFrobenius_prod_aeval_tmul, h, iterate_map_add, iterate_map_one, iterate_map_mul, iterate_tensorFrobenius_sum_tmul, TensorAgreementIdempotent,
    iterate_frobenius_agreementIdempotent hq _ _ _ (tensorMapOverZMod_frobenius_includeLeft j) fun c => tensorMapOverZMod_frobenius_one_tmul (ρ c)]
  simp only [hx]

theorem prod_prod_aeval_pow_tmul_eq_one_tmul [CharP ka p] [Algebra ka R] {kb : Type} [Field kb] [Algebra ka kb] {f n : ℕ} (hq : Fintype.card ka = p ^ f) (hf : 1 ≤ f) (ι : kb →+* k)
    (s : kb →ₐ[ka] kb) (hs : ∀ c, s c = c ^ p ^ f) {r m : ℕ} {b : Fin r → R} {ε : Fin m → R} {E : (ZMod p)[X]} {a : Fin r → kb} {z : Fin m → k} {γ : R}
    (hγ : nm (Algebra.TensorProduct.map s (AlgHom.id ka R)) n (1 + ∑ u, a u ⊗ₜ[ka] b u) = 1 ⊗ₜ γ)
    (h : ∏ v, aeval (z v ⊗ₜ[ZMod p] ε v) E = 1 + TensorAgreementIdempotent p (ι.comp (algebraMap ka kb)) (algebraMap ka R) * ∑ u, ι (a u) ⊗ₜ[ZMod p] b u) :
    ∏ v, ∏ i ∈ Finset.range (f * n), aeval ((z v ^ p ^ i) ⊗ₜ[ZMod p] ε v) E = 1 ⊗ₜ γ := by
  rw [Finset.prod_comm]
  simp only [← iterate_tensorFrobenius_prod_aeval_tmul, h]
  refine prod_iterate_one_add_agreementIdempotent_mul_eq hq hf _ _ _ (tensorMapOverZMod_frobenius_includeLeft _) (fun c => tensorMapOverZMod_frobenius_one_tmul _) n _ _ (tensorMapOverZMod_frobenius_one_tmul γ) ?_
  let I : Ideal (k ⊗[ZMod p] R) := LinearMap.ker (LinearMap.mulLeft _ (TensorAgreementIdempotent p (ι.comp (algebraMap ka kb)) (algebraMap ka R)))
  have hI : ∀ y y', Ideal.Quotient.mk I y = Ideal.Quotient.mk I y' ↔ TensorAgreementIdempotent p (ι.comp (algebraMap ka kb)) (algebraMap ka R) * y =
      TensorAgreementIdempotent p (ι.comp (algebraMap ka kb)) (algebraMap ka R) * y' := fun y y' => by
    rw [Ideal.Quotient.eq, LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_sub, sub_eq_zero]
  obtain ⟨ψ, hψ⟩ := exists_tensorProduct_ringHom_tmul_eq_mul (F := ka) ((Ideal.Quotient.mk I).comp (Algebra.TensorProduct.includeLeftRingHom.comp ι))
    ((Ideal.Quotient.mk I).comp (Algebra.TensorProduct.includeRight (R := ZMod p)).toRingHom) (fun _ _ => mul_comm _ _) fun c => (hI _ _).2 (agreementIdempotent_mul_left_eq_mul_right _ _ c)
  have hψ' : ∀ c y, ψ (c ⊗ₜ y) = Ideal.Quotient.mk I (ι c ⊗ₜ y) := fun c y => by
    rw [hψ, RingHom.comp_apply, RingHom.comp_apply (Ideal.Quotient.mk I), ← map_mul]; simp
  refine (hI _ _).1 ?_
  rw [← map_one ι, ← hψ', ← hγ, nm_eq_prod_range_iterate, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [iterate_tensorFrobenius_sum_tmul, iterate_map_add, iterate_map_one, ← AlgHom.coe_pow, map_add, map_add, map_one, map_one, map_sum, map_sum, map_sum]
  simp only [AlgHom.coe_pow, iterate_tensorProduct_map_tmul_eq_pow_tmul s _ hs, hψ', map_pow, pow_mul]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
