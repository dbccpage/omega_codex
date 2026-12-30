import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LocalIdealMembership
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
namespace ArtinSoluble.L.Rep.BoundaryRingDescent
open Matrix Polynomial IntermediateField
variable {F k k' R ν G : Type} [Field F] [Field k] [Field k'] [CommRing R] [Fintype ν] [DecidableEq ν] [Group G]

theorem amalgam (f : F →+* k) (g : F →+* k') : ∃ (Ω : Type) (_ : Field Ω) (u : k →+* Ω) (v : k' →+* Ω), ∀ a, u (f a) = v (g a) := by
  algebraize [f, g]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct F k k')
  exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom,
    fun a => congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.includeRight.commutes a).symm⟩

theorem mem_range [CharZero k] (f : F →+* k) {a : k} (h : ∀ (Ω : Type) [Field Ω] (u v : k →+* Ω), u.comp f = v.comp f → u a = v a) :
    ∃ b, f b = a := by
  algebraize [f]
  have := f.charZero
  have : IsPurelyInseparable F F⟮a⟯ := (isPurelyInseparable_iff_subsingleton_emb _ _).2 ⟨fun e e' => by
    obtain ⟨Ω, _, u, v, h1⟩ := amalgam (algebraMap F⟮a⟯ k) e.toRingHom
    obtain ⟨Ω', _, u', v', h2⟩ := amalgam (algebraMap F⟮a⟯ k) (v.comp e'.toRingHom)
    have key (z : F⟮a⟯) : v' (u (algebraMap _ _ z)) = u' (algebraMap _ _ z) ↔ e z = e' z := by
      rw [h1, h2]; exact (v'.comp v).injective.eq_iff
    refine adjoin_algHom_ext _ ?_
    rintro _ rfl
    exact (key _).1 (h Ω' (v'.comp u) u' (RingHom.ext fun b => (key (algebraMap F _ b)).2 (by simp)))⟩
  exact (IsPurelyInseparable.surjective_algebraMap_of_isSeparable F F⟮a⟯ (AdjoinSimple.gen F a)).imp fun _ => congrArg Subtype.val

theorem exists_residue (x : R →+* k) : ∃ (F : Type) (_ : Field F) (y : R →+* F), (∀ z, ∃ a b, y b ≠ 0 ∧ z * y b = y a) ∧
    ∀ (k' : Type) [Field k'] (x' : R →+* k'), RingHom.ker x' = RingHom.ker x → ∃ f : F →+* k', f.comp y = x' := by
  have := RingHom.ker_isPrime x
  refine ⟨(RingHom.ker x).ResidueField, inferInstance, algebraMap _ _, fun z => ?_, fun k' _ x' e =>
    have u : (RingHom.ker x).primeCompl ≤ (IsUnit.submonoid k').comap x' := fun a ha => Ne.isUnit fun h => ha (e.le h)
    ⟨Ideal.ResidueField.lift _ x' e.ge u, RingHom.ext (Ideal.ResidueField.lift_algebraMap _ x' e.ge u)⟩⟩
  obtain ⟨⟨⟨a⟩, ⟨b⟩, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ RingHom.ker x)) z
  exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := R ⧸ RingHom.ker x) hb, e⟩

theorem simple_of_line {M : Matrix ν ν R} {ℓ} (h : IsLineMat 1 M ℓ 0 0) :
    M.charpolyRev.eval 1 = 0 ∧ IsUnit (M.charpolyRev.derivative.eval 1) := by
  obtain ⟨e, h1, h2⟩ := h.exists_fixed
  let P := (vecMulVec e ℓ).map (C (R := R))
  have a : M.map C * P = P := by rw [← Matrix.map_mul, mul_vecMulVec, h2]
  have b : P * P = P := by rw [← Matrix.map_mul, vecMulVec_mul_vecMulVec, h1, one_smul]
  let N := 1 - (X : R[X]) • M.map C + (X - 2 : R[X]) • P
  have c : (1 + (X - 2 : R[X]) • P).det = X - 1 := by
    rw [show (X - 2 : R[X]) • P = vecMulVec ((X - 2 : R[X]) • (C ∘ e)) (C ∘ ℓ) by ext : 1; simp [P, vecMulVec_apply, mul_assoc],
      vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, ← RingHom.map_dotProduct, h1]
    simp; ring
  have d : M.charpolyRev = N.det * (X - 1) := by
    rw [← c, ← det_mul, charpolyRev]; congr 1
    simp only [N, mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, a, b, one_mul, mul_one]; module
  have u : IsUnit (evalRingHom 1 N.det) := by
    rw [RingHom.map_det, ← isUnit_iff_isUnit_det]
    convert (h.isUnit h1).neg using 1
    ext i j; simp [N, P, one_apply, apply_ite (eval (1 : R))]; ring
  simpa [d] using u

theorem line_iff {ρ : Det G ν R} {y : R →+* k} (hy : Function.Injective y) {r} (h : ρ.map y = .of r) (g) :
    (∃ ℓ, IsLineMat 1 (r g) ℓ 0 0) ↔ (ρ.poly g).eval 1 = 0 ∧ (ρ.poly g).derivative.eval 1 ≠ 0 := by
  refine Iff.trans ⟨fun ⟨_, h⟩ => simple_of_line h, fun h => Fix.line_of_simple h.1 h.2⟩ ?_
  rw [← Det.of_poly, ← h]
  simp [map_eq_zero_iff y hy]

end ArtinSoluble.L.Rep.BoundaryRingDescent
