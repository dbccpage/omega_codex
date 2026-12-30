import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Polynomial
namespace PadicSections.G.EquivariantMatrixRingMap
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels
theorem ker_eq_range {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Module.End K V) (n : ℕ)
    (P0 Φ : K[X]) (hA : aeval A (Φ * (X ^ n - 1)) = 0) (hΦ : Φ ∣ P0) (hc : IsCoprime P0 (X ^ n - 1)) :
    LinearMap.ker (aeval A P0) = LinearMap.range (A ^ n - 1) := by
  have hXn : aeval A ((X : K[X]) ^ n - 1) = A ^ n - 1 := by simp
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨aeval A b v, ?_⟩
    have h1 := congrArg (fun p => aeval A p v) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, hv, map_zero, zero_add,
      Module.End.one_apply] at h1
    rw [← hXn, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
    exact h1
  · rintro ⟨w, rfl⟩
    obtain ⟨h, rfl⟩ := hΦ
    rw [LinearMap.mem_ker, ← hXn, ← Module.End.mul_apply, ← map_mul, mul_comm Φ h, mul_assoc, map_mul, hA, mul_zero,
      LinearMap.zero_apply]
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
theorem spec (ψ : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]) : ψ (T.b v) = T.b (mq T ψ v) := by
  rw [mq, Matrix.toLin'_apply]; exact map_b_eq_b_matrix_mulVec T ψ v
theorem ext' {A B : Module.End ℚ_[l] (Fin T.w → ℚ_[l])} (h : ∀ v, T.b (A v) = T.b (B v)) : A = B := by
  have := matrix_eq_of_torsion_basis_mulVec_eq T (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) (fun v => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact h v)
  exact LinearMap.toMatrix'.injective this
theorem comp (f g : Pic Ω F →+ Pic Ω F) : mq T (f.comp g) = mq T f * mq T g :=
  ext' T fun v => by rw [← spec T (f.comp g), Module.End.mul_apply, ← spec T f, ← spec T g, AddMonoidHom.comp_apply]
theorem add (f g : Pic Ω F →+ Pic Ω F) : mq T (f + g) = mq T f + mq T g :=
  ext' T fun v => by rw [← spec T (f + g), LinearMap.add_apply, map_add, ← spec T f, ← spec T g, AddMonoidHom.add_apply]
theorem zero : mq T (0 : Pic Ω F →+ Pic Ω F) = 0 :=
  ext' T fun v => by rw [← spec T 0, LinearMap.zero_apply, map_zero, AddMonoidHom.zero_apply]
theorem one : mq T (AddMonoidHom.id (Pic Ω F)) = 1 :=
  ext' T fun v => by rw [← spec T, Module.End.one_apply, AddMonoidHom.id_apply]
def hom : Module.End ℤ (Pic Ω F) →+* Module.End ℚ_[l] (Fin T.w → ℚ_[l]) where
  toFun ψ := mq T ψ.toAddMonoidHom
  map_one' := one T
  map_mul' f g := comp T f.toAddMonoidHom g.toAddMonoidHom
  map_zero' := zero T
  map_add' f g := add T f.toAddMonoidHom g.toAddMonoidHom
theorem aeval_q (q : ℤ[X]) (Z φ : Pic Ω F →+ Pic Ω F)
    (h : (φ.toIntLinearMap : Module.End ℤ _) = aeval (Z.toIntLinearMap : Module.End ℤ _) q) :
    mq T φ = aeval (mq T Z) q := by
  have e : mq T φ = hom T φ.toIntLinearMap := rfl
  rw [e, h]
  exact (Polynomial.aeval_algHom_apply (hom T).toIntAlgHom _ q).symm
def identityAut : ConstantPreservingAut₃ Ω F := ⟨1, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩
theorem push_eq (s t : ConstantPreservingAut₃ Ω F) (h : t.σ = s.σ) : Pic.push t = Pic.push s := by
  rw [pic_push_of_eq_mul s identityAut t (by rw [h]; exact (mul_one _).symm), pic_push_of_eq_one identityAut rfl]; rfl
theorem pow_ex (ζ : ConstantPreservingAut₃ Ω F) (n : ℕ) : ∃ u : ConstantPreservingAut₃ Ω F, u.σ = ζ.σ ^ n ∧ mq T (Pic.push u) = mq T (Pic.push ζ) ^ n := by
  induction n with
  | zero => exact ⟨identityAut, rfl, by rw [pic_push_of_eq_one identityAut rfl, one, pow_zero]⟩
  | succ n ih =>
    obtain ⟨u, hu, hm⟩ := ih
    refine ⟨constAutMul ζ u, by rw [pow_succ', ← hu]; rfl, ?_⟩
    rw [pic_push_of_eq_mul ζ u (constAutMul ζ u) rfl, comp, hm, pow_succ']
theorem push_pow (ζ t : ConstantPreservingAut₃ Ω F) (n : ℕ) (h : t.σ = ζ.σ ^ n) : mq T (Pic.push t) = mq T (Pic.push ζ) ^ n := by
  obtain ⟨u, hu, hm⟩ := pow_ex T ζ n
  rw [push_eq u t (h.trans hu.symm), hm]
end PadicSections.G.EquivariantMatrixRingMap
