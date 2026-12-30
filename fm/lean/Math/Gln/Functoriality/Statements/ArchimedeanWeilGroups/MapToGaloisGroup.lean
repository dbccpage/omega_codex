import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
open NumberField Matrix Complex
open scoped Quaternion
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter (W)
namespace WeilToGaloisMap
set_option linter.style.haveILetI false
theorem exAut {F E C : Type} [Field F] [Field E] [Field C] [Algebra F E] [Normal F E] (θ : E →+* C) (s : C →+* C)
    (hs : ∀ a : F, s (θ (algebraMap F E a)) = θ (algebraMap F E a)) :
    ∃ c : E ≃ₐ[F] E, ∀ y, θ (c y) = s (θ y) := by
  letI : Algebra E C := θ.toAlgebra
  letI : Algebra F C := (θ.comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : C →ₐ[F] C := { s with commutes' := fun a => hs a }
  exact ⟨ϕ.restrictNormal' E, fun y => ϕ.restrictNormal_commutes E y⟩
theorem coe_inj {a b : ℂ} (h : (a : ℍ) = b) : a = b :=
  Complex.ext (by simpa using congrArg QuaternionAlgebra.re h) (by simpa using congrArg QuaternionAlgebra.imI h)
variable {F : Type} [Field F]
def Rel (θ : AlgebraicClosure F →+* ℂ) (x : ℍˣ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  ∀ y, (θ (g y) : ℍ) * x.val = x.val * θ y
theorem rel_uniq (θ : AlgebraicClosure F →+* ℂ) {x : ℍˣ} {g g'} (h : Rel θ x g) (h' : Rel θ x g') : g = g' := by
  ext y
  apply θ.injective
  apply coe_inj
  have := (h y).trans (h' y).symm
  exact x.isUnit.mul_right_cancel this
theorem rel_mul (θ : AlgebraicClosure F →+* ℂ) {x x' : ℍˣ} {g g'} (h : Rel θ x g) (h' : Rel θ x' g') : Rel θ (x * x') (g * g') := by
  intro y
  show (θ (g (g' y)) : ℍ) * (x.val * x'.val) = x.val * x'.val * θ y
  rw [← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem rel_one_of_inC (θ : AlgebraicClosure F →+* ℂ) {x : ℍˣ} (h : InC x) : Rel θ x 1 := by
  obtain ⟨z, e⟩ := (WeilGroupStructure.inC_iff_exists_eq_coe x).1 h
  intro y
  rw [e]
  show (θ y : ℍ) * z = z * θ y
  rw [← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]
theorem rel_conj_of_inJ (θ : AlgebraicClosure F →+* ℂ) {x : ℍˣ} (h : InJ x) {c : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F}
    (hc : ∀ y, θ (c y) = starRingEnd ℂ (θ y)) : Rel θ x c := by
  obtain ⟨z, rfl⟩ := WeilGroupStructure.exists_eq_mul_quatJUnit_of_inJ h
  intro y
  rw [hc]
  ext <;> simp [WeilGroupStructure.quatJUnit] <;> ring
theorem conj_ex (θ : AlgebraicClosure F →+* ℂ) (h : IsRealEmbedding (θ.comp (algebraMap F _))) :
    ∃ c : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ y, θ (c y) = starRingEnd ℂ (θ y) :=
  exAut θ (starRingEnd ℂ) fun a => RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h) a
theorem rel_ex (θ : AlgebraicClosure F →+* ℂ) (x : W (θ.comp (algebraMap F _))) : ∃ g, Rel θ x.1 g := by
  rcases (WeilGroupStructure.mem_iff _ _).1 x.2 with h | ⟨h, h'⟩
  · exact ⟨1, rel_one_of_inC θ h⟩
  · obtain ⟨c, hc⟩ := conj_ex θ h
    exact ⟨c, rel_conj_of_inJ θ h' hc⟩
end WeilToGaloisMap
open WeilToGaloisMap in
theorem exD {F : Type} [Field F] (θ : AlgebraicClosure F →+* ℂ) :
    ∃! d : W (θ.comp (algebraMap F _)) →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      ∀ x y, (θ (d x y) : ℍ) * x.1.val = x.1.val * θ y := by
  choose f hf using rel_ex (F := F) θ
  refine ⟨{ toFun := f, map_one' := rel_uniq θ (hf 1) (rel_one_of_inC θ (WeilGroupStructure.inC_iff_exists_eq_coe _ |>.2 ⟨1, by simp⟩)),
            map_mul' := fun a b => rel_uniq θ (hf (a * b)) (rel_mul θ (hf a) (hf b)) }, hf, ?_⟩
  intro d hd
  ext1 x
  exact rel_uniq θ (hd x) (hf x)
end ArchimedeanWeilGroup
end
