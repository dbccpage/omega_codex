import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.UniformiserIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1

def opR {𝒢 Γ T : Type} [Group 𝒢] [Group Γ] [CommRing T] [Algebra ℂ T] {L : Level ℂ 𝒢} (a : L.Act T)
    {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ Γ X) (ι : Γ →* 𝒢)
    (d : MonoidAlgebra ℂ 𝒢) (hd : d ∈ L.hecke) (hc : ∀ t, a.op t * d - d * a.op t ∈ L.ideal) :
    AutomorphicCohomology.coefficientModule a ρ ι ⟶ AutomorphicCohomology.coefficientModule a ρ ι :=
  Rep.ofHom ⟨{ toFun := fun f => (⟨ArithmeticGroupCohomology.transl X d f.val, L.transl_mem hd f.2⟩ : ArithmeticGroupCohomology.Fn a X)
               map_add' := fun f f' => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
                 show ArithmeticGroupCohomology.transl X d (f.val + f'.val) g = ArithmeticGroupCohomology.transl X d f.val g + ArithmeticGroupCohomology.transl X d f'.val g
                 rw [map_add]; rfl
               map_smul' := fun t f => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
                 show ArithmeticGroupCohomology.transl X d (ArithmeticGroupCohomology.transl X (a.op t) f.val) g = ArithmeticGroupCohomology.transl X (a.op t) (ArithmeticGroupCohomology.transl X d f.val) g
                 rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
                 exact congrFun (ArithmeticGroupCohomology.Level.Act.congr X (hc t) f.2).symm g },
    fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
      show ArithmeticGroupCohomology.transl X d (fun y => ρ γ (f.val ((ι γ)⁻¹ * y))) g = ρ γ (ArithmeticGroupCohomology.transl X d f.val ((ι γ)⁻¹ * g))
      rw [ArtinGaloisProofs.l1a.transl_lin]
      congr 1
      exact ArithmeticGroupCohomology.transl_left X d f.val _ g⟩

theorem coeffHeckeOp_val {𝒢 Γ T : Type} [Group 𝒢] [Group Γ] [CommRing T] [Algebra ℂ T] {L : Level ℂ 𝒢} (a : L.Act T)
    {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ Γ X) (ι : Γ →* 𝒢)
    (d : MonoidAlgebra ℂ 𝒢) (hd : d ∈ L.hecke) (hc : ∀ t, a.op t * d - d * a.op t ∈ L.ideal) (f : ArithmeticGroupCohomology.Fn a X) (g : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (a := a) ((opR a ρ ι d hd hc).hom f) g = ArithmeticGroupCohomology.transl X d (ArithmeticGroupCohomology.Fn.val (a := a) f) g := rfl

theorem comm_all {𝒢 : Type} [Group 𝒢] {L : Level ℂ 𝒢} {I : Type} (a : L.Act (MvPolynomial I ℂ))
    (d : MonoidAlgebra ℂ 𝒢) (hd : d ∈ L.hecke)
    (hX : ∀ p, a.op (MvPolynomial.X p) * d - d * a.op (MvPolynomial.X p) ∈ L.ideal) (t : MvPolynomial I ℂ) :
    a.op t * d - d * a.op t ∈ L.ideal := by
  induction t using MvPolynomial.induction_on with
  | C z =>
    have he := a.alg z
    set e := a.op (algebraMap ℂ _ z) - algebraMap ℂ (MonoidAlgebra ℂ 𝒢) z
    have key : a.op (MvPolynomial.C z) * d - d * a.op (MvPolynomial.C z) = e * d - d * e := by
      have h1 : a.op (MvPolynomial.C z) = e + algebraMap ℂ (MonoidAlgebra ℂ 𝒢) z := by
        rw [← MvPolynomial.algebraMap_eq]; simp [e]
      rw [h1, add_mul, mul_add, Algebra.commutes]; abel
    rw [key]
    exact sub_mem (hd e he) (L.ideal.mul_mem_left d he)
  | add p q hp hq =>
    have he := a.add p q
    set e := a.op (p + q) - (a.op p + a.op q)
    have key : a.op (p + q) * d - d * a.op (p + q) =
        (e * d - d * e) + (a.op p * d - d * a.op p) + (a.op q * d - d * a.op q) := by
      have h1 : a.op (p + q) = e + (a.op p + a.op q) := by simp [e]
      rw [h1]; noncomm_ring
    rw [key]
    exact add_mem (add_mem (sub_mem (hd e he) (L.ideal.mul_mem_left d he)) hp) hq
  | mul_X p i hp =>
    have he := a.mul p (MvPolynomial.X i)
    set e := a.op (p * MvPolynomial.X i) - a.op p * a.op (MvPolynomial.X i)
    have key : a.op (p * MvPolynomial.X i) * d - d * a.op (p * MvPolynomial.X i) =
        (e * d - d * e) + a.op p * (a.op (MvPolynomial.X i) * d - d * a.op (MvPolynomial.X i)) +
          (a.op p * d - d * a.op p) * a.op (MvPolynomial.X i) := by
      have h1 : a.op (p * MvPolynomial.X i) = e + a.op p * a.op (MvPolynomial.X i) := by simp [e]
      rw [h1]; noncomm_ring
    rw [key]
    exact add_mem (add_mem (sub_mem (hd e he) (L.ideal.mul_mem_left d he)) (L.ideal.mul_mem_left _ (hX i)))
      (a.mem _ _ hp)

theorem dbl_comm {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {v w : Pl E} (h : v ≠ w)
    (K : Subgroup (GL (Fin N) (Fv E v))) (δ : GL (Fin N) (Fv E v)) (hf : (MulAction.orbit K (δ : GL (Fin N) (Fv E v) ⧸ K)).Finite)
    (K' : Subgroup (GL (Fin N) (Fv E w))) (δ' : GL (Fin N) (Fv E w))
    (hf' : (MulAction.orbit K' (δ' : GL (Fin N) (Fv E w) ⧸ K')).Finite) :
    dbl ℂ (localToAdelicGL v) K δ * dbl ℂ (localToAdelicGL w) K' δ' = dbl ℂ (localToAdelicGL w) K' δ' * dbl ℂ (localToAdelicGL v) K δ := by
  rw [ArtinGaloisProofs.l1a.dbl_map _ _ _ hf, ArtinGaloisProofs.l1a.dbl_map _ _ _ hf']
  exact ArtinGaloisProofs.l1a.mapDomain_mul_comm₄ _ _ (fun a b => ArtinGaloisProofs.l1a.loc_comm h.symm a b) _ _

theorem comm_congr' {𝒢 : Type} [Group 𝒢] {L : Level ℂ 𝒢} {x y d : MonoidAlgebra ℂ 𝒢} (hd : d ∈ L.hecke)
    (hxy : x - y ∈ L.ideal) (hc : y * d = d * y) : x * d - d * x ∈ L.ideal := by
  have key : x * d - d * x = (x - y) * d - d * (x - y) := by
    rw [sub_mul, mul_sub, hc]; abel
  rw [key]
  exact sub_mem (hd _ hxy) (L.ideal.mul_mem_left d hxy)
end ArtinGaloisProofs.c1
