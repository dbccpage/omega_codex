import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.DoubleCosetOperator
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetSumOperator

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Cmp (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M) : Prop :=
  ∀ u1 u2 : U, mact ((u1 : FiniteAdelicGL₁₁ D) * t * u2) = ρ (u1 * u2)

def monoidActionRepresentativeSum (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (Rs : Finset (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  ∑ x ∈ Rs, mact x (f (g * x))

lemma indepM {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    (hC : Cmp U ρ t mact) {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)} (hRs : IsReps D U t Rs) (hRs' : IsReps D U t Rs')
    (f : FiniteAdelicGL₁₁ D → M) (hf : f ∈ Fu D U ρ) (g : FiniteAdelicGL₁₁ D) : monoidActionRepresentativeSum mact Rs f g = monoidActionRepresentativeSum mact Rs' f g := by
  unfold monoidActionRepresentativeSum
  refine reidx hRs hRs' (by rw [mul_inv_cancel]; exact U.one_mem) U.one_mem _ _ fun x hx y _ hxy => ?_
  rw [one_mul] at hxy
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hRs.1 x hx
  let a1 : U := ⟨u1, hu1⟩
  let a2 : U := ⟨u2, hu2⟩
  let v : U := ⟨_, hxy⟩
  have hy : y = (a1 : FiniteAdelicGL₁₁ D) * t * ((a2 * v⁻¹ : U) : FiniteAdelicGL₁₁ D) := by
    simp only [a1, a2, v, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hx' : u1 * t * u2 = (a1 : FiniteAdelicGL₁₁ D) * t * (a2 : FiniteAdelicGL₁₁ D) := rfl
  have hfy : f (g * y) = ρ v (f (g * (u1 * t * u2))) := by
    have e : g * y = g * (u1 * t * u2) * ((v⁻¹ : U) : FiniteAdelicGL₁₁ D) := by
      simp only [v, Subgroup.coe_inv]; group
    rw [e, hf (v⁻¹) _, inv_inv]
  rw [hfy, hy, hx', hC, hC, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

lemma equivM {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    (hC : Cmp U ρ t mact) {Rs : Finset (FiniteAdelicGL₁₁ D)} (hRs : IsReps D U t Rs)
    (f : FiniteAdelicGL₁₁ D → M) (hf : f ∈ Fu D U ρ) (k : U) (g : FiniteAdelicGL₁₁ D) :
    monoidActionRepresentativeSum mact Rs f (g * k) = ρ k⁻¹ (monoidActionRepresentativeSum mact Rs f g) := by
  unfold monoidActionRepresentativeSum
  rw [map_sum]
  refine reidx hRs hRs (by rw [mul_inv_cancel]; exact U.one_mem) k.2 _ _ fun x _ y hy hxy => ?_
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hRs.1 y hy
  let a1 : U := ⟨u1, hu1⟩
  let a2 : U := ⟨u2, hu2⟩
  let v : U := ⟨_, hxy⟩
  have hx : x = ((k⁻¹ * a1 : U) : FiniteAdelicGL₁₁ D) * t * ((a2 * v : U) : FiniteAdelicGL₁₁ D) := by
    simp only [a1, a2, v, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hy' : u1 * t * u2 = (a1 : FiniteAdelicGL₁₁ D) * t * (a2 : FiniteAdelicGL₁₁ D) := rfl
  have hfx : f (g * k * x) = ρ v⁻¹ (f (g * (u1 * t * u2))) := by
    have e : g * k * x = g * (u1 * t * u2) * (v : FiniteAdelicGL₁₁ D) := by
      simp only [v]; group
    rw [e, hf v _]
  rw [hfx, hx, hy', hC, hC, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

def ExR (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) : Prop := ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs

def PsiM (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  if h : ExR U t then monoidActionRepresentativeSum mact h.choose F g else 0

def monoidDoubleCosetLinearMap {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    (hC : Cmp U ρ t mact) : Fu D U ρ →ₗ[R] Fu D U ρ where
  toFun f := ⟨PsiM U t mact f.1, fun u g => by
    unfold PsiM
    split_ifs with h
    · exact equivM hC h.choose_spec f.1 f.2 u g
    · simp⟩
  map_add' f f' := by
    apply Subtype.ext; funext g
    show PsiM U t mact (f.1 + f'.1) g = PsiM U t mact f.1 g + PsiM U t mact f'.1 g
    unfold PsiM monoidActionRepresentativeSum; split_ifs
    · simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    · simp
  map_smul' r f := by
    apply Subtype.ext; funext g
    show PsiM U t mact (r • f.1) g = r • PsiM U t mact f.1 g
    unfold PsiM monoidActionRepresentativeSum; split_ifs
    · simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
    · simp

def operatorIntertwiningMap {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    (hC : Cmp U ρ t mact) : (EquivariantFunctionsRep D U ρ).IntertwiningMap (EquivariantFunctionsRep D U ρ) :=
  ⟨monoidDoubleCosetLinearMap hC, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show PsiM U t mact (fun g' => f.1 ((iK D γ)⁻¹ * g')) g = PsiM U t mact f.1 ((iK D γ)⁻¹ * g)
    unfold PsiM; split_ifs
    · unfold monoidActionRepresentativeSum; simp only [mul_assoc]
    · rfl)⟩

theorem exists_isDoubleCosetOperator_of_compatible {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    (hC : Cmp U ρ t mact) : ∃ ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ), IsDoubleCosetOperator D U ρ t mact ψ := by
  refine ⟨Rep.ofHom (operatorIntertwiningMap hC), fun Rs hRs f g => ?_⟩
  have hex : ExR U t := ⟨Rs, hRs⟩
  show PsiM U t mact f.1 g = monoidActionRepresentativeSum mact Rs f.1 g
  unfold PsiM; rw [dif_pos hex]
  exact indepM hC hex.choose_spec hRs f.1 f.2 g

end ArtinGaloisProofs.AuxiliaryPlaceOperator
