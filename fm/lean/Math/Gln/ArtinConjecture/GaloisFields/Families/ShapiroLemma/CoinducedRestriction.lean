import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabilisersShapiro
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShapiroCochainLevel
open ArtinGalois.Fam CategoryTheory

section
variable {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D))

lemma stabMap_val (g : FiniteAdelicGL₁₁ D) (s : arithmeticStabiliser D U g) :
    ((stabMap D U g s : U) : FiniteAdelicGL₁₁ D) = g⁻¹ * iK D s * g := by
  simp [stabMap]

lemma mem_arithmetic_stabilizer_iff (g : FiniteAdelicGL₁₁ D) (x : GL (Fin D.N) D.K) : x ∈ arithmeticStabiliser D U g ↔ g⁻¹ * iK D x * g ∈ U := by
  simp [arithmeticStabiliser]

lemma key (g : FiniteAdelicGL₁₁ D) (s : arithmeticStabiliser D U g) (h : GL (Fin D.N) D.K) :
    (iK D ((s : GL (Fin D.N) D.K) * h))⁻¹ * g = (iK D h)⁻¹ * g * (((stabMap D U g s)⁻¹ : U) : FiniteAdelicGL₁₁ D) := by
  rw [Subgroup.coe_inv, stabMap_val, map_mul]; group

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {D U} {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

def piLin (i : Fin r) : Fu D U ρ →ₗ[R]
    Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) where
  toFun f := ⟨fun h => f.1 ((iK D h)⁻¹ * g i), fun s h => by
    show f.1 ((iK D ((s : GL (Fin D.N) D.K) * h))⁻¹ * g i) = ρ (stabMap D U (g i) s) (f.1 _)
    rw [key, f.2, inv_inv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piMap (i : Fin r) : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.coind (arithmeticStabiliser D U (g i)).subtype (Rep.of (stabRep D U ρ (g i))) :=
  Rep.ofHom
    { toLinearMap := piLin ρ g i
      isIntertwining' := fun γ => LinearMap.ext fun f => Subtype.ext (funext fun h => by
        show f.1 ((iK D γ)⁻¹ * ((iK D h)⁻¹ * g i)) = f.1 ((iK D (h * γ))⁻¹ * g i)
        rw [map_mul, mul_inv_rev, mul_assoc]) }

lemma piMap_apply (i : Fin r) (f : Fu D U ρ) (h : GL (Fin D.N) D.K) :
    (((piMap ρ g i).hom f) : GL (Fin D.N) D.K → M) h = f.1 ((iK D h)⁻¹ * g i) := rfl

end

section
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

lemma idx_eq (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) {a b : Fin r}
    {γ γ' : GL (Fin D.N) D.K} {u u' : FiniteAdelicGL₁₁ D} (hu : u ∈ U) (hu' : u' ∈ U)
    (h : iK D γ * g a * u = iK D γ' * g b * u') : a = b := by
  refine hdis a b (γ'⁻¹ * γ) (u * u'⁻¹) (U.mul_mem hu (U.inv_mem hu')) ?_
  rw [map_mul, map_inv]
  calc g b = (iK D γ')⁻¹ * (iK D γ' * g b * u') * u'⁻¹ := by group
    _ = _ := by rw [← h]; group

lemma wd (i : Fin r) (ψ : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)))
    {γ γ' : GL (Fin D.N) D.K} (u u' : U) (h : iK D γ * g i * u = iK D γ' * g i * u') :
    ρ u⁻¹ (ψ.1 γ⁻¹) = ρ u'⁻¹ (ψ.1 γ'⁻¹) := by
  have hs : (g i)⁻¹ * iK D (γ'⁻¹ * γ) * g i = (u' : FiniteAdelicGL₁₁ D) * (u : FiniteAdelicGL₁₁ D)⁻¹ := by
    rw [map_mul, map_inv]
    calc (g i)⁻¹ * ((iK D γ')⁻¹ * iK D γ) * g i
        = (g i)⁻¹ * (iK D γ')⁻¹ * (iK D γ * g i * u) * (u : FiniteAdelicGL₁₁ D)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hm : γ'⁻¹ * γ ∈ arithmeticStabiliser D U (g i) := by
    rw [mem_arithmetic_stabilizer_iff, hs]; exact U.mul_mem u'.2 (U.inv_mem u.2)
  have hv : stabMap D U (g i) ⟨_, hm⟩ = u' * u⁻¹ := Subtype.ext (by
    rw [stabMap_val]; simpa using hs)
  have h2 := ψ.2 ⟨_, hm⟩ γ⁻¹
  simp only [Subgroup.coe_subtype] at h2
  rw [show γ'⁻¹ * γ * γ⁻¹ = γ'⁻¹ by group] at h2
  rw [h2]
  show ρ u⁻¹ (ψ.1 γ⁻¹) = ρ u'⁻¹ (ρ (stabMap D U (g i) ⟨_, hm⟩) (ψ.1 γ⁻¹))
  rw [hv, ← Module.End.mul_apply, ← map_mul]
  congr 2; group

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)

def idx (x : FiniteAdelicGL₁₁ D) : Fin r := (hcov x).choose
def gam (x : FiniteAdelicGL₁₁ D) : GL (Fin D.N) D.K := (hcov x).choose_spec.choose
def uu (x : FiniteAdelicGL₁₁ D) : U := ⟨(hcov x).choose_spec.choose_spec.choose, (hcov x).choose_spec.choose_spec.choose_spec.1⟩
lemma dec (x : FiniteAdelicGL₁₁ D) : x = iK D (gam g hcov x) * g (idx g hcov x) * (uu g hcov x : FiniteAdelicGL₁₁ D) :=
  (hcov x).choose_spec.choose_spec.choose_spec.2

def iotaFun (i : Fin r) (ψ : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)))
    (x : FiniteAdelicGL₁₁ D) : M :=
  if idx g hcov x = i then ρ (uu g hcov x)⁻¹ (ψ.1 (gam g hcov x)⁻¹) else 0

variable (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

include hdis in
lemma iota_eval (i : Fin r) (ψ : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)))
    (a : Fin r) (γ : GL (Fin D.N) D.K) (u : U) :
    iotaFun ρ g hcov i ψ (iK D γ * g a * u) = if a = i then ρ u⁻¹ (ψ.1 γ⁻¹) else 0 := by
  have d := dec g hcov (iK D γ * g a * u)
  have ha : idx g hcov (iK D γ * g a * u) = a := idx_eq g hdis (uu g hcov _).2 u.2 d.symm
  unfold iotaFun
  rw [ha] at d ⊢
  split_ifs with hai
  · subst hai; exact wd ρ g a ψ _ _ d.symm
  · rfl

end

section
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D) (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

include hdis in
lemma iotaFun_mem (i : Fin r) (ψ : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i))) :
    iotaFun ρ g hcov i ψ ∈ Fu D U ρ := by
  intro v x
  obtain ⟨a, γ, u, hu, rfl⟩ := hcov x
  rw [show iK D γ * g a * u * (v : FiniteAdelicGL₁₁ D) = iK D γ * g a * ((⟨u, hu⟩ * v : U) : FiniteAdelicGL₁₁ D) by simp [mul_assoc],
    show iK D γ * g a * u = iK D γ * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl,
    iota_eval ρ g hcov hdis, iota_eval ρ g hcov hdis]
  split_ifs
  · rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  · simp

def iotaLin (i : Fin r) : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) →ₗ[R] Fu D U ρ where
  toFun ψ := ⟨iotaFun ρ g hcov i ψ, iotaFun_mem ρ g hcov hdis i ψ⟩
  map_add' ψ ψ' := Subtype.ext (funext fun x => by
    simp only [iotaFun, Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp)
  map_smul' c ψ := Subtype.ext (funext fun x => by
    simp only [iotaFun, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp)

def iotaMap (i : Fin r) : Rep.coind (arithmeticStabiliser D U (g i)).subtype (Rep.of (stabRep D U ρ (g i))) ⟶ Rep.of (EquivariantFunctionsRep D U ρ) :=
  Rep.ofHom
    { toLinearMap := iotaLin ρ g hcov hdis i
      isIntertwining' := fun γ => LinearMap.ext fun ψ => Subtype.ext (funext fun x => by
        show iotaFun ρ g hcov i (Representation.coind _ _ γ ψ) x = iotaFun ρ g hcov i ψ ((iK D γ)⁻¹ * x)
        obtain ⟨a, γ', u, hu, rfl⟩ := hcov x
        rw [show (iK D γ)⁻¹ * (iK D γ' * g a * u) = iK D (γ⁻¹ * γ') * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) by
            rw [map_mul, map_inv]; group,
          show iK D γ' * g a * u = iK D γ' * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl,
          iota_eval ρ g hcov hdis, iota_eval ρ g hcov hdis]
        split_ifs
        · show ρ _ (ψ.1 (γ'⁻¹ * γ)) = _
          rw [mul_inv_rev, inv_inv]
        · rfl) }

lemma iotaMap_apply (i : Fin r) (ψ : Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)))
    (x : FiniteAdelicGL₁₁ D) : (((iotaMap ρ g hcov hdis i).hom ψ : Fu D U ρ) : FiniteAdelicGL₁₁ D → M) x = iotaFun ρ g hcov i ψ x := rfl

end
end ArtinGaloisProofs.ShapiroCochainLevel
