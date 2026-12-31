import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorCommutation
open ArtinGalois.Fam
section gen
variable {B : Base} (D : Datum B) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def doubleCosetSum₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M)
    (Rs : Finset (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  ∑ x ∈ Rs, (if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ A else 0) (f (g * x))

def Good (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D)) : Prop :=
  IsReps D U t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ U

def Comm (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M) : Prop :=
  ∀ (u : U) (h : t * u * t⁻¹ ∈ U) (v : M), A (ρ u v) = ρ ⟨_, h⟩ (A v)

variable {D}

lemma rho_mul {U : Subgroup (FiniteAdelicGL₁₁ D)} (ρ : Representation R U M) (a b : U) (v : M) :
    ρ a (ρ b v) = ρ (a * b) v := by rw [map_mul]; rfl

lemma term_eq {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    (hA : Comm D U ρ t A) (x x' : FiniteAdelicGL₁₁ D) (hx : x * t⁻¹ ∈ U) (hx' : x' * t⁻¹ ∈ U) (hu : x'⁻¹ * x ∈ U)
    (v : M) : ρ ⟨_, hx⟩ (A (ρ (⟨_, hu⟩ : U)⁻¹ v)) = ρ ⟨_, hx'⟩ (A v) := by
  have h1 : t * (((⟨_, hu⟩ : U)⁻¹ : U) : FiniteAdelicGL₁₁ D) * t⁻¹ ∈ U := by
    have e : t * (((⟨_, hu⟩ : U)⁻¹ : U) : FiniteAdelicGL₁₁ D) * t⁻¹ = (x * t⁻¹)⁻¹ * (x' * t⁻¹) := by
      simp only [Subgroup.coe_inv]; group
    rw [e]; exact U.mul_mem (U.inv_mem hx) hx'
  have e2 : (⟨_, hx⟩ : U) * ⟨_, h1⟩ = ⟨_, hx'⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [hA _ h1, rho_mul, e2]

lemma dsum_eq_of_good_representatives {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    (hA : Comm D U ρ t A) {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (hR' : Good D U t Rs')
    (f : FiniteAdelicGL₁₁ D → M) (hf : ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)) (g : FiniteAdelicGL₁₁ D) :
    doubleCosetSum₂ D U ρ t A Rs f g = doubleCosetSum₂ D U ρ t A Rs' f g := by
  unfold doubleCosetSum₂
  have ex : ∀ x ∈ Rs, ∃ x', x' ∈ Rs' ∧ x'⁻¹ * x ∈ U := fun x hx => (hR'.1.2 x (hR.1.1 x hx)).exists
  refine Finset.sum_bij (fun x hx => (ex x hx).choose) (fun x hx => (ex x hx).choose_spec.1) ?_ ?_ ?_
  · intro a ha b hb hab
    have sa := (ex a ha).choose_spec
    have sb := (ex b hb).choose_spec
    rw [hab] at sa
    have hy := hR.1.2 b (hR.1.1 b hb)
    have hab' : a⁻¹ * b ∈ U := by
      have := U.mul_mem (U.inv_mem sa.2) sb.2
      simpa [mul_assoc] using this
    have hbb : b⁻¹ * b ∈ U := by simp [U.one_mem]
    exact hy.unique ⟨ha, hab'⟩ ⟨hb, hbb⟩
  · intro x' hx'
    obtain ⟨x, hx, hxu⟩ := (hR.1.2 x' (hR'.1.1 x' hx')).exists
    refine ⟨x, hx, ?_⟩
    have hy := hR'.1.2 x (hR.1.1 x hx)
    have h2 : x'⁻¹ * x ∈ U := by simpa using U.inv_mem hxu
    exact hy.unique (ex x hx).choose_spec ⟨hx', h2⟩
  · intro x hx
    have s := (ex x hx).choose_spec
    rw [dif_pos (hR.2 x hx), dif_pos (hR'.2 _ s.1)]
    simp only [LinearMap.comp_apply]
    have e : g * x = g * (ex x hx).choose * ((⟨_, s.2⟩ : U) : FiniteAdelicGL₁₁ D) := by simp [mul_assoc]
    rw [e, hf, term_eq hA x _ (hR.2 x hx) (hR'.2 _ s.1) s.2]

lemma good_left {U : Subgroup (FiniteAdelicGL₁₁ D)} {t : FiniteAdelicGL₁₁ D} {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (u : U) :
    Good D U t (Rs.image fun x => (u : FiniteAdelicGL₁₁ D) * x) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hR.1.1 x hx
    exact ⟨u * a, U.mul_mem u.2 ha, b, hb, by simp [mul_assoc]⟩
  · rintro y ⟨a, ha, b, hb, hy⟩
    have hy' : ∃ a ∈ U, ∃ b ∈ U, (u : FiniteAdelicGL₁₁ D)⁻¹ * y = a * t * b :=
      ⟨(u : FiniteAdelicGL₁₁ D)⁻¹ * a, U.mul_mem (U.inv_mem u.2) ha, b, hb, by rw [hy]; simp [mul_assoc]⟩
    obtain ⟨x0, ⟨hx0, hx0u⟩, huniq⟩ := hR.1.2 _ hy'
    refine ⟨(u : FiniteAdelicGL₁₁ D) * x0, ⟨Finset.mem_image.2 ⟨x0, hx0, rfl⟩, by simpa [mul_assoc] using hx0u⟩, ?_⟩
    rintro z ⟨hz, hzu⟩
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hz
    rw [huniq x1 ⟨hx1, by simpa [mul_assoc] using hzu⟩]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simpa [mul_assoc] using U.mul_mem u.2 (hR.2 x hx)

lemma doubleCosetSum_mul_right_equivariant {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    (hA : Comm D U ρ t A) {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (f : FiniteAdelicGL₁₁ D → M)
    (hf : ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)) (u : U) (g : FiniteAdelicGL₁₁ D) :
    doubleCosetSum₂ D U ρ t A Rs f (g * u) = ρ u⁻¹ (doubleCosetSum₂ D U ρ t A Rs f g) := by
  have e : doubleCosetSum₂ D U ρ t A (Rs.image fun x => (u : FiniteAdelicGL₁₁ D) * x) f g = ρ u (doubleCosetSum₂ D U ρ t A Rs f (g * u)) := by
    unfold doubleCosetSum₂
    rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel h), map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : (u : FiniteAdelicGL₁₁ D) * x * t⁻¹ ∈ U := by simpa [mul_assoc] using U.mul_mem u.2 (hR.2 x hx)
    rw [dif_pos h1, dif_pos (hR.2 x hx)]
    simp only [LinearMap.comp_apply]
    rw [rho_mul, ← mul_assoc g]
    have e2 : (⟨_, h1⟩ : U) = u * ⟨_, hR.2 x hx⟩ := Subtype.ext (by simp [mul_assoc])
    rw [e2]
  rw [dsum_eq_of_good_representatives hA (good_left hR u) hR f hf g] at e
  rw [e, rho_mul, inv_mul_cancel, map_one]
  rfl

def doubleCosetLinearMap (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M)
    (hA : Comm D U ρ t A) (Rs : Finset (FiniteAdelicGL₁₁ D)) (hR : Good D U t Rs) : Fu D U ρ →ₗ[R] Fu D U ρ where
  toFun f := ⟨doubleCosetSum₂ D U ρ t A Rs f.1, fun u g => doubleCosetSum_mul_right_equivariant hA hR f.1 (fun u g => f.2 u g) u g⟩
  map_add' f f' := Subtype.ext (funext fun g => by simp [doubleCosetSum₂, Finset.sum_add_distrib])
  map_smul' r f := Subtype.ext (funext fun g => by simp [doubleCosetSum₂, Finset.smul_sum])

def doubleCosetIntertwiner (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M)
    (hA : Comm D U ρ t A) (Rs : Finset (FiniteAdelicGL₁₁ D)) (hR : Good D U t Rs) :
    Representation.IntertwiningMap (EquivariantFunctionsRep D U ρ) (EquivariantFunctionsRep D U ρ) where
  toLinearMap := doubleCosetLinearMap U ρ t A hA Rs hR
  isIntertwining' γ := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext g
    show doubleCosetSum₂ D U ρ t A Rs (fun g => f.1 ((iK D γ)⁻¹ * g)) g = doubleCosetSum₂ D U ρ t A Rs f.1 ((iK D γ)⁻¹ * g)
    simp only [doubleCosetSum₂, mul_assoc]

variable (D) in
def doubleCosetOperatorBy (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M) : FuR D U ρ ⟶ FuR D U ρ :=
  if h : Comm D U ρ t A ∧ ∃ Rs, Good D U t Rs then Rep.ofHom (doubleCosetIntertwiner U ρ t A h.1 h.2.choose h.2.choose_spec) else 0

theorem isDoubleCosetOperatorOnReps_dop {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    (hA : Comm D U ρ t A) : IsDoubleCosetOperatorOnReps D U ρ t A (doubleCosetOperatorBy D U ρ t A) := by
  intro Rs hR hRt f g
  have h : Comm D U ρ t A ∧ ∃ Rs, Good D U t Rs := ⟨hA, Rs, hR, hRt⟩
  have e : doubleCosetOperatorBy D U ρ t A = Rep.ofHom (doubleCosetIntertwiner U ρ t A h.1 h.2.choose h.2.choose_spec) := dif_pos h
  show ((doubleCosetOperatorBy D U ρ t A).hom.toLinearMap f).1 g = _
  rw [e]
  show doubleCosetSum₂ D U ρ t A h.2.choose f.1 g = _
  rw [dsum_eq_of_good_representatives hA h.2.choose_spec ⟨hR, hRt⟩ f.1 (fun u g => f.2 u g) g]
  rfl

end gen
end ArtinGaloisProofs.UOperatorCommutation
