import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.Representatives
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation
open CategoryTheory
section gen
variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma term_swap {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A A2 : M →ₗ[R] M}
    (hA : Comm D U ρ t A) (hA2 : Comm D U ρ t A2) (hAA : ∀ v, A (A2 v) = A2 (A v)) {y : FiniteAdelicGL₁₁ D}
    (hy : y * t⁻¹ ∈ U) (hP : t * (y * t⁻¹) * t⁻¹ ∈ U) (v : M) :
    A (ρ ⟨_, hy⟩ (A2 v)) = A2 (ρ ⟨_, hy⟩ (A v)) := by
  rw [hA ⟨_, hy⟩ hP, hA2 ⟨_, hy⟩ hP, hAA]

theorem dsum_dsum_comm {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t : FiniteAdelicGL₁₁ D} {A A2 : M →ₗ[R] M}
    (hA : Comm D U ρ t A) (hA2 : Comm D U ρ t A2) (hAA : ∀ v, A (A2 v) = A2 (A v))
    {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (hP : ∀ x ∈ Rs, t * (x * t⁻¹) * t⁻¹ ∈ U)
    (f : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) :
    doubleCosetSum₂ D U ρ t A Rs (doubleCosetSum₂ D U ρ t A2 Rs f) g = doubleCosetSum₂ D U ρ t A2 Rs (doubleCosetSum₂ D U ρ t A Rs f) g := by
  unfold doubleCosetSum₂
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hR.2 x hx), dif_pos (hR.2 x hx), LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [dif_pos (hR.2 y hy), dif_pos (hR.2 y hy), LinearMap.comp_apply, LinearMap.comp_apply]
  exact term_swap hA hA2 hAA (hR.2 y hy) (hP y hy) _

theorem good_shift {U : Subgroup (FiniteAdelicGL₁₁ D)} {t d : FiniteAdelicGL₁₁ D} (hd : d ∈ U) {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) :
    Good D U (t * d) (Rs.image fun x => x * d) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hR.1.1 x hx
    refine ⟨a, ha, d⁻¹ * b * d, U.mul_mem (U.mul_mem (U.inv_mem hd) hb) hd, by group⟩
  · rintro y ⟨a, ha, b, hb, rfl⟩
    have hy : ∃ a' ∈ U, ∃ b' ∈ U, a * (t * d) * b = a' * t * b' :=
      ⟨a, ha, d * b, U.mul_mem hd hb, by group⟩
    obtain ⟨x, ⟨hx, hxu⟩, huniq⟩ := hR.1.2 _ hy
    refine ⟨x * d, ⟨Finset.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
    · have := U.mul_mem (U.inv_mem hd) hxu
      convert this using 1; group
    · rintro z ⟨hz, hzu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hz
      have h1 : x1⁻¹ * (a * (t * d) * b) ∈ U := by
        have := U.mul_mem hd hzu
        convert this using 1; group
      rw [huniq x1 ⟨hx1, h1⟩]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have := hR.2 x hx
    convert this using 1; group

theorem dsum_mul_image_eq_dsum_comp {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t d : FiniteAdelicGL₁₁ D} (hd : d ∈ U)
    {A : M →ₗ[R] M} {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (f : FiniteAdelicGL₁₁ D → M)
    (hf : ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)) (g : FiniteAdelicGL₁₁ D) :
    doubleCosetSum₂ D U ρ (t * d) A (Rs.image fun x => x * d) f g = doubleCosetSum₂ D U ρ t (A ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) Rs f g := by
  unfold doubleCosetSum₂
  rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel h)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : x * d * (t * d)⁻¹ ∈ U := by
    have := hR.2 x hx
    convert this using 1; group
  rw [dif_pos h1, dif_pos (hR.2 x hx)]
  simp only [LinearMap.comp_apply]
  have e : g * (x * d) = g * x * ((⟨d, hd⟩ : U) : FiniteAdelicGL₁₁ D) := by simp [mul_assoc]
  have e2 : (⟨x * d * (t * d)⁻¹, h1⟩ : U) = ⟨x * t⁻¹, hR.2 x hx⟩ := Subtype.ext (by simp only; group)
  rw [e, hf, e2]

theorem comm_shift {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t d : FiniteAdelicGL₁₁ D} (hd : d ∈ U)
    {A : M →ₗ[R] M} (hA : Comm D U ρ (t * d) A) : Comm D U ρ t (A ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) := by
  intro u hu v
  let u' : U := (⟨d, hd⟩ : U)⁻¹ * u * ⟨d, hd⟩
  have e1 : ρ (⟨d, hd⟩ : U)⁻¹ (ρ u v) = ρ u' (ρ (⟨d, hd⟩ : U)⁻¹ v) := by
    rw [rho_mul, rho_mul]; congr 1; simp only [u']; group
  have h' : t * d * (u' : FiniteAdelicGL₁₁ D) * (t * d)⁻¹ ∈ U := by
    convert hu using 1; simp only [u', Subgroup.coe_mul, Subgroup.coe_inv]; group
  simp only [LinearMap.comp_apply]
  rw [e1, hA u' h']
  congr 2
  apply Subtype.ext
  simp only [u', Subgroup.coe_mul, Subgroup.coe_inv]; group

theorem op_comm {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {t d : FiniteAdelicGL₁₁ D} (hd : d ∈ U)
    {A A' : M →ₗ[R] M} (hA : Comm D U ρ t A) (hA' : Comm D U ρ (t * d) A')
    (hAd : ∀ v, A (ρ (⟨d, hd⟩ : U)⁻¹ v) = ρ (⟨d, hd⟩ : U)⁻¹ (A v)) (hAA : ∀ v, A (A' v) = A' (A v))
    {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : Good D U t Rs) (hP : ∀ x ∈ Rs, t * (x * t⁻¹) * t⁻¹ ∈ U)
    (ψ ψ' : FuR D U ρ ⟶ FuR D U ρ) (hψ : IsDoubleCosetOperatorOnReps D U ρ t A ψ) (hψ' : IsDoubleCosetOperatorOnReps D U ρ (t * d) A' ψ') :
    ψ ≫ ψ' = ψ' ≫ ψ := by
  have hR' := good_shift hd hR
  have f1 : ∀ (f : Fu D U ρ) g, (Rep.fn D ψ f).1 g = doubleCosetSum₂ D U ρ t A Rs f.1 g := fun f g =>
    hψ Rs hR.1 hR.2 f g
  have f2 : ∀ (f : Fu D U ρ) g, (Rep.fn D ψ' f).1 g = doubleCosetSum₂ D U ρ t (A' ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) Rs f.1 g :=
    fun f g => (hψ' _ hR'.1 hR'.2 f g).trans (dsum_mul_image_eq_dsum_comp hd hR f.1 (fun u g => f.2 u g) g)
  have hB := comm_shift hd hA'
  have hAB : ∀ v, A ((A' ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) v) = (A' ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) (A v) := by
    intro v; simp only [LinearMap.comp_apply]; rw [hAA, hAd]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  show (Rep.fn D ψ' (Rep.fn D ψ f)).1 g = (Rep.fn D ψ (Rep.fn D ψ' f)).1 g
  rw [f2, f1]
  have e1 : (Rep.fn D ψ f).1 = doubleCosetSum₂ D U ρ t A Rs f.1 := funext (f1 f)
  have e2 : (Rep.fn D ψ' f).1 = doubleCosetSum₂ D U ρ t (A' ∘ₗ ρ (⟨d, hd⟩ : U)⁻¹) Rs f.1 := funext (f2 f)
  rw [e1, e2]
  exact (dsum_dsum_comm hA hB hAB hR hP f.1 g).symm

end gen
end ArtinGaloisProofs.LevelConjugateDecomposition
