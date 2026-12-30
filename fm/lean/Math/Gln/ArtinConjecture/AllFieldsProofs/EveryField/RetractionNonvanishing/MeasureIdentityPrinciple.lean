import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.PowerSeriesIdentityPrinciple
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinSoluble ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [IsDomain B] (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J)
  (χ : Multiplicative ℤ_[p] →* Bˣ) (hχ : ∀ x, (χ x : B) - 1 ∈ J) (hinf : ∀ n : ℕ, 0 < n → (χ (.ofAdd 1) : B) ^ n ≠ 1)
include hp hχ hinf

theorem mapCoeff_eq_zero_of_character_values_eq_zero {H A : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [IsMulTorsionFree H] [CommRing A]
    [PComplete p A] (ε : A →+* B) (μ : Iwasawa A H)
    (h : ∀ ψ : H →ₜ* Multiplicative ℤ_[p], eval ε J (χ.comp ψ.toMonoidHom) (adicCont_comp J hp χ hχ ψ) μ = 0) :
    mapCoeff H ε μ = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) H
  let eh : H →ₜ* Multiplicative (Fin n → ℤ_[p]) := e
  let eh' : Multiplicative (Fin n → ℤ_[p]) →ₜ* H := e.symm
  have h1 : mapCoeff _ ε (push A eh μ) = 0 := by
    refine mapCoeff_eq_zero_of_eval_characters_pi J hp χ hχ hinf n ε _ fun ψ => ?_
    rw [eval_push]
    refine Eq.trans ?_ (h (ψ.comp eh))
    exact eval_congr J ε (MonoidHom.ext fun _ => rfl) _ _ _
  have h3 : push B eh (mapCoeff _ ε μ) = 0 := by rw [push_mapCoeff, h1]
  have := congrArg (push B eh') h3
  rwa [push_symm_push, map_zero] at this

omit hp hχ hinf [IsDomain B] in
theorem mapCoeff_eq_zero_eval {H A : Type} [CommGroup H] [TopologicalSpace H] [CommRing A] (ε : A →+* B) {μ : Iwasawa A H}
    (h : mapCoeff H ε μ = 0) (χ' : H →* Bˣ) (hχ' : AdicCont J χ') : eval ε J χ' hχ' μ = 0 := by
  have := eval_mapCoeff ε (RingHom.id B) J χ' hχ' μ
  rw [h, map_zero] at this
  exact this.symm

end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinSoluble ArtinSoluble.Iwasawa

theorem lin_reduce {B A ι : Type} [CommRing B] [IsDomain B] [Field A] [Fintype ι] (φ : B →+* A)
    (hφ : Function.Injective φ) (a : ι → A) :
    ∃ (m : ℕ) (β : Fin m → ι → B), ∀ v : ι → B, (∑ k, a k * φ (v k) = 0 ↔ ∀ j, ∑ k, β j k * v k = 0) := by
  classical
  let K := FractionRing B
  let _ : Algebra K A := (IsFractionRing.lift hφ).toAlgebra
  have hlift : ∀ b : B, algebraMap K A (algebraMap B K b) = φ b := fun b => IsFractionRing.lift_algebraMap hφ b
  let L : (ι → K) →ₗ[K] A := Fintype.linearCombination K a
  let bas := Module.finBasis K (LinearMap.range L)
  let m := Module.finrank K (LinearMap.range L)
  let d : Fin m → ι → K := fun j k => bas.repr (L.rangeRestrict (Pi.single k 1)) j
  choose δ hδ using fun j : Fin m => IsLocalization.exist_integer_multiples (nonZeroDivisors B) Finset.univ (d j)
  choose β hβ using fun (j : Fin m) (k : ι) => hδ j k (Finset.mem_univ k)
  refine ⟨m, β, fun v => ?_⟩
  let v' : ι → K := fun k => algebraMap B K (v k)
  have hL : L v' = ∑ k, a k * φ (v k) := by
    simp only [L, Fintype.linearCombination_apply, v', Algebra.smul_def, hlift, mul_comm]
  have hrep : ∀ j, bas.repr (L.rangeRestrict v') j = ∑ k, v' k * d j k := by
    intro j
    have : v' = ∑ k, v' k • (Pi.single k 1 : ι → K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    simp only [map_smul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, d]
    congr 1; ext k
    congr 1
    simp [Finset.sum_apply, Pi.single_apply]
  have hj : ∀ j, (∑ k, v' k * d j k = 0 ↔ ∑ k, β j k * v k = 0) := by
    intro j
    have hδ0 : (algebraMap B K (δ j : B)) ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K le_rfl (δ j).2
    rw [← mul_right_inj' hδ0, mul_zero, Finset.mul_sum]
    have : ∀ k, algebraMap B K (δ j : B) * (v' k * d j k) = algebraMap B K (β j k * v k) := by
      intro k
      rw [map_mul, hβ j k, Algebra.smul_def]; simp only [v']; ring
    simp only [this, ← map_sum]
    exact map_eq_zero_iff _ (IsFractionRing.injective B K)
  rw [← hL]
  constructor
  · intro h j
    refine (hj j).1 ?_
    rw [← hrep]
    have : L.rangeRestrict v' = 0 := Subtype.ext (by simpa using h)
    simp [this]
  · intro h
    have : L.rangeRestrict v' = 0 := bas.repr.injective (Finsupp.ext fun j => by rw [hrep, (hj j).2 (h j)]; simp)
    simpa using congrArg Subtype.val this

end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinSoluble ArtinSoluble.Iwasawa

section core
variable {p : ℕ} [Fact p.Prime] {O G B : Type} [CommRing O] [PComplete p O] [CommGroup G] [TopologicalSpace G]
  [IsFiniteZpModule p G] [IsMulTorsionFree G] [CommRing B] [IsDomain B] (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J)
  (ε : Iwasawa O G →+* B) (hε : ∀ g, ε (of O g) - 1 ∈ J)

def chi (θ : G →ₜ* G) : G →* Bˣ := (Units.map ε.toMonoidHom).comp ((univChar O G).comp θ.toMonoidHom)

omit [PComplete p O] [IsFiniteZpModule p G] [IsMulTorsionFree G] [IsDomain B] in
theorem chi_apply (θ : G →ₜ* G) (h : G) : (chi ε θ h : B) = ε (of O (θ h)) := rfl

include hp hε

omit [PComplete p O] [IsMulTorsionFree G] [IsDomain B] [IsAdicComplete J B] in
theorem adicCont_chi (θ : G →ₜ* G) : AdicCont J (chi ε θ) := AdicCont.of_sub_one_mem hp fun _ => hε _

omit [IsMulTorsionFree G] [IsDomain B] in
theorem eps_push (θ : G →ₜ* G) (μ : Iwasawa O (G × G)) :
    ε (push O (ContinuousMonoidHom.fst G G * θ.comp (ContinuousMonoidHom.snd G G)) μ) =
      eval ε J (chi ε θ) (adicCont_chi J hp ε hε θ) (prodEquiv O G G μ) := by
  have := PComplete.of_mem J hp
  have e : ε.comp (push O (ContinuousMonoidHom.fst G G * θ.comp (ContinuousMonoidHom.snd G G))).toRingHom =
      (eval ε J (chi ε θ) (adicCont_chi J hp ε hε θ)).comp (prodEquiv O G G : Iwasawa O (G × G) →+* _) := by
    refine ringHom_ext' J hp (fun g => ?_) (fun a => ?_) (fun g => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]; exact hε _
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, AlgEquiv.commutes]
      rw [IsScalarTower.algebraMap_apply O (Iwasawa O G) (Iwasawa (Iwasawa O G) G), eval_algebraMap]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of, prodEquiv_of, map_mul,
        eval_algebraMap, eval_of, chi_apply]
      simp
  exact congrArg (fun φ : Iwasawa O (G × G) →+* B => φ μ) e

theorem measure_identity_principle {A κ : Type} [Field A] [Fintype κ] (hs : Function.Surjective ε) (ι' : B →+* A) (hι : Function.Injective ι')
    (e : Multiplicative ℤ_[p] →ₜ* G) (he : ∀ n : ℕ, 0 < n → ε (of O (e (.ofAdd 1))) ^ n ≠ 1)
    (a : κ → A) (ν : κ → Iwasawa (Iwasawa O G) G)
    (h : ∀ ψ : G →ₜ* Multiplicative ℤ_[p],
      ∑ k, a k * ι' (eval ε J (chi ε (e.comp ψ)) (adicCont_chi J hp ε hε _) (ν k)) = 0)
    (θ : G →ₜ* G) : ∑ k, a k * ι' (eval ε J (chi ε θ) (adicCont_chi J hp ε hε θ) (ν k)) = 0 := by
  obtain ⟨m, β, hβ⟩ := lin_reduce ι' hι a
  choose b hb using fun j k => hs (β j k)
  let ν' : Fin m → Iwasawa (Iwasawa O G) G := fun j => ∑ k, algebraMap (Iwasawa O G) _ (b j k) * ν k
  have hev : ∀ (χ' : G →* Bˣ) (hχ' : AdicCont J χ') j,
      eval ε J χ' hχ' (ν' j) = ∑ k, β j k * eval ε J χ' hχ' (ν k) := by
    intro χ' hχ' j; simp [ν', map_sum, map_mul, eval_algebraMap, hb]
  let κc : Multiplicative ℤ_[p] →* Bˣ := (Units.map ε.toMonoidHom).comp ((univChar O G).comp e.toMonoidHom)
  have hκ : ∀ x, (κc x : B) - 1 ∈ J := fun x => hε _
  have hinf : ∀ n : ℕ, 0 < n → (κc (.ofAdd 1) : B) ^ n ≠ 1 := he
  have hz : ∀ j, mapCoeff G ε (ν' j) = 0 := by
    intro j
    refine mapCoeff_eq_zero_of_character_values_eq_zero J hp κc hκ hinf ε (ν' j) fun ψ => ?_
    rw [hev]
    have := (hβ fun k => eval ε J (chi ε (e.comp ψ)) (adicCont_chi J hp ε hε _) (ν k)).1 (h ψ) j
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
  refine (hβ _).2 fun j => ?_
  rw [← hev]
  exact mapCoeff_eq_zero_eval J ε (hz j) _ _

end core
end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
