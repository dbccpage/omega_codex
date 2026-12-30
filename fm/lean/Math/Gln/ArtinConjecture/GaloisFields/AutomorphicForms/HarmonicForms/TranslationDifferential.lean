import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.OrbitShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainModel.HeckeStability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.HeckeEquivariant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.HarmonicImageLevelReduction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.HeckeLevelConjugation
variable {B : Base} {D : Datum B}

theorem finA_mul (a b : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D (a * b) = adelicOfFinitePart D a * adelicOfFinitePart D b :=
  ArtinGaloisProofs.CochainHeckeDifferential.ext_parts D
    (by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift, mul_one])
    (by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift])

theorem finA_one : adelicOfFinitePart D (1 : FiniteAdelicGL₁₁ D) = 1 :=
  ArtinGaloisProofs.CochainHeckeDifferential.ext_parts D
    (by simp only [map_one, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift])
    (by simp only [map_one, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift])

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Fr (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) : Alt D V k :=
  (LinearMap.funLeft ℂ V (fun x : RamanujanSelberg.G D.K D.N => x * adelicOfFinitePart D g)).compAlternatingMap ω

theorem Fr_apply (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    Fr g k ω X x = ω X (x * adelicOfFinitePart D g) := rfl

theorem Fr_cancel (g h : FiniteAdelicGL₁₁ D) (e : g * h = 1) (k : ℕ) (ω : Alt D V k) : Fr g k (Fr h k ω) = ω := by
  ext X x
  rw [Fr_apply, Fr_apply, mul_assoc, ← finA_mul, e, finA_one, mul_one]

variable (j : DworkFamily.St.Qb →+* ℂ) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem Fr_mem (g : FiniteAdelicGL₁₁ D) {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) {k : ℕ} {ω : Alt D V k}
    (hω : ω ∈ Om D j ρi U k) : Fr g k ω ∈ Om D j ρi U' k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · funext x
    simp [Fr_apply, hω.1 X hX]
  · have e : (fun Y : RealLieAlgebraCoordinates D j => ℓ (Fr g k ω X (x * ex D j Y))) =
        fun Y => ℓ (ω X (x * adelicOfFinitePart D g * ex D j Y)) := by
      funext Y
      rw [Fr_apply, ArtinGaloisProofs.CochainHeckeDifferential.ex_comm D j x _ (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D g)]
    show ContDiff ℝ _ _
    rw [e]
    exact hω.2.1 X ℓ (x * adelicOfFinitePart D g)
  · obtain ⟨hi, hf⟩ := (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D u h).1 hh
    have hz : IsFinPartA D (g⁻¹ * u * g) ((adelicOfFinitePart D g)⁻¹ * h * adelicOfFinitePart D g) :=
      (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D _ _).2 ⟨by simp only [map_mul, map_inv, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift, hi, inv_one, one_mul],
        by simp only [map_mul, map_inv, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift, hf]⟩
    have e : x * h * adelicOfFinitePart D g = x * adelicOfFinitePart D g * ((adelicOfFinitePart D g)⁻¹ * h * adelicOfFinitePart D g) := by group
    rw [Fr_apply, Fr_apply, e]
    exact hω.2.2.1 X _ (hg u hu) _ _ hz
  · have h1 : adelicFinitePart D h = 1 := (ArtinGaloisProofs.CochainHeckeDifferential.finOne_iff D h).1 hh.1
    rw [Fr_apply, Fr_apply, hω.2.2.2 κ hk h hh X, mul_assoc, mul_assoc,
      ArtinGaloisProofs.CochainHeckeDifferential.comm_parts D h1 (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D g)]

theorem formRightTranslation_mem_coch1 (g : FiniteAdelicGL₁₁ D) {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {k : ℕ} {ω : Alt D V k} (hΩ : ω ∈ Om D j ρi U k) (hω : ω ∈ HorizontalCochains D j ρi U φ k) :
    Fr g k ω ∈ HorizontalCochains D j ρi U' φ k := by
  obtain ⟨hc, hz⟩ := hω
  have hm := Fr_mem j ρi g hg hΩ
  refine ⟨⟨hm.1, fun X ℓ => ?_, hm.2.2.1, hm.2.2.2⟩, fun X m c h => ?_⟩
  · exact ArtinGaloisProofs.CochainModelHeckeStable₂.rightTranslate_mem_span₂ (hc.2.1 X ℓ) (adelicOfFinitePart D g)
  · funext x
    rw [Fr_apply, hz X m c h]
    rfl

def R (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) (k : ℕ) : Om D j ρi U k ≃ Om D j ρi (cj g U) k where
  toFun v := ⟨Fr g k v.1, Fr_mem j ρi g (fun _ hu => mem_conjSubgroup_iff₁₃.1 hu) v.2⟩
  invFun v := ⟨Fr g⁻¹ k v.1, Fr_mem j ρi g⁻¹ (fun u hu => mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hu)) v.2⟩
  left_inv v := Subtype.ext (Fr_cancel _ _ (inv_mul_cancel g) k _)
  right_inv v := Subtype.ext (Fr_cancel _ _ (mul_inv_cancel g) k _)

variable {j ρi} {U : Subgroup (FiniteAdelicGL₁₁ D)} {g : FiniteAdelicGL₁₁ D}

theorem R_val {k : ℕ} (v : Om D j ρi U k) : (R j ρi U g k v : Alt D V k) = Fr g k (v : Alt D V k) := rfl

theorem R_rep {k : ℕ} (γ : GL (Fin D.N) D.K) (v : Om D j ρi U k) :
    DifferentialFormsRep D j ρi (cj g U) k γ (R j ρi U g k v) = R j ρi U g k (DifferentialFormsRep D j ρi U k γ v) := by
  apply Subtype.ext
  ext X x
  show (v : Alt D V k) X ((rationalPointsToAdelic D γ)⁻¹ * x * adelicOfFinitePart D g) = (v : Alt D V k) X ((rationalPointsToAdelic D γ)⁻¹ * (x * adelicOfFinitePart D g))
  rw [mul_assoc]

theorem R_inv {k : ℕ} (v : Om D j ρi U k) :
    (∀ γ, DifferentialFormsRep D j ρi (cj g U) k γ (R j ρi U g k v) = R j ρi U g k v) ↔ ∀ γ, DifferentialFormsRep D j ρi U k γ v = v :=
  forall_congr' fun γ => by rw [R_rep]; exact (R j ρi U g k).apply_eq_iff_eq

theorem R_symm_inv {k : ℕ} (v : Om D j ρi (cj g U) k) :
    (∀ γ, DifferentialFormsRep D j ρi U k γ ((R j ρi U g k).symm v) = (R j ρi U g k).symm v) ↔
      ∀ γ, DifferentialFormsRep D j ρi (cj g U) k γ v = v := by
  rw [← R_inv, Equiv.apply_symm_apply]

theorem R_lin {k : ℕ} (t : ℂ) (v v' : Om D j ρi U k) :
    R j ρi U g k (t • v + v') = t • R j ρi U g k v + R j ρi U g k v' := by
  apply Subtype.ext
  ext X x
  rfl

theorem R_symm_lin {k : ℕ} (t : ℂ) (v v' : Om D j ρi (cj g U) k) :
    (R j ρi U g k).symm (t • v + v') = t • (R j ρi U g k).symm v + (R j ρi U g k).symm v' := by
  rw [Equiv.symm_apply_eq, R_lin, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem R_eq_zero {k : ℕ} (v : Om D j ρi U k) : R j ρi U g k v = 0 ↔ v = 0 := by
  have e : R j ρi U g k 0 = 0 := Subtype.ext (by ext X x; rfl)
  rw [← e, Equiv.apply_eq_iff_eq]

variable (U g) in
def transportedDifferential (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (n : ℕ) (v : Om D j ρi (cj g U) n) :
    Om D j ρi (cj g U) (n + 1) :=
  R j ρi U g (n + 1) (d n ((R j ρi U g n).symm v))

theorem isChevalleyEilenberg_translated_differential {σ : Representation ℂ (GL (Fin D.N) D.K) V} (hext : IsArchimedeanExtension D j σ ρi)
    {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)} (hd : IsChevalleyEilenbergOnForms D j ρi U d) :
    IsChevalleyEilenbergOnForms D j ρi (cj g U) (transportedDifferential U g d) := by
  intro n w X x ℓ
  obtain ⟨v, rfl⟩ := (R j ρi U g n).surjective w
  rw [transportedDifferential, Equiv.symm_apply_apply, R_val, R_val, Fr_apply, hd n v X _ ℓ]
  rw [ArtinGaloisProofs.CochainHeckeDifferential.chevalleyEilenbergValue_sum_translates D j σ ρi hext U ({()} : Finset Unit) (fun _ => adelicOfFinitePart D g)
    (fun _ => ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D g) n v.1 v.2 (Fr g n v.1) (fun Z y => by simp [Fr_apply]) X ℓ x]
  simp

theorem dR_eq_zero_iff {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)} {n : ℕ} (v : Om D j ρi (cj g U) n) :
    transportedDifferential U g d n v = 0 ↔ d n ((R j ρi U g n).symm v) = 0 := R_eq_zero _

theorem hkRel_of_formRightTranslation {t : FiniteAdelicGL₁₁ D} {k : ℕ} {v v' : Alt D V k} (hv : v ∈ Om D j ρi U k)
    (h : IsHeckeImageCochain D (cj g U) (g * t * g⁻¹) (Fr g k v) (Fr g k v')) : IsHeckeImageCochain D U t v v' := by
  intro X x
  have e : v' X x = Fr g k v' X (x * adelicOfFinitePart D g⁻¹) := by
    rw [Fr_apply, mul_assoc, ← finA_mul, inv_mul_cancel, finA_one, mul_one]
  rw [e, h X (x * adelicOfFinitePart D g⁻¹)]
  rw [← finsum_orbit_conj U g t (fun a => v X (x * adelicOfFinitePart D a)) fun u hu a => by
    show v X (x * adelicOfFinitePart D (a * u)) = v X (x * adelicOfFinitePart D a)
    rw [finA_mul, ← mul_assoc]
    exact hv.2.2.1 X u hu _ _ (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D u)]
  refine finsum_congr fun q => finsum_congr fun _ => ?_
  show v X (x * adelicOfFinitePart D g⁻¹ * adelicOfFinitePart D (Quotient.out q) * adelicOfFinitePart D g) = _
  rw [finA_mul, finA_mul, mul_assoc, mul_assoc, mul_assoc]

end ArtinGaloisProofs.HarmonicImageLevelReduction
