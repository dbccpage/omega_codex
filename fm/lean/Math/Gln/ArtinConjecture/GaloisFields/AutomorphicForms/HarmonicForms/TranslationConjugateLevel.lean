import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.CompactSubgroupConjugate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOnCohomology
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOfCuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.OrbitShift
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosednessLevelReduction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def FiniteAdeleTranslate {V : Type} [AddCommGroup V] [Module ℂ V] (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) : Alt D V k :=
  (LinearMap.funLeft ℂ V (fun x : RamanujanSelberg.G D.K D.N => x * adelicOfFinitePart D g)).compAlternatingMap ω

theorem finiteAdeleTranslate_apply {V : Type} [AddCommGroup V] [Module ℂ V] (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) : FiniteAdeleTranslate D g k ω X x = ω X (x * adelicOfFinitePart D g) := rfl

theorem finA_mul (g g' : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D g * adelicOfFinitePart D g' = adelicOfFinitePart D (g * g') :=
  ArtinGaloisProofs.LevelConjugation₂.fin_uniq D ((ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D _ _).2
    ⟨by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift, mul_one], by simp only [map_mul, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift]⟩)
    (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D _)

theorem finA_one : adelicOfFinitePart D (1 : FiniteAdelicGL₁₁ D) = 1 :=
  ArtinGaloisProofs.LevelConjugation₂.fin_uniq D (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D _) ((ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D _ _).2 ⟨map_one _, map_one _⟩)

theorem mul_finA_inv_mul_finA (g : FiniteAdelicGL₁₁ D) (x : RamanujanSelberg.G D.K D.N) : x * adelicOfFinitePart D g⁻¹ * adelicOfFinitePart D g = x := by
  rw [mul_assoc, finA_mul, inv_mul_cancel, finA_one, mul_one]

theorem finA_eq_finG (g : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D g = ArtinGaloisProofs.LevelConjugation₂.finG D g :=
  ArtinGaloisProofs.LevelConjugation₂.fin_uniq D (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D g) (ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D g)

theorem shift_fin {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (hU : ∀ u ∈ U', g⁻¹ * u * g ∈ U) {W : Type}
    (F : RamanujanSelberg.G D.K D.N → W) (hF : ∀ u ∈ U, ∀ h x, IsFinPartA D u h → F (x * h) = F x)
    (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U') (h x : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) :
    F (x * h * adelicOfFinitePart D g) = F (x * adelicOfFinitePart D g) := by
  obtain ⟨hi, hf⟩ := (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D u h).1 hh
  have hz : IsFinPartA D (g⁻¹ * u * g) ((adelicOfFinitePart D g)⁻¹ * h * adelicOfFinitePart D g) :=
    (ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D _ _).2 ⟨by simp only [map_mul, map_inv, ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift, hi, inv_one, one_mul],
      by simp only [map_mul, map_inv, ArtinGaloisProofs.CochainHeckeDifferential.finitePart_finiteAdelicLift, hf]⟩
  have e : x * h * adelicOfFinitePart D g = x * adelicOfFinitePart D g * ((adelicOfFinitePart D g)⁻¹ * h * adelicOfFinitePart D g) := by group
  rw [e]
  exact hF _ (hU u hu) _ _ hz

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem right_translate_ad_equivariant (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k)
    (hω : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ X x, ω (fun m => ad D κ (X m)) x = ρi κ (ω X (x * h)))
    (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D κ) (h : RamanujanSelberg.G D.K D.N) (hh : IsInfK D j κ h)
    (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    FiniteAdeleTranslate D g k ω (fun m => ad D κ (X m)) x = ρi κ (FiniteAdeleTranslate D g k ω X (x * h)) := by
  have h1 : adelicFinitePart D h = 1 := (ArtinGaloisProofs.CochainHeckeDifferential.finOne_iff D h).1 hh.1
  rw [finiteAdeleTranslate_apply, finiteAdeleTranslate_apply, hω κ hk h hh X, mul_assoc, mul_assoc,
    ArtinGaloisProofs.CochainHeckeDifferential.comm_parts D h1 (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _)]

theorem right_translate_mem_Om {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (hU : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (k : ℕ) (ω : Alt D V k)
    (hω : ω ∈ Om D j ρi U k) : FiniteAdeleTranslate D g k ω ∈ Om D j ρi U' k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, right_translate_ad_equivariant D j ρi g k ω hω.2.2.2⟩
  · funext y
    rw [finiteAdeleTranslate_apply, hω.1 X hX]
    rfl
  · have e : (fun Y : RealLieAlgebraCoordinates D j => ℓ (FiniteAdeleTranslate D g k ω X (x * ex D j Y))) =
        fun Y => ℓ (ω X (x * adelicOfFinitePart D g * ex D j Y)) := by
      funext Y; rw [finiteAdeleTranslate_apply, ArtinGaloisProofs.CochainHeckeDifferential.ex_comm D j x _ (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _)]
    show ContDiff ℝ _ _
    rw [e]
    exact hω.2.1 X ℓ (x * adelicOfFinitePart D g)
  · exact shift_fin D g hU (ω X) (hω.2.2.1 X) u hu h x hh

theorem finiteAdeleTranslate_mem_coch {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (hU : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (S : Set (RamanujanSelberg.Pl D.K))
    (hS : S.Finite) (hg : ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1) (φ : RamanujanSelberg.G D.K D.N → ℂ) (k : ℕ) (ω : Alt D V k)
    (hω : ω ∈ Coch D j ρi U φ k) : FiniteAdeleTranslate D g k ω ∈ Coch D j ρi U' φ k := by
  refine ⟨fun X hX => ?_, fun X ℓ => ?_, fun X u hu h x hh => ?_, right_translate_ad_equivariant D j ρi g k ω hω.2.2.2⟩
  · funext y
    rw [finiteAdeleTranslate_apply, hω.1 X hX]
    rfl
  · have := ArtinGaloisProofs.LevelConjugation₂.right_stability D S hS φ g hg (fun _ _ => ArtinGaloisProofs.LevelConjugation₂.finiteAdelicGL_ext₃ D) (hω.2.1 X ℓ)
    rw [← finA_eq_finG] at this
    exact this
  · exact shift_fin D g hU (ω X) (hω.2.2.1 X) u hu h x hh

theorem dC_right_translate (g : FiniteAdelicGL₁₁ D) (F : RamanujanSelberg.G D.K D.N → ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => F (y * adelicOfFinitePart D g)) Z x = dC D j F Z (x * adelicOfFinitePart D g) := by
  have e : (fun Y : RealLieAlgebraCoordinates D j => F (x * ex D j Y * adelicOfFinitePart D g)) = fun Y => F (x * adelicOfFinitePart D g * ex D j Y) := by
    funext Y; rw [ArtinGaloisProofs.CochainHeckeDifferential.ex_comm D j x _ (ArtinGaloisProofs.CochainHeckeDifferential.adelicInfinitePart_finiteAdelicLift D _)]
  simp only [dC, rightDerivative₃, e]

theorem pairT_finiteAdeleTranslate (g : FiniteAdelicGL₁₁ D) : ∀ (k : ℕ) (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N),
    chevalleyEilenbergPairTerm D k (FiniteAdeleTranslate D g k ω) X x = chevalleyEilenbergPairTerm D k ω X (x * adelicOfFinitePart D g)
  | 0, _, _, _ => rfl
  | k' + 1, ω, X, x => by simp only [chevalleyEilenbergPairTerm, finiteAdeleTranslate_apply]

theorem diagonalChevalleyEilenbergValue_finiteAdeleTranslate (g : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V)
    (x : RamanujanSelberg.G D.K D.N) : diagonalChevalleyEilenbergValue D j ρi k (FiniteAdeleTranslate D g k ω) X ℓ x = diagonalChevalleyEilenbergValue D j ρi k ω X ℓ (x * adelicOfFinitePart D g) := by
  unfold diagonalChevalleyEilenbergValue
  rw [pairT_finiteAdeleTranslate]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [finiteAdeleTranslate_apply]
  exact congrArg (fun c => (-1 : ℂ) ^ (i : ℕ) * (c + _))
    (dC_right_translate D j g (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x)

theorem lev_conj (σ : Representation ℂ (GL (Fin D.N) D.K) V) {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hL : Lev D U Uw S) :
    ∃ (g : FiniteAdelicGL₁₁ D) (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      (∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1) ∧ (∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) ∧ Lev D U' Uw' S ∧
      (∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N) ∧ ∀ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ → GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥ := by
  obtain ⟨⟨hP, -⟩, hS, hout, hoc, htf⟩ := hL
  choose x hx using fun w : RamanujanSelberg.Pl D.K => ArtinGaloisProofs.LevelConjugation₂.exists_conj w (Uw w) (hoc w).2
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.LevelConjugation₂.exists_glue D hS.toFinset x
  have hg1 : ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1 := fun w hw => by rw [hg, if_neg (by simpa using hw)]
  let U' := U.comap (MulAut.conj g⁻¹).toMonoidHom
  let Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) := fun w =>
    (Uw w).comap (MulAut.conj (ArithmeticGroupCohomology.localComponentGL w g)⁻¹).toMonoidHom
  have mU : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U := fun u => by simp [U']
  have mW : ∀ w u, u ∈ Uw' w ↔ (ArithmeticGroupCohomology.localComponentGL w g)⁻¹ * u * ArithmeticGroupCohomology.localComponentGL w g ∈ Uw w := fun w u => by simp [Uw']
  have hcmp : ∀ (u : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) (H : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      (∃ h ∈ H, h.val = comp D u w) ↔ ArithmeticGroupCohomology.localComponentGL w u ∈ H := fun u w H =>
    ⟨fun ⟨h, hh, e⟩ => by rwa [show ArithmeticGroupCohomology.localComponentGL w u = h from Units.ext e.symm], fun h => ⟨_, h, rfl⟩⟩
  have hw1 : ∀ w ∉ S, Uw' w = Uw w := fun w hw => by
    ext u
    rw [mW, hg1 w hw, inv_one, one_mul, mul_one]
  have h : ∀ u ∈ U', g⁻¹ * u * g ∈ U := fun u hu => (mU u).1 hu
  have h' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U' := fun u hu => by
    rw [mU]
    simpa [mul_assoc] using hu
  refine ⟨g, U', Uw', hg1, mU, ⟨⟨fun u => ?_, ?_⟩, hS, fun w hw => (hw1 w hw).trans (hout w hw), fun w => ?_, ?_⟩,
    fun w => ?_, fun i => ArtinGaloisProofs.LevelConjugation₂.ge_ne D σ g h h' S hg1 A i⟩
  · rw [mU, hP]
    refine forall_congr' fun w => ?_
    rw [hcmp, hcmp, mW, map_mul, map_mul, map_inv]
  · exact hS.compl_mem_cofinite |> fun hc => Filter.mem_of_superset hc fun w hw => (hw1 w hw).trans (hout w hw)
  · have e : (Uw' w : Set (GL (Fin D.N) (w.adicCompletion D.K))) =
        ((Homeomorph.mulLeft (ArithmeticGroupCohomology.localComponentGL w g)⁻¹).trans (Homeomorph.mulRight (ArithmeticGroupCohomology.localComponentGL w g))) ⁻¹' (Uw w : Set _) := by
      ext u
      exact mW w u
    rw [e, Homeomorph.isOpen_preimage, Homeomorph.isCompact_preimage]
    exact hoc w
  · obtain ⟨w, hw⟩ := htf
    refine ⟨w, fun k hk m hm hkm => ?_⟩
    have hc : ((ArithmeticGroupCohomology.localComponentGL w g)⁻¹ * k * ArithmeticGroupCohomology.localComponentGL w g) ^ m = 1 := by
      have := conj_pow (i := m) (a := (ArithmeticGroupCohomology.localComponentGL w g)⁻¹) (b := k)
      rw [inv_inv] at this
      rw [this, hkm, mul_one, inv_mul_cancel]
    have := hw _ ((mW w k).1 hk) m hm hc
    rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this
  · by_cases hw : w ∈ S
    · intro u hu
      have := hx w _ ((mW w u).1 hu)
      rw [show ArithmeticGroupCohomology.localComponentGL w g = x w by rw [hg, if_pos (by simpa using hw)]] at this
      simpa [mul_assoc] using this
    · rw [hw1 w hw, hout w hw]

end ArtinGaloisProofs.ClosednessLevelReduction
