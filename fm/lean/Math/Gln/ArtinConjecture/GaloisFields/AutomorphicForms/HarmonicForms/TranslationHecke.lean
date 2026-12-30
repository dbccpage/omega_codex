import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOnCohomology
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOfCuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.HeckeEquivariant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassInjectivity
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem inf_commute (s : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) (hh : ∀ a b, (h.val a b).2 = if a = b then 1 else 0) :
    h * ArtinGaloisProofs.LevelConjugation₂.finG D s = ArtinGaloisProofs.LevelConjugation₂.finG D s * h := by
  have hs := ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D s
  have e1 : Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K))
      (ArtinGaloisProofs.LevelConjugation₂.finG D s) = 1 :=
    Units.ext (Matrix.ext fun a b => ((hs a b).1).trans (Matrix.one_apply).symm)
  have e2 : Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K)) h = 1 :=
    Units.ext (Matrix.ext fun a b => (hh a b).trans (Matrix.one_apply).symm)
  refine Units.ext (Matrix.ext fun a b => Prod.ext ?_ ?_)
  · have e : Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K))
        (h * ArtinGaloisProofs.LevelConjugation₂.finG D s) = Matrix.GeneralLinearGroup.map (RingHom.fst _ _) (ArtinGaloisProofs.LevelConjugation₂.finG D s * h) := by
      refine (map_mul _ h _).trans (((congrArg _ e1).trans (mul_one _)).trans (Eq.symm ?_))
      exact (map_mul _ _ h).trans ((congrArg (· * _) e1).trans (one_mul _))
    exact congrArg (fun q : GL (Fin D.N) (InfiniteAdeleRing D.K) => q.val a b) e
  · have e : Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K))
        (h * ArtinGaloisProofs.LevelConjugation₂.finG D s) = Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (ArtinGaloisProofs.LevelConjugation₂.finG D s * h) := by
      refine (map_mul _ h _).trans (((congrArg (· * _) e2).trans (one_mul _)).trans (Eq.symm ?_))
      exact (map_mul _ _ h).trans ((congrArg _ e2).trans (mul_one _))
    exact congrArg (fun q : GL (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) => q.val a b) e

theorem finA_eq_levelConjugation_finG (u : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D u = ArtinGaloisProofs.LevelConjugation₂.finG D u :=
  ArtinGaloisProofs.LevelConjugation₂.fin_uniq D (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D u⟩) (ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D u)

def T (s : FiniteAdelicGL₁₁ D) (k : ℕ) : Alt D V k →ₗ[ℂ] Alt D V k where
  toFun ω := (LinearMap.funLeft ℂ V (fun x : RamanujanSelberg.G D.K D.N => x * ArtinGaloisProofs.LevelConjugation₂.finG D s)).compAlternatingMap ω
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

theorem T_apply (s : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    T (V := V) D s k ω X x = ω X (x * ArtinGaloisProofs.LevelConjugation₂.finG D s) := rfl

theorem T_right {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) {k : ℕ} (ω : Alt D V k)
    (hω : ∀ X, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → ω X (x * h) = ω X x) (X : Fin k → ComplexLieAlgebraCoordinates D) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U')
    (h x : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) : T (V := V) D s k ω X (x * h) = T (V := V) D s k ω X x := by
  rw [ArtinGaloisProofs.LevelConjugation₂.fin_uniq D hh (ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D u), T_apply, T_apply]
  have := hω X _ (hs u hu) _ (x * ArtinGaloisProofs.LevelConjugation₂.finG D s) (ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D _)
  simpa [map_mul, map_inv, mul_assoc] using this

theorem translation_unitaryCompact (s : FiniteAdelicGL₁₁ D) {k : ℕ} (ω : Alt D V k)
    (hω : ∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ X x, ω (fun m => ad D κ (X m)) x = ρi κ (ω X (x * h)))
    (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hκ : InUnitaryCompactSubgroup D κ) (h : RamanujanSelberg.G D.K D.N) (hh : IsInfK D j κ h)
    (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    T (V := V) D s k ω (fun m => ad D κ (X m)) x = ρi κ (T (V := V) D s k ω X (x * h)) := by
  rw [T_apply, T_apply, hω κ hκ h hh, mul_assoc x h, inf_commute D s h hh.1, ← mul_assoc]

theorem ex_commute (s : FiniteAdelicGL₁₁ D) (Y : RealLieAlgebraCoordinates D j) :
    ArtinGalois.HarmonicFormComparison.ex D j Y * ArtinGaloisProofs.LevelConjugation₂.finG D s = ArtinGaloisProofs.LevelConjugation₂.finG D s * ArtinGalois.HarmonicFormComparison.ex D j Y :=
  inf_commute D s _ (ArtinGaloisProofs.DeRhamAugmentation₂.ex_spec D j Y).1

theorem T_mem {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) {k : ℕ} {ω : Alt D V k}
    (hω : ω ∈ Om D j ρi U k) : T (V := V) D s k ω ∈ Om D j ρi U' k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, T_right D s hs ω hω.2.2.1, translation_unitaryCompact D j ρi s ω hω.2.2.2⟩
  · funext x
    rw [T_apply, hω.1 X hX]
    rfl
  · have := hω.2.1 X ℓ (x * ArtinGaloisProofs.LevelConjugation₂.finG D s)
    simp only [T_apply, mul_assoc, ex_commute]
    simpa [mul_assoc] using this

def FormTranslationMap {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) (k : ℕ) :
    Om D j ρi U k →ₗ[ℂ] Om D j ρi U' k :=
  (T (V := V) D s k).restrict fun _ hω => T_mem D j ρi s hs hω

theorem coe_formTranslationMap {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) (k : ℕ) (v : Om D j ρi U k) :
    (FormTranslationMap D j ρi s hs k v : Alt D V k) = T (V := V) D s k (v : Alt D V k) := rfl

theorem formTranslationMap_formTranslationMap {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s s' : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U)
    (hs' : ∀ u ∈ U, s'⁻¹ * u * s' ∈ U') (h : s' * s = 1) (k : ℕ) (v : Om D j ρi U k) :
    FormTranslationMap D j ρi s' hs' k (FormTranslationMap D j ρi s hs k v) = v := by
  refine Subtype.ext ?_
  ext X x
  rw [coe_formTranslationMap, coe_formTranslationMap, T_apply, T_apply, mul_assoc, ← map_mul, h, map_one, mul_one]

theorem formTranslationMap_differentialFormsRep {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) (k : ℕ)
    (γ : GL (Fin D.N) D.K) (v : Om D j ρi U k) :
    FormTranslationMap D j ρi s hs k (DifferentialFormsRep D j ρi U k γ v) = DifferentialFormsRep D j ρi U' k γ (FormTranslationMap D j ρi s hs k v) := by
  refine Subtype.ext ?_
  ext X x
  exact congrArg ((v : Alt D V k) X) (mul_assoc _ _ _).symm

theorem differentialFormsRep_formTranslationMap_fixed {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) (k : ℕ) (v : Om D j ρi U k)
    (hv : ∀ γ, DifferentialFormsRep D j ρi U k γ v = v) (γ : GL (Fin D.N) D.K) :
    DifferentialFormsRep D j ρi U' k γ (FormTranslationMap D j ρi s hs k v) = FormTranslationMap D j ρi s hs k v := by
  rw [← formTranslationMap_differentialFormsRep, hv]

theorem dC_right_translate_finite (s : FiniteAdelicGL₁₁ D) (F : RamanujanSelberg.G D.K D.N → ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => F (y * ArtinGaloisProofs.LevelConjugation₂.finG D s)) Z x = dC D j F Z (x * ArtinGaloisProofs.LevelConjugation₂.finG D s) := by
  simp only [dC, rightDerivative₃, mul_assoc, ex_commute]

theorem pairT_T (s : FiniteAdelicGL₁₁ D) : ∀ (k : ℕ) (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N),
    chevalleyEilenbergPairTerm D k (T (V := V) D s k ω) X x = chevalleyEilenbergPairTerm D k ω X (x * ArtinGaloisProofs.LevelConjugation₂.finG D s)
  | 0, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k + 1, ω, X, x => by simp [chevalleyEilenbergPairTerm, T_apply]

theorem diagonalChevalleyEilenbergValue_T (s : FiniteAdelicGL₁₁ D) (k : ℕ) (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi k (T (V := V) D s k ω) X ℓ x = diagonalChevalleyEilenbergValue D j ρi k ω X ℓ (x * ArtinGaloisProofs.LevelConjugation₂.finG D s) := by
  simp only [diagonalChevalleyEilenbergValue, pairT_T, T_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dC_right_translate_finite D j s (fun y => ℓ (ω (Fin.removeNth i X) y))]

theorem isChevalleyEilenberg_translate {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (s s' : FiniteAdelicGL₁₁ D) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U)
    (hs' : ∀ u ∈ U, s'⁻¹ * u * s' ∈ U') (h : s * s' = 1) (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1))
    (hd : IsChevalleyEilenbergOnForms D j ρi U d) : IsChevalleyEilenbergOnForms D j ρi U' fun n v => FormTranslationMap D j ρi s hs (n + 1) (d n (FormTranslationMap D j ρi s' hs' n v)) := by
  intro n v X x ℓ
  rw [coe_formTranslationMap, T_apply, hd n _ X _ ℓ, coe_formTranslationMap, diagonalChevalleyEilenbergValue_T, mul_assoc, ← map_mul, h, map_one, mul_one]

theorem T_mem_coch1 {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite) (s : FiniteAdelicGL₁₁ D)
    (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) (hs1 : ∀ w ∉ S, comp D s w = 1) (φ : RamanujanSelberg.G D.K D.N → ℂ) {k : ℕ}
    {ω : Alt D V k} (hω : ω ∈ HorizontalCochains D j ρi U φ k) : T (V := V) D s k ω ∈ HorizontalCochains D j ρi U' φ k := by
  obtain ⟨hc, hz⟩ := hω
  refine ⟨⟨fun X hX => ?_, fun X ℓ => ?_, T_right D s hs ω hc.2.2.1, translation_unitaryCompact D j ρi s ω hc.2.2.2⟩, fun X m c hm => ?_⟩
  · funext x
    rw [T_apply, hc.1 X hX]
    rfl
  · exact ArtinGaloisProofs.LevelConjugation₂.right_stability D S hS φ s (fun w hw => Units.ext (hs1 w hw)) (fun _ _ => ArtinGaloisProofs.LevelConjugation₂.finiteAdelicGL_ext₃ D) (hc.2.1 X ℓ)
  · funext x
    rw [T_apply, hz X m c hm]
    rfl

theorem hkRel_T {U : Subgroup (FiniteAdelicGL₁₁ D)} (g t : FiniteAdelicGL₁₁ D) {k : ℕ} (v v' : Alt D V k)
    (hv : ∀ X, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → T (V := V) D g⁻¹ k v X (x * h) = T (V := V) D g⁻¹ k v X x)
    (h : IsHeckeImageCochain D (ArtinGaloisProofs.HeckeLevelConjugation.cj g U) (g * t * g⁻¹) v v') : IsHeckeImageCochain D U t (T (V := V) D g⁻¹ k v) (T (V := V) D g⁻¹ k v') := by
  intro X x
  rw [T_apply, h]
  have key := ArtinGaloisProofs.HeckeLevelConjugation.finsum_orbit_conj U g t (fun r => T (V := V) D g⁻¹ k v X (x * adelicOfFinitePart D r)) fun u hu a => by
    rw [finA_eq_levelConjugation_finG, finA_eq_levelConjugation_finG, map_mul, ← mul_assoc]
    exact hv X u hu _ _ (ArtinGaloisProofs.LevelConjugation₂.isFinPart_finitePartLift D u)
  rw [← key]
  refine finsum_congr fun q => finsum_congr fun _ => ?_
  simp only [T_apply, finA_eq_levelConjugation_finG, map_mul, map_inv]
  group

end ArtinGaloisProofs.HarmonicClassInjectivity
