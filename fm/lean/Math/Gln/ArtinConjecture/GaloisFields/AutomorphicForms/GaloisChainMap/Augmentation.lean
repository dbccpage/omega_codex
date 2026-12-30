import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.Intertwiner
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section gaml
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]

def PermutedArguments {i : ℕ} (gK : D.K →+* D.K) (X : Fin i → ComplexLieAlgebraCoordinates D) : Fin i → ComplexLieAlgebraCoordinates D := fun m ι => X m (ι.comp gK)

theorem galoisTransport_apply_permutedArguments {i : ℕ} (gK : D.K →+* D.K) (Ahi : RamanujanSelberg.G D.K D.N →* RamanujanSelberg.G D.K D.N) (J : V →ₗ[ℂ] V)
    (ω : Alt D V i) (X : Fin i → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    GaloisActionOnCochains D i gK Ahi J ω X x = J (ω (PermutedArguments gK X) (Ahi x)) := rfl

theorem Xp_removeNth_comm {k : ℕ} (gK : D.K →+* D.K) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (i : Fin (k + 1)) :
    PermutedArguments gK (Fin.removeNth i X) = Fin.removeNth i (PermutedArguments gK X) := rfl

theorem Xp_cons_eq_cons_comp {k : ℕ} (gK : D.K →+* D.K) (b : ComplexLieAlgebraCoordinates D) (r : Fin k → ComplexLieAlgebraCoordinates D) :
    PermutedArguments gK (Fin.cons b r : Fin (k + 1) → ComplexLieAlgebraCoordinates D) = Fin.cons (fun ι => b (ι.comp gK)) (PermutedArguments gK r) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · rfl
  · rfl

theorem pairTerm_galoisTransport {k : ℕ} (gK : D.K →+* D.K) (Ahi : RamanujanSelberg.G D.K D.N →* RamanujanSelberg.G D.K D.N) (J : V →ₗ[ℂ] V)
    (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    chevalleyEilenbergPairTerm D k (GaloisActionOnCochains D k gK Ahi J ω) X x = J (chevalleyEilenbergPairTerm D k ω (PermutedArguments gK X) (Ahi x)) := by
  cases k with
  | zero => simp [chevalleyEilenbergPairTerm]
  | succ k' =>
    simp only [chevalleyEilenbergPairTerm, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [map_smul, galoisTransport_apply_permutedArguments, Xp_cons_eq_cons_comp]
      rfl
    · rw [map_zero]

end gaml
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section claims
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {σ : Representation ℂ (GL (Fin D.N) D.K) V} {g : DworkFamily.St.AbsGaloisRat}
  {α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K}
  {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D} {J : V →ₗ[ℂ] V} {ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
  {gK : D.K →+* D.K} {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K}

theorem dual_ext {v w : V} (h : ∀ ℓ : Module.Dual ℂ V, ℓ v = ℓ w) : v = w := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by rw [map_sub, h, sub_self]

theorem top_ne_zero' : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

theorem dR_comp_AhA (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (F0 : RamanujanSelberg.G D.K D.N → ℂ)
    (hF : ∀ z, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => F0 (z * ex D j Y))) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (fun y => F0 (AhA D g a y)) Y x = rightDerivative₃ D j F0 (PmC D j gK Y) (AhA D g a x) := by
  unfold rightDerivative₃
  have hfun : (fun Y' => F0 (AhA D g a (x * ex D j Y'))) =
      (fun Y'' => F0 (AhA D g a x * ex D j Y'')) ∘ (PmC D j gK) :=
    funext fun Y' => by simp only [Function.comp_apply, adelicAut_mul_adelicExp j hdat hA]
  have hdiff : DifferentiableAt ℝ (fun Y'' => F0 (AhA D g a x * ex D j Y'')) (PmC D j gK 0) :=
    (hF (AhA D g a x)).differentiable top_ne_zero' _
  rw [hfun, fderiv_comp 0 hdiff (PmC D j gK).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, map_zero]

theorem dC_comp_AhA (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (F0 : RamanujanSelberg.G D.K D.N → ℂ)
    (hF : ∀ z, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => F0 (z * ex D j Y))) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => F0 (AhA D g a y)) Z x = dC D j F0 (fun ι => Z (ι.comp gK)) (AhA D g a x) := by
  unfold dC
  rw [dR_comp_AhA j hdat hA F0 hF, dR_comp_AhA j hdat hA F0 hF, realCoordinatePermutationMap_apply, realCoordinatePermutationMap_apply, Pm_Y1_eq_Y1_comp, Pm_Y2_eq_Y2_comp]

theorem chevalleyEilenbergValue_galoisTransport {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (k : ℕ) (ω : Alt D V k)
    (hω : ω ∈ Om D j ρi U k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi k (GaloisActionOnCochains D k gK (AhA D g a) J ω) X ℓ x = diagonalChevalleyEilenbergValue D j ρi k ω (PermutedArguments gK X) (ℓ.comp J) (AhA D g a x) := by
  unfold diagonalChevalleyEilenbergValue
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
  · refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
    · exact dC_comp_AhA j hdat hA (fun y => (ℓ.comp J) (ω (Fin.removeNth i (PermutedArguments gK X)) y))
        (fun z => hω.2.1 _ (ℓ.comp J) z) (X i) x
    · unfold dRho
      congr 1
      funext s
      rw [galoisTransport_apply_permutedArguments, Xp_removeNth_comm, ← J_rho j hext hdat hA.1]
      rfl
  · rw [pairTerm_galoisTransport]; rfl

theorem galoisTransport_differential {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d) (k : ℕ) (ω : Om D j ρi U k)
    (h : GaloisActionOnCochains D k gK (AhA D g a) J ω ∈ Om D j ρi U k) :
    GaloisActionOnCochains D (k + 1) gK (AhA D g a) J (d k ω) = d k ⟨_, h⟩ := by
  refine AlternatingMap.ext fun X => funext fun x => dual_ext fun ℓ => ?_
  rw [galoisTransport_apply_permutedArguments]
  show (ℓ.comp J) (((d k ω : Om D j ρi U (k + 1)) : Alt D V (k + 1)) (PermutedArguments gK X) (AhA D g a x)) =
    ℓ (((d k ⟨_, h⟩ : Om D j ρi U (k + 1)) : Alt D V (k + 1)) X x)
  rw [hd, hd]
  exact (chevalleyEilenbergValue_galoisTransport j hext hdat hA k ω ω.2 X ℓ x).symm

end claims
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section claims2
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {σ : Representation ℂ (GL (Fin D.N) D.K) V} {g : DworkFamily.St.AbsGaloisRat}
  {α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K}
  {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D} {J : V →ₗ[ℂ] V} {ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
  {gK : D.K →+* D.K} {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K}

theorem galoisTransport_mem_forms {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (k : ℕ) (ω : Alt D V k)
    (hω : ω ∈ Om D j ρi U k) : GaloisActionOnCochains D k gK (AhA D g a) J ω ∈ Om D j ρi U k := by
  obtain ⟨h1, h2, h3, h4⟩ := hω
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hκ h hh X x => ?_⟩
  · obtain ⟨m, hm⟩ := hX
    funext x
    rw [galoisTransport_apply_permutedArguments, h1 (PermutedArguments gK X) ⟨m, fun ι => hm (ι.comp gK)⟩]
    simp
  · have hfun : (fun Y => ℓ (GaloisActionOnCochains D k gK (AhA D g a) J ω X (x * ex D j Y))) =
        (fun Y'' => (ℓ.comp J) (ω (PermutedArguments gK X) (AhA D g a x * ex D j Y''))) ∘ (PmC D j gK) :=
      funext fun Y => by simp only [Function.comp_apply, galoisTransport_apply_permutedArguments, adelicAut_mul_adelicExp j hdat hA, LinearMap.comp_apply]
    rw [hfun]
    exact (h2 (PermutedArguments gK X) (ℓ.comp J) (AhA D g a x)).comp (PmC D j gK).contDiff
  · rw [galoisTransport_apply_permutedArguments, galoisTransport_apply_permutedArguments, map_mul]
    exact congrArg J (h3 (PermutedArguments gK X) (Ah u) ((hdat.2.2.2.1 u).1 hu) (AhA D g a h) (AhA D g a x) (hA.2.2.2 u h hh))
  · let κ' : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => κ (ι.comp gK)
    have hκ' : InUnitaryCompactSubgroup D κ' := fun ι => hκ (ι.comp gK)
    have hf : adelicFinitePart D h = 1 := Units.ext (Matrix.ext fun p q => (hh.1 p q).trans Matrix.one_apply.symm)
    have hh' : IsInfK D j κ' (AhA D g a h) := by
      refine ⟨fun p q => ?_, fun ι => ?_⟩
      · have := congrArg (fun M : FiniteAdelicGL₁₁ D => M.val p q) (finitePart_adelicAut hdat hA h)
        rw [hf, map_one] at this
        exact this.trans Matrix.one_apply
      · rw [twistedCoord_adelicAut j hdat hA]; exact hh.2 _
    rw [galoisTransport_apply_permutedArguments, galoisTransport_apply_permutedArguments, map_mul]
    have := h4 κ' hκ' (AhA D g a h) hh' (PermutedArguments gK X) (AhA D g a x)
    rw [show PermutedArguments gK (fun m => ad D κ (X m)) = fun m => ad D κ' (PermutedArguments gK X m) from rfl, this, J_rho j hext hdat hA.1]

theorem galoisTransport_leftTranslate (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (k : ℕ) (γ : GL (Fin D.N) D.K)
    (ω : Alt D V k) : GaloisActionOnCochains D k gK (AhA D g a) J (RationalLeftTranslation D (V := V) k (α γ) ω) =
      RationalLeftTranslation D (V := V) k γ (GaloisActionOnCochains D k gK (AhA D g a) J ω) := by
  refine AlternatingMap.ext fun X => funext fun x => ?_
  show J (ω (PermutedArguments gK X) ((rationalPointsToAdelic D (α γ))⁻¹ * AhA D g a x)) = J (ω (PermutedArguments gK X) (AhA D g a ((rationalPointsToAdelic D γ)⁻¹ * x)))
  rw [map_mul, map_inv, adelicAut_rationalPointsToAdelic hdat hA]

theorem galoisTransport_augmentation {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a)
    (aug : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U → Alt D V 0) (haug : IsAug D j ρi U aug) (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) :
    aug (ψ.hom f) = GaloisActionOnCochains D 0 gK (AhA D g a) J (aug f) := by
  refine AlternatingMap.ext fun X => funext fun x => ?_
  rw [galoisTransport_apply_permutedArguments, haug, haug, hdat.2.2.2.2.2.2 f (adelicFinitePart D x), finitePart_adelicAut hdat hA]
  have : (fun ι => twistedInfiniteCoordinate D j ι (AhA D g a x))⁻¹ = fun ι => ((fun ι' => twistedInfiniteCoordinate D j ι' x)⁻¹) (ι.comp gK) :=
    funext fun ι => by rw [Pi.inv_apply, Pi.inv_apply, twistedCoord_adelicAut j hdat hA]
  rw [this, J_rho j hext hdat hA.1]

end claims2
end ArtinGaloisProofs.GaloisConjugateCochains
