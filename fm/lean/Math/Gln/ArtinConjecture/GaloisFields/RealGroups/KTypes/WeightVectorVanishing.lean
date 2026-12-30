import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.MatrixCoefficientsFinite
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeCochainVanishing
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.PositiveRootIndex
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem fun_zero (ℓ : Module.Dual ℂ V) :
    (fun x : RamanujanSelberg.G D.K D.N => ℓ ((0 : RamanujanSelberg.G D.K D.N → V) x)) = 0 := by
  funext x; simp

theorem kill_wt {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (φ : RamanujanSelberg.G D.K D.N → ℂ) {i : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V))
    (hω : ω ∈ Coch D j ρi U φ i) (ν : (D.K →+* ℂ) → Fin D.N → ℤ) (E : (RamanujanSelberg.G D.K D.N → ℂ) →ₗ[ℂ] Y)
    (hE1 : ∀ F ∈ MM D ω, ∀ k h, InCompactTorus D k → IsInfK D j k h →
      E (fun x => F (x * h)) = CompactTorusCharacter D j (SumPositiveRoots D + ν) k • E F)
    (H : ∀ (X : Fin i → WeightBasisIndex₂ D j) (ν' : (D.K →+* ℂ) → Fin D.N → ℤ) (ℓ : Module.Dual ℂ V), HasDualTorusWeight D j ρi ν' ℓ →
      Function.Injective X → (∀ ι, Phi D j ι → (∑ m, rootWeightOfIndex D j (X m)) ι + ν' ι = SumPositiveRoots D ι + ν ι) →
      ∀ x, ℓ (ω (fun m => pv D j (X m)) x) = 0)
    (ν' : (D.K →+* ℂ) → Fin D.N → ℤ) (ℓ : Module.Dual ℂ V) (hℓ : HasDualTorusWeight D j ρi ν' ℓ) (X : Fin i → ComplexLieAlgebraCoordinates D) :
    E (fun x => ℓ (ω X x)) = 0 := by
  let ψ : ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] Y := (E ∘ₗ LinearMap.compLeft ℓ (RamanujanSelberg.G D.K D.N)).compAlternatingMap ω
  have hψ : ∀ X, ψ X = E (fun x => ℓ (ω X x)) := fun X => rfl
  suffices hz : ψ = 0 by rw [← hψ, hz]; rfl
  apply alt_zero ψ _ (span_all D j)
  intro X hX
  rw [hψ]
  by_cases hK : ∃ m, X m ∈ {Y : ComplexLieAlgebraCoordinates D | ∀ ι, Y (cj D ι) = Y ι}
  · obtain ⟨m, hm⟩ := hK
    rw [hω.1 X ⟨m, hm⟩, fun_zero, map_zero]
  · push Not at hK
    have hP : ∀ m, ∃ p, pv D j p = X m := fun m => (hX m).resolve_left (hK m)
    choose P hPe using hP
    have hXP : X = fun m => pv D j (P m) := funext fun m => (hPe m).symm
    rw [hXP]
    by_cases hinj : Function.Injective P
    · by_cases hw : ∀ ι, Phi D j ι → (∑ m, rootWeightOfIndex D j (P m)) ι + ν' ι = SumPositiveRoots D ι + ν ι
      · have e0 : (fun x => ℓ (ω (fun m => pv D j (P m)) x)) = 0 := funext (H P ν' ℓ hℓ hinj hw)
        rw [e0, map_zero]
      · push Not at hw
        obtain ⟨ι0, h0, hne⟩ := hw
        obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hne
        have hAB : ∑ m, rootWeightOfIndex D j (P m) ι0 a0 + ν' ι0 a0 ≠ SumPositiveRoots D ι0 a0 + ν ι0 a0 := by
          simpa [Finset.sum_apply] using ha0
        obtain ⟨t, ht1, htne⟩ := t_choice _ (sub_ne_zero.2 hAB)
        have ht0 : t ≠ 0 := by intro h; simp [h] at ht1
        have hk : InCompactTorus D (testTorusElement D ι0 a0 t ht0) := inCompactTorus_kT D ι0 a0 t ht1
        obtain ⟨h, hh⟩ := exists_adele_infiniteCoordinate D j (testTorusElement D ι0 a0 t ht0) hk.1
        have hFM := dual_apply_mem_coefficientSpan D ω (fun m => pv D j (P m)) ℓ
        have hshift : (fun x => (fun y => ℓ (ω (fun m => pv D j (P m)) y)) (x * h)) =
            t ^ (∑ m, rootWeightOfIndex D j (P m) ι0 a0 + ν' ι0 a0) • (fun y => ℓ (ω (fun m => pv D j (P m)) y)) := by
          funext x
          have h1 := hω.2.2.2 _ hk.1 h hh (fun m => pv D j (P m)) x
          simp only [ad_testTorus_weightVector D j ι0 h0 a0 t ht0] at h1
          have e3 := ω.toMultilinearMap.map_smul_univ
            (fun m => CompactTorusCharacter D j (rootWeightOfIndex D j (P m)) (testTorusElement D ι0 a0 t ht0)) (fun m => pv D j (P m))
          simp only [AlternatingMap.coe_multilinearMap] at e3
          rw [e3] at h1
          have h2 := congrArg (ρi (testTorusElement D ι0 a0 t ht0)⁻¹) h1
          rw [rho_inv] at h2
          show ℓ (ω _ (x * h)) = _
          rw [← h2]
          have hl := LinearMap.congr_fun (hℓ _ hk)
            (((∏ m, CompactTorusCharacter D j (rootWeightOfIndex D j (P m)) (testTorusElement D ι0 a0 t ht0)) • ω (fun m => pv D j (P m))) x)
          rw [LinearMap.comp_apply] at hl
          rw [hl]
          simp only [LinearMap.smul_apply, Pi.smul_apply, map_smul, smul_eq_mul, compactTorusCharacter_kT D j ι0 h0 a0 t ht0]
          rw [prod_zpow_sum _ t ht0, zpow_add₀ ht0]
          ring
        have hE := hE1 _ hFM _ h hk hh
        rw [hshift, map_smul, compactTorusCharacter_kT D j ι0 h0 a0 t ht0] at hE
        have hne2 : t ^ (∑ m, rootWeightOfIndex D j (P m) ι0 a0 + ν' ι0 a0) ≠ t ^ (SumPositiveRoots D ι0 a0 + ν ι0 a0) := by
          have := htne (SumPositiveRoots D ι0 a0 + ν ι0 a0)
          rwa [add_sub_cancel] at this
        have hz : (t ^ (∑ m, rootWeightOfIndex D j (P m) ι0 a0 + ν' ι0 a0) - t ^ (SumPositiveRoots D ι0 a0 + ν ι0 a0)) •
            E (fun y => ℓ (ω (fun m => pv D j (P m)) y)) = 0 := by
          rw [sub_smul, hE]
          simp
        exact (smul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hne2)
    · have e0 : ω (fun m => pv D j (P m)) = 0 :=
        ω.map_eq_zero_of_not_injective _ (fun hi => hinj (Function.Injective.of_comp (f := pv D j) hi))
      rw [e0, fun_zero, map_zero]

theorem core (hP : CuspidalCohomologyHypothesesFlath) (hPi : PiFrob) (hD : DualSpannedByWeights) : CochainVanishingTopWeight := by
  intro B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE ν hν i ω hω H
  obtain ⟨hfin, hspan⟩ := hD D j wt σ ρi hwt hext
  obtain ⟨Y, _, _, E, hE1, hE2⟩ := hPi hP D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE ν hν
  have hKt := isKFiniteLevelSubspace_MM D j ρi U _ ω hω
  have hkill : ∀ ℓ : Module.Dual ℂ V, ∀ X, E (fun x => ℓ (ω X x)) = 0 := by
    intro ℓ
    have hℓ : ℓ ∈ Submodule.span ℂ {ℓ : Module.Dual ℂ V | ∃ e, HasDualTorusWeight D j ρi e ℓ} := by
      rw [hspan]; trivial
    induction hℓ using Submodule.span_induction with
    | mem ℓ hℓ =>
      obtain ⟨e, he⟩ := hℓ
      exact kill_wt D j ρi U _ ω hω ν E (fun F hF => hE1 _ hKt F hF) H e ℓ he
    | zero =>
      intro X
      have e0 : (fun x => (0 : Module.Dual ℂ V) (ω X x)) = 0 := by funext x; rfl
      rw [e0, map_zero]
    | add ℓ1 ℓ2 _ _ h1 h2 =>
      intro X
      have e0 : (fun x => (ℓ1 + ℓ2) (ω X x)) = (fun x => ℓ1 (ω X x)) + (fun x => ℓ2 (ω X x)) := rfl
      rw [e0, map_add, h1, h2, add_zero]
    | smul c ℓ1 _ h1 =>
      intro X
      have e0 : (fun x => (c • ℓ1) (ω X x)) = c • (fun x => ℓ1 (ω X x)) := rfl
      rw [e0, map_smul, h1, smul_zero]
  have hbot : MM D ω = ⊥ := hE2 _ hKt (fun F hF => by
    refine Submodule.iSup_induction (fun X => LinearMap.range (DualToCoefficientFunction D (ω X))) (motive := fun F => E F = 0)
      hF ?_ (map_zero E) ?_
    · intro X F hF
      obtain ⟨ℓ, rfl⟩ := hF
      exact hkill ℓ X
    · intro F G hF hG
      rw [map_add, hF, hG, add_zero])
  ext X x
  show ω X x = 0
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  have hm := dual_apply_mem_coefficientSpan D ω X ℓ
  rw [hbot, Submodule.mem_bot] at hm
  exact congrFun hm x

end ArtinGaloisProofs.KTypeCochainVanishing
