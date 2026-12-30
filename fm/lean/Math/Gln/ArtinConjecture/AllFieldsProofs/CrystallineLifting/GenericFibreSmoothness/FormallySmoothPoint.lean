import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FormallySmoothPoint
open IsLocalRing
open scoped TensorProduct

def ALifts (E S : Type) [Field E] [CommRing S] [Algebra E S] : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [IsLocalRing B] [IsArtinianRing B] [Module.Finite E B]
    [CommRing C] [Algebra E C] [IsLocalRing C] [IsArtinianRing C] [Module.Finite E C] (φ : B →ₐ[E] C),
    Function.Surjective φ → ∀ f : S →ₐ[E] C, ∃ f' : S →ₐ[E] B, φ.comp f' = f

section
variable {E S L : Type} [Field E] [Field L] [Algebra E L] [CommRing S] [Algebra E S]

def coord (φ : L →ₗ[E] E) : L ⊗[E] S →ₗ[E] S :=
  (TensorProduct.lid E S).toLinearMap.comp (φ.rTensor S)

theorem coord_tmul (φ : L →ₗ[E] E) (l : L) (s : S) : coord φ (l ⊗ₜ[E] s) = φ l • s := by
  simp [coord]

theorem coord_mul (φ : L →ₗ[E] E) (z : L ⊗[E] S) (a : S) :
    coord φ (z * (1 ⊗ₜ[E] a)) = coord φ z * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l s => simp [coord_tmul]
  | add u v hu hv => simp [add_mul, hu, hv]

theorem point_coord {ι : Type} [Fintype ι] (b : Module.Basis ι E L) (x : S →ₐ[E] L) (z : L ⊗[E] S) :
    Algebra.TensorProduct.lift (AlgHom.id L L) x (fun _ _ => Commute.all _ _) z
      = ∑ i, b i * x (coord (b.coord i) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l s =>
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, coord_tmul, map_smul, Algebra.mul_smul_comm]
    rw [Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm, ← Finset.sum_mul]
    simp [Module.Basis.coord_apply, b.sum_repr]
  | add u v hu hv => simp [hu, hv, mul_add, Finset.sum_add_distrib]

theorem ps_of_point [FiniteDimensional E L] [IsLocalRing S] [IsNoetherianRing S]
    (x : S →ₐ[E] L) (hx : ∀ s, x s ≠ 0 → IsUnit s) (hS : ALifts E S) :
    ∃ (d : ℕ) (ψ : S →+* MvPowerSeries (Fin d) L), Function.Injective ψ ∧
      ∀ a, MvPowerSeries.constantCoeff (ψ a) = x a := by
  classical
  let xT : L ⊗[E] S →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) x (fun _ _ => Commute.all _ _)
  have := RingHom.ker_isPrime xT
  let M := (RingHom.ker xT).primeCompl
  let A := Localization.AtPrime (RingHom.ker xT)
  have : Module.Finite S (S ⊗[E] L) := inferInstance
  have : IsNoetherianRing (S ⊗[E] L) := IsNoetherianRing.of_finite S _
  have : IsNoetherianRing (L ⊗[E] S) :=
    isNoetherianRing_of_ringEquiv (S ⊗[E] L) (Algebra.TensorProduct.comm E S L).toRingEquiv
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing M A inferInstance
  have hu : ∀ y : M, IsUnit (xT y) := fun y => IsUnit.mk0 _ y.2
  let xA : A →ₐ[L] L := IsLocalization.liftAlgHom (f := xT) hu
  have hxA : ∀ z, xA (algebraMap _ A z) = xT z := fun z => IsLocalization.lift_eq hu z
  let inc : S →+* A := (algebraMap (L ⊗[E] S) A).comp Algebra.TensorProduct.includeRight.toRingHom
  have hL : LiftingRingComputation.Lifts L A := fun B C _ _ _ _ hB hC φ hφ g => by
    let : Algebra E B := ((algebraMap L B).comp (algebraMap E L)).toAlgebra
    let : Algebra E C := ((algebraMap L C).comp (algebraMap E L)).toAlgebra
    have : IsScalarTower E L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower E L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hB.1
    have := hB.2.1
    have := hC.1
    have := hC.2.1
    have : Module.Finite E B := Module.Finite.trans L B
    have : Module.Finite E C := Module.Finite.trans L C
    have : IsArtinianRing B := IsArtinianRing.of_finite E B
    have : IsArtinianRing C := IsArtinianRing.of_finite E C
    let gT : L ⊗[E] S →ₐ[L] C := g.comp (IsScalarTower.toAlgHom L _ A)
    obtain ⟨f', hf⟩ := hS B C (φ.restrictScalars E) hφ
      ((gT.restrictScalars E).comp Algebra.TensorProduct.includeRight)
    let fT : L ⊗[E] S →ₐ[L] B :=
      Algebra.TensorProduct.lift (Algebra.ofId L B) f' (fun _ _ => Commute.all _ _)
    have hT : φ.comp fT = gT := by
      refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun s => ?_)
      simpa [fT] using AlgHom.congr_fun hf s
    have := IsLocalHom.of_surjective (φ : B →+* C) hφ
    have hB' : ∀ y : M, IsUnit (fT y) := fun y => (isUnit_map_iff (φ : B →+* C) _).1 (by
      rw [show (φ : B →+* C) (fT y) = gT y from AlgHom.congr_fun hT y]
      exact (IsLocalization.map_units A y).map g)
    exact ⟨IsLocalization.liftAlgHom (f := fT) hB', AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext M (RingHom.ext fun z => (congrArg φ (IsLocalization.lift_eq hB' z)).trans
        (AlgHom.congr_fun hT z)))⟩
  obtain ⟨n, r, hr, hi⟩ := LiftingRingComputation.exists_gens xA (maximalIdeal A).fg_of_isNoetherianRing
  obtain ⟨F, hF, -⟩ := PolarisedDeformation.ca2.ps_of_lifts xA hL hr hi
  refine ⟨n, (F : A →+* MvPowerSeries (Fin n) L).comp inc, hF.comp ?_, fun a => ?_⟩
  · refine (injective_iff_map_eq_zero inc).2 fun a ha => ?_
    obtain ⟨z, hz⟩ := (IsLocalization.map_eq_zero_iff M A _).1 ha
    let b := Module.finBasis E L
    have hz0 : ∃ i, x (coord (b.coord i) (z : L ⊗[E] S)) ≠ 0 := by
      by_contra h
      push Not at h
      exact z.2 ((point_coord b x _).trans (Finset.sum_eq_zero fun i _ => by simp [h i]))
    obtain ⟨i, hi⟩ := hz0
    refine (hx _ hi).mul_right_eq_zero.1 ?_
    rw [← coord_mul]
    exact (congrArg (coord (b.coord i)) hz).trans (map_zero _)
  · let y : A →ₐ[L] L :=
      { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) L →+* L).comp (F : A →+* MvPowerSeries (Fin n) L) with
        commutes' := fun c => by
          change MvPowerSeries.constantCoeff (F (algebraMap L A c)) = c
          rw [AlgHom.commutes]
          simp [MvPowerSeries.algebraMap_apply] }
    have hk : ∀ w : A →ₐ[L] L, RingHom.ker w = maximalIdeal A := fun w =>
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective w fun c => ⟨algebraMap L A c, w.commutes c⟩)
    have key : y (inc a) = xA (inc a) := by
      have h1 : inc a - algebraMap L A (xA (inc a)) ∈ RingHom.ker xA := by simp
      rw [hk, ← hk y, RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at h1
      exact h1
    exact key.trans ((hxA _).trans (by simp [xT]))

end
end ArtinAllFieldsProofs.FormallySmoothPoint
