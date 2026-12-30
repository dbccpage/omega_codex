import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.CompletionIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.GaloisActionOnPlaces
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GlobalUnitsDense
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain WithZero Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormOrdinary
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

theorem iso_of {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K)
    (ι : K →+* v.adicCompletion F) (hd : DenseRange ι)
    (hi : ∀ z : 𝓞 K, Valued.v (ι z) ≤ 1) (hI : ∀ z : 𝓞 K, Valued.v (ι z) < 1 ↔ z ∈ w.asIdeal)
    (hs : ∀ a : ℤᵐ⁰, ∃ x, Valued.v (ι x) = a) :
    ∃ e : w.adicCompletion K ≃+* v.adicCompletion F, Continuous e ∧ (∀ x, Valued.v (e x) = Valued.v x) ∧
      ∀ x : K, e (algebraMap K _ x) = ι x := by
  have hv := ArtinGaloisProofs.ValuedCompletionMap.val_equiv v w ι hi hI hs
  let g : WithVal (w.valuation K) →+* v.adicCompletion F := ι.comp (WithVal.equiv _).toRingHom
  have gv : ∀ x, Valued.v (g x) = Valued.v x := fun x => (hv _).trans (WithVal.val_apply_equiv _ x)
  have sK : Function.Surjective (Valued.v (R := WithVal (w.valuation K))) := fun a =>
    let ⟨x, hx⟩ := w.valuation_surjective K a; ⟨WithVal.toVal _ x, hx⟩
  have hg : Continuous g := (ArtinGaloisProofs.ValuedCompletionMap.isUniformInducing_of_valued_eq g gv sK).uniformContinuous.continuous
  let φ : w.adicCompletion K →+* v.adicCompletion F :=
    (UniformSpace.Completion.extensionHom g hg).comp
      (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom
  have hc : Continuous φ := (UniformSpace.Completion.continuous_extension).comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w)
  have hφ : ∀ x : K, φ (algebraMap K _ x) = ι x := fun x =>
    UniformSpace.Completion.extensionHom_coe g hg (WithVal.toVal _ x)
  have hv' : ∀ x, Valued.v (φ x) = Valued.v x := by
    intro x
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    refine ArtinGaloisProofs.ValuedCompletionMap.val_ext hc (HeightOneSpectrum.denseRange_algebraMap (K := K) w) ?_ x (by simpa using x0)
      (by simpa using x0)
    rintro _ ⟨y, rfl⟩
    rw [hφ, hv]
    exact (w.valuedAdicCompletion_eq_valuation' y).symm
  have hu := ArtinGaloisProofs.ValuedCompletionMap.isUniformInducing_of_valued_eq φ hv' (w.valuedAdicCompletion_surjective K)
  have cl : IsClosed (Set.range φ) := hu.isComplete_range.isClosed
  have surj : Function.Surjective φ := fun y => by
    have : closure (Set.range ι) ⊆ Set.range φ := cl.closure_subset_iff.2 (by
      rintro _ ⟨x, rfl⟩; exact ⟨_, hφ x⟩)
    exact this (hd y)
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, surj⟩, hc, hv', hφ⟩

section gal
variable {L : Fld} [NumberField L] {g : AbsGaloisRat}

def gL (hg : ∀ x ∈ L, g x ∈ L) : L ≃+* L where
  toFun x := ⟨g x.1, hg x.1 x.2⟩
  invFun x := ⟨g⁻¹ x.1, ArtinGaloisProofs.F8_pol.pres_inv hg x.1 x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul g x.1 y.1)
  map_add' x y := Subtype.ext (map_add g x.1 y.1)

theorem gL_apply (hg : ∀ x ∈ L, g x ∈ L) (x : L) : ((gL hg x : L) : Qb) = g (x : Qb) := rfl

theorem coe_galoisRingOfIntegersEquiv (hg : ∀ x ∈ L, g x ∈ L) (z : 𝓞 L) : ((ArtinGaloisProofs.F8_pol.galoisRingOfIntegersEquiv hg z : 𝓞 L) : L) = gL hg (z : L) := rfl

theorem loc_iso (hg : ∀ x ∈ L, g x ∈ L) {P : Ideal Zb} {v v0 : RamanujanSelberg.Pl L} (hP : Lies P v) (hu : Lies (g • P) v0) :
    ∃ τ : v.adicCompletion L ≃+* v0.adicCompletion L, Continuous τ ∧ (∀ y, Valued.v (τ y) = Valued.v y) ∧
      ∀ c : L, τ (algebraMap L _ c) = algebraMap L _ (gL hg c) := by
  let ι : L →+* v0.adicCompletion L := (algebraMap L (v0.adicCompletion L)).comp (gL hg).toRingHom
  have hj : ∀ x, ι ((gL hg).symm.toRingHom x) = algebraMap L _ x := fun x => by
    simp [ι]
  refine iso_of v0 v ι (ArtinGaloisProofs.ValuedCompletionMap.dense_of v0 ι _ hj) (fun z => ?_) (fun z => ?_)
    (ArtinGaloisProofs.ValuedCompletionMap.val_surj_of v0 ι _ hj)
  · show Valued.v (algebraMap L (v0.adicCompletion L) (gL hg (z : L))) ≤ 1
    rw [← coe_galoisRingOfIntegersEquiv, show Valued.v (algebraMap L (v0.adicCompletion L) ((ArtinGaloisProofs.F8_pol.galoisRingOfIntegersEquiv hg z : 𝓞 L) : L)) =
      v0.valuation L _ from v0.valuedAdicCompletion_eq_valuation' _]
    exact v0.valuation_le_one (K := L) _
  · show Valued.v (algebraMap L (v0.adicCompletion L) (gL hg (z : L))) < 1 ↔ z ∈ v.asIdeal
    rw [← coe_galoisRingOfIntegersEquiv, show Valued.v (algebraMap L (v0.adicCompletion L) ((ArtinGaloisProofs.F8_pol.galoisRingOfIntegersEquiv hg z : 𝓞 L) : L)) =
      v0.valuation L (algebraMap (𝓞 L) L (ArtinGaloisProofs.F8_pol.galoisRingOfIntegersEquiv hg z)) from v0.valuedAdicCompletion_eq_valuation' _,
      v0.valuation_lt_one_iff_mem,
      ArtinGaloisProofs.F8_pol.lies_iff hg hP hu, RingEquiv.symm_apply_apply]
end gal

section units
variable {F : Type} [Field F] [NumberField F] {v v0 : RamanujanSelberg.Pl F}

def uMap (τ : v.adicCompletion F →+* v0.adicCompletion F) (hv : ∀ y, Valued.v (τ y) = Valued.v y)
    (u : (v.adicCompletionIntegers F)ˣ) : (v0.adicCompletionIntegers F)ˣ :=
  ArtinGaloisProofs.WeightGaloisAction.mkU v0 (τ ((u : v.adicCompletionIntegers F) : v.adicCompletion F))
    (by rw [hv]; exact ArtinGaloisProofs.WeightGaloisAction.val_unit v u)

theorem uMap_val (τ : v.adicCompletion F →+* v0.adicCompletion F) (hv : ∀ y, Valued.v (τ y) = Valued.v y)
    (u : (v.adicCompletionIntegers F)ˣ) :
    ((uMap τ hv u : v0.adicCompletionIntegers F) : v0.adicCompletion F) =
      τ ((u : v.adicCompletionIntegers F) : v.adicCompletion F) := rfl

theorem uMap_cont (τ : v.adicCompletion F →+* v0.adicCompletion F) (hc : Continuous τ)
    (hv : ∀ y, Valued.v (τ y) = Valued.v y) : Continuous (uMap τ hv) := by
  rw [(ArtinGaloisProofs.WeightGaloisAction.emb v0).continuous_iff, Topology.IsInducing.subtypeVal.continuous_iff]
  exact hc.comp (continuous_subtype_val.comp (ArtinGaloisProofs.WeightGaloisAction.emb v).continuous)
end units

end ArtinGaloisProofs.ConjugateFormOrdinary
