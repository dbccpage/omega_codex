import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.LocalizationDescent
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.CayleyHamiltonMinimal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


theorem ends {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {L : Type} [Field L] [Algebra 𝔒 L] [IsFractionRing 𝔒 L] {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] {c : 𝔒} (hc : c ≠ 0) {B : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (fin : ∃ r, Betti (MvPowerSeries.C c : DiscRing₂ 𝔒) B r)
    (above : ∃ b, ∀ i > b, Subsingleton (B.X i)) (op : 𝔄 →ₐ[DiscRing₂ 𝔒] End B) (w : 𝔄)
    (zero : ∀ k, (homologyMap ((ArtinAllFields.OperatorCalculus.tens (pt (𝔒 := 𝔒) L)).cx.map (op w)) k).hom = 0) (v : 𝔄) (D : Finset ℤ) :
    ∃ (P : Polynomial (DiscRing₂ 𝔒)) (n : ℕ) (c₁ : 𝔒), c₁ ≠ 0 ∧ P.map MvPowerSeries.constantCoeff = Polynomial.C c₁ * Polynomial.X ^ n ∧
      ∀ m ∈ D, ∀ t : 𝔄, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (op (t * Polynomial.aeval (v * w) P)) m 0 ∧
        ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (op (Polynomial.aeval (v * w) P * t)) m 0 := by
  classical
  have hIp : (DiscRing₂.I 𝔒).IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime (DiscRing₂.I 𝔒)
  let φ : DiscRing₂ 𝔒 →+* R := algebraMap _ _
  have memI (a : DiscRing₂ 𝔒) : a ∈ DiscRing₂.I 𝔒 ↔ MvPowerSeries.constantCoeff a = 0 := RingHom.mem_ker
  have inj := IsFractionRing.injective 𝔒 L
  have hunit : ∀ y : (DiscRing₂.I 𝔒).primeCompl, IsUnit (pt (𝔒 := 𝔒) L y) := fun y => by
    have h0 : MvPowerSeries.constantCoeff (y : DiscRing₂ 𝔒) ≠ 0 := fun h => y.2 ((memI _).2 h)
    exact ((map_ne_zero_iff _ inj).2 h0).isUnit
  let k : R →+* L := IsLocalization.lift hunit
  have hkφ : k.comp φ = pt (𝔒 := 𝔒) L := IsLocalization.lift_comp hunit
  have hk : maximalIdeal R ≤ RingHom.ker k := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hkφ]
    simp [pt, (memI a).1 ha]
  have cS : (MvPowerSeries.C c : DiscRing₂ 𝔒) ∈ (DiscRing₂.I 𝔒).primeCompl := fun h => hc (by simpa using (memI _).1 h)
  obtain ⟨r, hr⟩ := fin
  have beR := ArtinAllFields.EF.Sh.Betti.coeff hr (ArtinAllFields.OperatorCalculus.tens φ)
  have unR : IsUnit (φ (MvPowerSeries.C c)) := IsLocalization.map_units R ⟨_, cS⟩
  have bdR : ∃ b, ∀ i > b, Subsingleton (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj B).X i) :=
    above.imp fun b h i hi => ArtinAllFields.EF.Sh.OperatorProjectors.sub_tens φ (h i hi)
  let f : End B := op (v * w)
  have hf : (f : B ⟶ B) = op w ≫ op v := by simp [f, map_mul, End.mul_def]
  have zT : ∀ j, homologyMap ((ArtinAllFields.OperatorCalculus.tens (k.comp φ)).cx.map (op w)) j = 0 := by
    rw [hkφ]; exact fun j => ModuleCat.hom_ext (by rw [zero j, ModuleCat.hom_zero])
  obtain ⟨iso⟩ := ArtinAllFields.EF.Sh.Tot.tens_comp φ k
  have z : ∀ j, homologyMap ((ArtinAllFields.OperatorCalculus.tens k).cx.map ((ArtinAllFields.OperatorCalculus.tens φ).cx.map (f : B ⟶ B))) j = 0 := fun j => by
    have nat := NatIso.naturality_2 iso (op w)
    simp only [Functor.comp_map] at nat
    rw [hf, Functor.map_comp, Functor.map_comp, homologyMap_comp, ← nat, homologyMap_comp, homologyMap_comp, zT]
    simp
  obtain ⟨χ, n, hχ, hnull⟩ := local_poly k hk beR unR bdR ((ArtinAllFields.OperatorCalculus.tens φ).cx.map (f : B ⟶ B)) z D
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (DiscRing₂.I 𝔒).primeCompl χ
  set Q := IsLocalization.integerNormalization (DiscRing₂.I 𝔒).primeCompl χ with hQdef
  have hQ' : Q.map φ = φ b • χ := by rw [show φ b • χ = b • χ from algebraMap_smul R b χ]; exact hQ
  have nullR : ∀ m ∈ D, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) ((ArtinAllFields.OperatorCalculus.tens φ).cx.map (Polynomial.aeval f Q : B ⟶ B)) m 0 :=
    fun m hm => by
      have e := ArtinAllFields.OperatorCalculus.Lift.map_aeval ((ArtinAllFields.OperatorCalculus.tens φ).lift B) f Q
      rw [ArtinAllFields.OperatorCalculus.Coeff.lift_map, ArtinAllFields.OperatorCalculus.Coeff.lift_map] at e
      rw [e, hQ', map_smul]
      exact (hnull m hm).smul (φ b)
  have loc : letI := φ.toAlgebra; IsLocalization (DiscRing₂.I 𝔒).primeCompl R := by
    have e : φ.toAlgebra = (inferInstance : Algebra (DiscRing₂ 𝔒) R) := Algebra.algebra_ext _ _ fun _ => rfl
    show @IsLocalization _ _ _ R _ φ.toAlgebra
    rw [e]; infer_instance
  have hS : (0 : DiscRing₂ 𝔒) ∉ (DiscRing₂.I 𝔒).primeCompl := fun h => h (Ideal.zero_mem _)
  have down : ∀ m ∈ D, ∃ a : DiscRing₂ 𝔒, a ∈ (DiscRing₂.I 𝔒).primeCompl ∧
      ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (a • (Polynomial.aeval f Q : B ⟶ B)) m 0 := fun m hm => by
    obtain ⟨s, hs, kk, h⟩ := down_null φ (DiscRing₂.I 𝔒).primeCompl loc hS hr (Polynomial.aeval f Q) m (nullR m hm)
    exact ⟨s * MvPowerSeries.C c ^ kk, Submonoid.mul_mem _ hs (Submonoid.pow_mem _ cS kk), h⟩
  choose! a ha hra using down
  have cc0 {x : DiscRing₂ 𝔒} (h : x ∈ (DiscRing₂.I 𝔒).primeCompl) : MvPowerSeries.constantCoeff x ≠ 0 := fun e => h ((memI x).2 e)
  refine ⟨Polynomial.C (∏ m ∈ D, a m) * Q, n, MvPowerSeries.constantCoeff (∏ m ∈ D, a m) * MvPowerSeries.constantCoeff b,
    ?_, ?_, fun m hm t => ?_⟩
  · refine mul_ne_zero ?_ (cc0 hb)
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun m hm => cc0 (ha m hm)
  · have e : (Q.map MvPowerSeries.constantCoeff).map (algebraMap 𝔒 L) =
        (Polynomial.C (MvPowerSeries.constantCoeff b) * Polynomial.X ^ n).map (algebraMap 𝔒 L) := by
      rw [Polynomial.map_map]
      change Q.map (pt (𝔒 := 𝔒) L) = _
      rw [← hkφ, ← Polynomial.map_map, hQ', Polynomial.map_smul, hχ]
      simp [Polynomial.smul_eq_C_mul, φ]
      exact RingHom.congr_fun hkφ b
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_injective _ inj e, ← mul_assoc, ← Polynomial.C_mul]
  · have G : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id _) (Polynomial.aeval f (Polynomial.C (∏ m ∈ D, a m) * Q) : B ⟶ B) m 0 := by
      rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, ← Finset.prod_erase_mul _ _ hm, mul_smul]
      exact (hra m hm).smul _
    rw [map_mul op t, map_mul op _ t, ← Polynomial.aeval_algHom_apply op]
    exact ⟨by rw [End.mul_def]; exact G.postcomp _, by rw [End.mul_def]; exact G.precomp _⟩


end ArtinAllFieldsProofs.FiniteSlopeHomology
