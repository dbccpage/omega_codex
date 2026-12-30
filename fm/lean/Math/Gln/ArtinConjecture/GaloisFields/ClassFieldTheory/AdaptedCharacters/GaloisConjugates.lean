import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.CharacterExistence
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open scoped Valued Pointwise
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGalois.Pair

section glob
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem rank_spherical_ae_res_of_weakBaseChange (hB : ArtinGalois.BaseChangeIntermediate.Base) (χ : RamanujanSelberg.Form F) (hs : ArtinGalois.Aut.Sph χ.φ) (h : RamanujanSelberg.Form K)
    (hW : ArtinGalois.Aut.WeakBC χ (ArtinGalois.Par.single h)) : h.n = χ.n ∧ ArtinGalois.Aut.Sph h.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum h) (res K (cuspFormDatum χ)) := by
  have hS : IsSum (ArtinGalois.Par.single h) := (hB.dict F K).2.2.2 χ _ hW
  have hA := ((hB.dict F K).2.1 χ _ hs hS).1 hW
  refine ⟨?_, hS.2 ⟨0, by show 0 < 1; omega⟩, ?_⟩
  · have := hW.2.2.1
    change ∑ _i : Fin 1, h.n = χ.n at this
    simpa using this
  · refine hA.mono fun v hv m hm => ?_
    rw [← hv m hm]
    change _ = ∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * (m : ℝ))) : ℝ) : ℂ) * cuspFormDatum h v m
    simp

theorem bc (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (hs : ArtinGalois.Aut.Sph χ.φ) :
    ∃ h : RamanujanSelberg.Form K, h.n = 1 ∧ ArtinGalois.Aut.Sph h.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum h) (res K (cuspFormDatum χ)) := by
  obtain ⟨h, hx⟩ := hM.norm F K χ hn hs
  obtain ⟨h1, h2, h3⟩ := rank_spherical_ae_res_of_weakBaseChange hB χ hs h hx.1
  exact ⟨h, h1.trans hn, h2, h3⟩

theorem finrank_one_of_surj (hs : Function.Surjective (algebraMap F K)) : Module.finrank F K = 1 := by
  refine le_antisymm (finrank_le_one (1 : K) fun y => ?_) Module.finrank_pos
  obtain ⟨c, rfl⟩ := hs y
  exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩

theorem conj_form (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hsurj : Function.Surjective (algebraMap F K))
    (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (hs : ArtinGalois.Aut.Sph χ.φ) :
    ∃ h : RamanujanSelberg.Form K, h.n = 1 ∧ ArtinGalois.Aut.Sph h.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum h) (res K (cuspFormDatum χ)) := by
  obtain ⟨h, hx⟩ := hM.one F K (finrank_one_of_surj hsurj) χ hs
  obtain ⟨h1, h2, h3⟩ := rank_spherical_ae_res_of_weakBaseChange hB χ hs h hx.1
  exact ⟨h, h1.trans hn, h2, h3⟩

end glob

section ext
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w}

def mkExt (hf : Ex c f) : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w) :=
  let _ := f.toAlgebra
  have : Module.Finite (FinitePlaceCompletion v) (FinitePlaceCompletion w) := hf.fin
  have : Algebra.IsAlgebraic (FinitePlaceCompletion v) (FinitePlaceCompletion w) := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w)) := Algebra.IsAlgebraic.trans _ (FinitePlaceCompletion w) _
  have : IsAlgClosure (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w)) := ⟨inferInstance, inferInstance⟩
  let b := IsAlgClosure.equiv (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion v)) (AlgebraicClosure (FinitePlaceCompletion w))
  ⟨f, hf.1, b.toRingEquiv, fun a => b.commutes a⟩

theorem mkExt_f (hf : Ex c f) : (mkExt hf).f = f := rfl

end ext
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGalois.Pair
section locbc
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem val_int_le {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (a : 𝓞 L) :
    Valued.v (algebraMap L (FinitePlaceCompletion w) (a : L)) ≤ 1 := by
  rw [val_alg]; exact w.valuation_le_one a

theorem local_component_baseChange_principal_unit (hR1 : ArtinGalois.EL.R1) (χ : RamanujanSelberg.Form K) (h : RamanujanSelberg.Form M) (hn : χ.n = 1) (hn' : h.n = 1)
    (hae : EqAtAlmostAllPlaces (cuspFormDatum h) (res M (cuspFormDatum χ))) (w : RamanujanSelberg.Pl M) (v : RamanujanSelberg.Pl K) (hv : w.under (𝓞 K) = v) (ℓ : ℕ) (hℓ0 : ℓ ≠ 0)
    (ψK : AddChar (FinitePlaceCompletion v) Circle) (hψK : Std ψK) (β : 𝓞 K)
    (hχ : ∀ u : (FinitePlaceCompletion v)ˣ, Valued.v ((u : FinitePlaceCompletion v) - 1) ≤ Valued.v (ℓ : FinitePlaceCompletion v) →
      ArtinGalois.EL.loc χ v u = (ψK (algebraMap K _ (β : K) * ((u : FinitePlaceCompletion v) - 1) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹) : ℂ))
    (ψM : AddChar (FinitePlaceCompletion w) Circle) (hψM : Std ψM) (a : 𝓞 M) (u : (FinitePlaceCompletion w)ˣ)
    (hu : (u : FinitePlaceCompletion w) = 1 + ℓ * algebraMap M (FinitePlaceCompletion w) (a : M)) :
    ArtinGalois.EL.loc h w u = (ψM (algebraMap M (FinitePlaceCompletion w) (algebraMap K M (β : K) * a) * (ℓ : FinitePlaceCompletion w)⁻¹) : ℂ) := by
  let wT : PlacesOverHom (algebraMap K M) v := ⟨w, mem_placesOverHom.2 (by rw [← hv]; rfl)⟩
  have hf : Ex (algebraMap K M) (exT wT) := isContinuousExtension_placesOverHom wT
  let _ := (exT wT).toAlgebra
  obtain ⟨q, hq, hN⟩ := norm_square_aux hf ℓ hℓ0 a
  let z : (FinitePlaceCompletion v)ˣ := Units.map (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w →* FinitePlaceCompletion v) u
  have hz : (z : FinitePlaceCompletion v) = Algebra.norm (FinitePlaceCompletion v) (u : FinitePlaceCompletion w) := rfl
  have key := (hR1 K M).2.2.1 χ h hn hn' hae v w (mkExt hf) hf.2 u z hz
  rw [key]
  set T := Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w) (algebraMap M (FinitePlaceCompletion w) (a : M)) with hT
  have hTr : Valued.v T ≤ 1 := hf.tr_int (val_int_le w a)
  have hl1 : Valued.v (ℓ : FinitePlaceCompletion v) ≤ 1 := by
    have : (ℓ : FinitePlaceCompletion v) = algebraMap K (FinitePlaceCompletion v) ((ℓ : 𝓞 K) : K) := by simp
    rw [this]; exact val_int_le v _
  have hz1 : (z : FinitePlaceCompletion v) - 1 = ℓ * (T + ℓ * q) := by rw [hz, hu, hN]; ring
  have hl0 : (ℓ : FinitePlaceCompletion v) ≠ 0 := Nat.cast_ne_zero.2 hℓ0
  rw [hχ z (by
    rw [hz1, map_mul]
    refine mul_le_of_le_one_right' ?_
    exact Valuation.map_add_le _ hTr (by rw [map_mul]; exact mul_le_one' hl1 hq))]
  rw [hz1, show algebraMap K (FinitePlaceCompletion v) (β : K) * (ℓ * (T + ℓ * q)) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ =
    algebraMap K (FinitePlaceCompletion v) (β : K) * (ℓ : FinitePlaceCompletion v)⁻¹ * T + algebraMap K (FinitePlaceCompletion v) (β : K) * q by field_simp,
    AddChar.map_add_eq_mul, hψK.1 (algebraMap K (FinitePlaceCompletion v) (β : K) * q) (by rw [map_mul]; exact mul_le_one' (val_int_le v β) hq),
    mul_one]
  have hstd := Std.uniq (Std.tr hψK wT) hψM
  have e1 : algebraMap K (FinitePlaceCompletion v) (β : K) * (ℓ : FinitePlaceCompletion v)⁻¹ * T =
      Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w) (exT wT (algebraMap K (FinitePlaceCompletion v) (β : K) * (ℓ : FinitePlaceCompletion v)⁻¹) * algebraMap M (FinitePlaceCompletion w) (a : M)) := by
    rw [hT, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]; rfl
  rw [e1]
  have e2 := congrArg (fun φ : AddChar (FinitePlaceCompletion w) Circle => φ
    (exT wT (algebraMap K (FinitePlaceCompletion v) (β : K) * (ℓ : FinitePlaceCompletion v)⁻¹) * algebraMap M (FinitePlaceCompletion w) (a : M))) hstd
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at e2
  rw [e2]
  congr 2
  rw [map_mul, map_inv₀, map_natCast, hf.2, map_mul]
  ring

end locbc
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGalois.Pair
section conj

theorem inertia_one {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hs : Function.Surjective (algebraMap F K)) (w : RamanujanSelberg.Pl K) : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have hO : Function.Surjective (algebraMap (𝓞 F) (𝓞 K)) := by
    intro b
    obtain ⟨a, ha⟩ := hs (b : K)
    have hi : IsIntegral ℤ a := by
      have hb : IsIntegral ℤ (algebraMap F K a) := by rw [ha]; exact RingOfIntegers.isIntegral_coe b
      exact (isIntegral_algHom_iff ((Algebra.ofId F K).restrictScalars ℤ) (algebraMap F K).injective).1 hb
    exact ⟨⟨a, hi⟩, RingOfIntegers.ext ha⟩
  have hmax : (w.asIdeal.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) w.asIdeal
  rw [Ideal.inertiaDeg_eq_of_isMaximal (w.asIdeal.under (𝓞 F)) w.asIdeal]
  let _ := Ideal.Quotient.field (w.asIdeal.under (𝓞 F))
  let _ := Ideal.Quotient.field w.asIdeal
  refine le_antisymm (finrank_le_one (1 : 𝓞 K ⧸ w.asIdeal) fun y => ?_) Module.finrank_pos
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, rfl⟩ := hO b
  exact ⟨Ideal.Quotient.mk _ a, by rw [Algebra.smul_def, mul_one]; rfl⟩

theorem under_asIdeal_eq_comap {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K) :
    (w.under (𝓞 F)).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom (algebraMap F K)) := rfl

theorem finrank_one_of_surj' {F K : Type} [Field F] [Field K] [Algebra F K]
    (hs : Function.Surjective (algebraMap F K)) : Module.finrank F K = 1 := by
  have : Module.Finite F K := Module.Finite.of_surjective (Algebra.linearMap F K) hs
  refine le_antisymm (finrank_le_one (1 : K) fun y => ?_) Module.finrank_pos
  obtain ⟨c, rfl⟩ := hs y
  exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩

theorem under_eq_placeUnderRingEquiv {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (σ : F ≃+* K)
    (hσ : algebraMap F K = σ.toRingHom) (w : RamanujanSelberg.Pl K) : w.under (𝓞 F) = placeUnderRingEquiv σ w :=
  HeightOneSpectrum.ext (by rw [under_asIdeal_eq_comap, hσ]; rfl)

variable {M : Type} [Field M] [NumberField M]

theorem conj_loc (hR1 : ArtinGalois.EL.R1) (σ : M ≃+* M) (h h' : RamanujanSelberg.Form M) (hn : h.n = 1) (hn' : h'.n = 1)
    (hae : letI := σ.toRingHom.toAlgebra; EqAtAlmostAllPlaces (cuspFormDatum h') (res M (cuspFormDatum h))) (w : RamanujanSelberg.Pl M) :
    ∃ f : FinitePlaceCompletion (placeUnderRingEquiv σ w) ≃+* FinitePlaceCompletion w, Ex σ.toRingHom f.toRingHom ∧ ∀ u : (FinitePlaceCompletion w)ˣ,
      ArtinGalois.EL.loc h' w u = ArtinGalois.EL.loc h (placeUnderRingEquiv σ w) (Units.map f.symm.toRingHom.toMonoidHom u) := by
  obtain ⟨f, hf⟩ := PlaceLiesOverAlong₂.equiv (over_placeUnderRingEquiv σ w)
  refine ⟨f, hf, fun u => ?_⟩
  refine (@hR1 M M _ _ _ _ σ.toRingHom.toAlgebra).2.2.1 h h' hn hn' hae (placeUnderRingEquiv σ w) w (mkExt hf) hf.2 u _ ?_
  let _ := f.toRingHom.toAlgebra
  have hs : Function.Surjective (algebraMap (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (FinitePlaceCompletion w)) := f.surjective
  show (f.symm (u : FinitePlaceCompletion w) : FinitePlaceCompletion (placeUnderRingEquiv σ w)) = Algebra.norm (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (u : FinitePlaceCompletion w)
  conv_rhs => rw [← f.apply_symm_apply (u : FinitePlaceCompletion w)]
  rw [show f (f.symm (u : FinitePlaceCompletion w)) = algebraMap (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (FinitePlaceCompletion w) (f.symm (u : FinitePlaceCompletion w)) from rfl,
    Algebra.norm_algebraMap, finrank_one_of_surj' hs, pow_one]

theorem ae_conj {K : Type} [Field K] [NumberField K] [Algebra K M] (g : M ≃ₐ[ℚ] M) (χ : RamanujanSelberg.Form K)
    (h h' ξ : RamanujanSelberg.Form M) (hae : EqAtAlmostAllPlaces (cuspFormDatum h) (res M (cuspFormDatum χ)))
    (hae' : letI := (g.symm : M ≃+* M).toRingHom.toAlgebra; EqAtAlmostAllPlaces (cuspFormDatum h') (res M (cuspFormDatum h)))
    (hct : ArtinGalois.LocalGlobalCompatibilityInputs.ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ)) : EqAtAlmostAllPlaces (cuspFormDatum h') (cuspFormDatum h * cuspFormDatum ξ) := by
  set σ : M ≃+* M := (g.symm : M ≃+* M) with hσ
  have hinj : Function.Injective (placeUnderRingEquiv σ) := fun _ _ e => placeUnderRingEquiv_inj σ e
  have h1 := hinj.tendsto_cofinite.eventually hae
  filter_upwards [hae', h1, hct, hae] with w e1 e2 e3 e4 m hm
  have hw : (placeUnderRingEquiv σ w).asIdeal = g • w.asIdeal := by
    ext x
    rw [Ideal.pointwise_smul_eq_comap]
    rfl
  rw [e1 m hm]
  simp only [res]
  rw [@inertia_one M M _ _ _ _ σ.toRingHom.toAlgebra σ.surjective w,
    @under_eq_placeUnderRingEquiv M M _ _ _ _ σ.toRingHom.toAlgebra σ rfl w, one_mul, e2 m hm, e3 _ hw m hm, Pi.mul_apply,
    Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, e4 m hm]

end conj
end ArtinGaloisProofs.e_adapt
