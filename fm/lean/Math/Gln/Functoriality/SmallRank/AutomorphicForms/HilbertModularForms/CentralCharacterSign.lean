import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.HeckeCharacterSatake
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.TraceDualLattice
section
open NumberField Filter WithZero Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction CMBaseChange
variable {f : Fld} [NumberField f]
theorem neg_cen (w : RP f) (g : GA f (Fin 2)) :
    g * jR w (-1 : GL (Fin 2) ℝ) = scA (((MonoidHom.mulSingle (fun _ => ℝˣ) w (-1), 1), 1) : IdeleGroup₃ f) * g := by
  have sc : GeneralLinearGroup.scalar (Fin 2) (-1 : ℝˣ) = -1 := Units.ext (by
    ext i j
    by_cases e : i = j <;> simp [GeneralLinearGroup.scalar, e, Matrix.one_apply])
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · by_cases e : w' = w
    · subst e
      simp [jR, scA, sc]
    · simp [jR, scA, e]
  · simp [jR, scA]
  · simp [jR, scA]
theorem loc_one (ψ : Hecke f) (v : AutomorphicTensorProduct.Pl f) (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ψ.loc v)) (x : (ptV f v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹)
    (h : ψ.χ (localIdeleEmbedding₂ v x) = 1) : ψ.loc v = 1 := by
  have e : ψ.loc v (SymplecticTransfer.unif v) = 1 := by
    have := LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.val u (x := x) (k := 1) (by simpa using hx)
    rw [zpow_one, Hecke.loc_apply, h] at this
    exact this.symm
  exact LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext u (c' := 1) (fun _ _ => rfl) e
theorem ae_one (I : In) (π : CF f) {η : Hecke f} {χ : Gal f →* ℂˣ} (hc : Continuous χ) (a : AutomorphicRepresentationsGL.IsArt χ η) {v : AutomorphicTensorProduct.Pl f}
    (u1 : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((om π).loc v)) (u2 : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v)) (s : (π.f.loc v).Sph)
    (h : ∀ (P : Ideal Zb), P.IsMaximal → P.under (𝓞 f) = v.asIdeal → ∀ g : Gal f, IsFrob f P g → (RamanujanSelberg.satR π.f v).prod = χ g) :
    ((om π).hmul η).loc v = 1 := by
  obtain ⟨t, e1, e2⟩ := centralCharacter_spherical I π s
  let x := ptV f v
  obtain ⟨hW, hd, -, -⟩ := WeilDeligneTheory.weil.phi x
  have rc := (WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1
  let gw : x.W := ⟨Phi x.k x.P, hW⟩
  let u := weilReciprocityMap x gw
  have uv : Valued.v (u : x.K) = exp (-1 : ℤ) := by rw [rc.val, show deg x.k x.P _ = -1 from hd]
  have un : ‖u.val‖ = (SymplecticTransfer.qv v)⁻¹ := ((GT.Loc.unif_iff' u).symm.trans (GT.Loc.unif_iff u)).1 uv
  let g : Gal f := ⟨_, (weilGroup_le_loc hW).2⟩
  have hg : η.χ (localIdeleEmbedding₂ v u) = χ g := by
    rw [a]; exact WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc v x.P x.max x.ov gw g _ rfl (isConcentratedAt_localIdeleInclusion _ _)
  have d1 : deg x.k x.P (gw⁻¹ : x.W) = 1 := by
    have := rc.val x gw⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, show Valued.v (weilReciprocityMap x gw : x.K) = _ from uv] at this
    exact exp_injective (this.symm.trans (by rw [← WithZero.exp_neg]; simp))
  have hf : IsFrob f x.P ((g⁻¹ : Gal f) : G) := ((WeilDeligneTheory.weil.ker x _ (gw⁻¹).2).2).1 d1
  have hs := h x.P x.max x.ov g⁻¹ hf
  have ho : (om π).χ (localIdeleEmbedding₂ v u) = χ g⁻¹ := Units.ext (by
    have q : (((om π).χ (localIdeleEmbedding₂ v u) : ℂˣ) : ℂ) = (nu x t u : ℂˣ) := by
      rw [← Hecke.loc_apply]
      exact congrArg (fun c : Chr x => ((c u : ℂˣ) : ℂ)) e1
    have q2 : (nu x t u : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-t) := ArtinSatoTate.HeckeCharacterSatake₂.nu_val t u un
    exact (q.trans q2).trans (e2.trans hs))
  refine loc_one _ v (fun b hb => ?_) u un ?_
  · show ((om π).hmul η).loc v b = 1
    rw [Hecke.loc_apply]
    show (om π).χ _ * η.χ _ = 1
    rw [← Hecke.loc_apply, ← Hecke.loc_apply, u1 b hb, u2 b hb, one_mul]
  · show (om π).χ _ * η.χ _ = 1
    rw [ho, hg, map_inv, inv_mul_cancel]
end SolubleTowers.FieldIsomorphismTransport
end
end
section
open NumberField Filter Matrix Topology IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FieldIsomorphismTransport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction CMBaseChange
open RamanujanSelberg.AlgebraicClosureModel
section
variable {f : Fld} [NumberField f]
theorem odd_fld (I : In) (π : Cusp f (Fin 2)) (χ : CharactersWithLocalConditions.Gal f →* ℂˣ) (hfl : SolubleTowers.HasFiniteLevel₅ χ)
    (hodd : ∀ (φ : Qb →+* ℂ) (c : CharactersWithLocalConditions.Gal f), (∀ z, φ ((c : G) z) = starRingEnd ℂ (φ z)) → χ c = -1)
    (hF : ∀ᶠ v : AutomorphicTensorProduct.Pl f in cofinite, (π.loc v).Sph → ∀ (P : Ideal Zb), P.IsMaximal → P.under (𝓞 f) = v.asIdeal →
      ∀ g : CharactersWithLocalConditions.Gal f, IsFrob f P g → (RamanujanSelberg.satR π v).prod = χ g)
    (w : RP f) (φ : GA f (Fin 2) → ℂ) (hφ : φ ∈ π.1) : SymplecticTransfer.rt (jR w (-1 : GL (Fin 2) ℝ)) φ = -φ := by
  let Pc : CF f := ⟨⟨2, π⟩, by norm_num⟩
  obtain ⟨N, hN, hN'⟩ := id hfl
  have hc : Continuous χ := cont_fin hN hN'
  obtain ⟨η, a⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  have hω : π.IsCC (om Pc) := Pc.f.exists_cc.choose_spec
  have ae : ∀ᶠ v in cofinite, ((om Pc).hmul η).loc v = 1 := by
    filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae (om Pc), LocalCoefficients.BaseChangeRankOne.unr_ae η, sph_ev I {Pc}, hF] with v u1 u2 s h
    have s' := isobaric_spherical_singleton_iff.1 s
    exact ae_one I Pc hc a u1 u2 s' (h s')
  have all := fun z => LocalCoefficients.BaseChangeRankOne.heckeChar_eq_one_of_loc_eq_one ((om Pc).hmul η) (Filter.eventually_cofinite.1 ae).toFinset
    (fun v hv => by simpa using hv) z
  obtain ⟨c, φ₀, c1, -, c3⟩ := conj_ex' f w
  have e1 := (a.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc w).1 c c1
  rw [hodd φ₀ c c3] at e1
  have e2 : (om Pc).re w (-1) * η.re w (-1) = 1 := all _
  rw [e1, mul_neg_one, neg_eq_iff_eq_neg] at e2
  funext g
  show φ (g * jR w (-1 : GL (Fin 2) ℝ)) = -φ g
  rw [neg_cen, hω φ hφ]
  have : (om Pc).χ ((MonoidHom.mulSingle _ w (-1), 1), 1) = -1 := e2
  rw [this]; simp
end
section
variable {F : Type} [Field F] [NumberField F] {f : Fld} (θ : A F ≃+* Qb) (σ : F ≃+* f)
  (h : ∀ x, ((σ x : f) : Qb) = θ (algebraMap F (A F) x))
set_option synthInstance.maxHeartbeats 400000 in
theorem hasFiniteLevel_comp_of_isOpen_ker (χ : (A F ≃ₐ[F] A F) →* ℂˣ) (ho : IsOpen (χ.ker : Set (A F ≃ₐ[F] A F))) : SolubleTowers.HasFiniteLevel₅ (χ.comp (Φ θ σ h)) := by
  have hn : (χ.ker : Set (A F ≃ₐ[F] A F)) ∈ 𝓝 (1 : A F ≃ₐ[F] A F) := ho.mem_nhds (one_mem _)
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hn
  have : Module.Finite ℚ E := Module.Finite.trans F E
  let j : E →ₐ[ℚ] Qb := (θ.toRingHom.comp (algebraMap E (A F))).toRatAlgHom
  refine ⟨j.fieldRange, (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional, fun g hg => ?_⟩
  have : Φ θ σ h g ∈ χ.ker := hEU ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => θ.injective (by
    rw [Φ_app]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨⟨x, hx⟩, rfl⟩))
  exact this
theorem frob_of [NumberField f] (v : AutomorphicTensorProduct.Pl F) (Q : Ideal Zb) (hQ : Q.IsMaximal) (hu : Q.under (𝓞 f) = (plE σ.symm v).asIdeal)
    (g : CharactersWithLocalConditions.Gal f) (hg : IsFrob f Q g) : ∃ P : Ideal (𝓞 (A F)), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧
      ∀ x : 𝓞 (A F), Φ θ σ h g • x - x ^ Ideal.absNorm v.asIdeal ∈ P := by
  let P : Ideal (𝓞 (A F)) := Q.comap (T θ).toRingHom
  have hP : ∀ x, x ∈ P ↔ T θ x ∈ Q := fun x => Iff.rfl
  have ov := over_placeTransport σ.symm v
  have hcard : Nat.card (𝓞 f ⧸ Q.under (𝓞 f)) = Ideal.absNorm v.asIdeal := by
    rw [hu, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    refine Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ.symm) ?_).toEquiv
    have : (plE σ.symm v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.symm : 𝓞 f →+* 𝓞 F) := Ideal.ext ov
    rw [this]
    exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv σ.symm : 𝓞 f →+* 𝓞 F)
      (RingOfIntegers.mapRingEquiv σ.symm).surjective _).symm
  refine ⟨P, Ideal.comap_isPrime _ _, ?_, fun x => ?_⟩
  · ext x
    have e1 : x ∈ P.under (𝓞 F) ↔ algebraMap (𝓞 f) Zb (RingOfIntegers.mapRingHom (σ : F →+* f) x) ∈ Q := by
      rw [← T_alg θ σ h, ← hP]; rfl
    have e2 : algebraMap (𝓞 f) Zb (RingOfIntegers.mapRingHom (σ : F →+* f) x) ∈ Q ↔
        RingOfIntegers.mapRingHom (σ : F →+* f) x ∈ Q.under (𝓞 f) := Iff.rfl
    rw [e1, e2, hu]
    refine (ov _).trans ?_
    have : RingOfIntegers.mapRingHom σ.symm.toRingHom (RingOfIntegers.mapRingHom (σ : F →+* f) x) = x :=
      Subtype.ext (σ.symm_apply_apply _)
    rw [this]
  · rw [hP, map_sub, T_smul θ σ h, map_pow, ← hcard]
    exact hg.2 _
end
theorem oddC (I : In) : SolubleTowers.H.CentralCharacterAtRealPlaces := by
  intro F _ _ _ π χ hu ho hc hF w φ hφ
  obtain ⟨f, θ, σ, h⟩ := ex_model F
  have : NumberField f := NumberField.of_ringEquiv _ _ σ
  obtain ⟨π', e, -, ht⟩ := tr2 σ.symm π
  have mem : (fun g => φ (cjG σ.symm g)) ∈ π'.1 := by rw [e]; exact ⟨φ, hφ, rfl⟩
  have hF' : ∀ᶠ v : AutomorphicTensorProduct.Pl f in cofinite, (π'.loc v).Sph → ∀ (P : Ideal Zb), P.IsMaximal → P.under (𝓞 f) = v.asIdeal →
      ∀ g : CharactersWithLocalConditions.Gal f, IsFrob f P g → (RamanujanSelberg.satR π' v).prod = χ.comp (Φ θ σ h) g := by
    filter_upwards [((plE σ.symm).symm.injective.tendsto_cofinite).eventually hF] with v' hv sp Q hQ hQu g hg
    obtain ⟨v, rfl⟩ := (plE σ.symm).surjective v'
    rw [Equiv.symm_apply_apply] at hv
    obtain ⟨P, p1, p2, p3⟩ := frob_of θ σ h v Q hQ hQu g hg
    rw [(ht v).2 ((ht v).1.1 sp)]
    exact hv P _ p1 p2 p3
  have fin := odd_fld I π' (χ.comp (Φ θ σ h)) (hasFiniteLevel_comp_of_isOpen_ker θ σ h χ ho) (fun φ c hcj => hc (φ.comp θ.toRingHom) (Φ θ σ h c)
    (RingHom.ext fun z => by
      show (starRingEnd ℂ) (φ (θ z)) = φ (θ (Φ θ σ h c z))
      rw [Φ_app]; exact (hcj _).symm)) hF' (rpE σ.symm w) _ mem
  funext g
  have := congrFun fin (cjG σ g)
  show φ (g * jR w (-1 : GL (Fin 2) ℝ)) = -φ g
  have t : φ (cjG σ.symm (cjG σ g * jR (rpE σ.symm w) (-1 : GL (Fin 2) ℝ))) = -φ (cjG σ.symm (cjG σ g)) := this
  rwa [adelicTransport_mul, GT.Tr.cjG_jR_rpE, adelicTransport_symm_apply] at t
end SolubleTowers.FieldIsomorphismTransport
end
end
section
noncomputable section
namespace SolubleTowers.H
theorem liftG (h : GL2RepresentationLifting) : LiftG := FieldIsomorphismTransport.liftG h
theorem oddC (I : AutomorphicTensorProduct.In) : CentralCharacterAtRealPlaces := FieldIsomorphismTransport.oddC I
end SolubleTowers.H
end
end
