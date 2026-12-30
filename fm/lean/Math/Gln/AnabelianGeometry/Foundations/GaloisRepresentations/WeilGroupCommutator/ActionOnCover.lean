import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationPolynomial
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section L
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem exists_weil_twist_saturation_La (hU5 : U5) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (S : Sv P r)
    (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (hGc : GoodChartCondition M k₀ k τ a) (σ : Au l) (m : ℕ) (w : (Module.End ℚ_[l] E.toSv.Z)ˣ)
    (hσ : IsIsometryFixingField k₀ σ) (hW : IsInverseFrobeniusPowerLift k σ m) (hL : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ w.1.toAddMonoidHom) :
    ∃ s'' : Module.End ℚ_[l] S.Z, (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (s'' z)) ∧
      ∀ j ∈ InducedHomLattice X E, IsInSaturation (InducedHomLattice X E) ((w⁻¹).1 ∘ₗ j ∘ₗ s'') := by
  obtain ⟨g, hg, hgj⟩ := exists_ringEquiv_onK_galois b.j k₀ τ hGc.1 σ hσ
  exact weil_twist_saturation_La hU5 E Y M τ S X (τ σ) g σ m w hg hgj hW (hGc.2.2.1 σ hσ) hL

theorem quaternion_comp_mem_La (hU4 : U4) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (S : Sv P r)
    (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (hGc : GoodChartCondition M k₀ k τ a) : ∀ q, ∀ j ∈ InducedHomLattice X E, Y.I q ∘ₗ j ∈ InducedHomLattice X E := by
  obtain ⟨n, u, u', N, hBl⟩ := hGc.2.2.2.2
  obtain ⟨_x, _y, _e, _J, _J', _h1, _h2, _h3, hLa⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X n u u' N hBl
  intro q j hj
  exact (hLa j hj).2.1 q
end L

theorem saturation_Lv_of_intertwine {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
    [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
    {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ι : V →ₗ[ℚ_[l]] S.Z)
    (A : Module.End ℚ_[l] E.toSv.Z) (u : Module.End ℚ_[l] V) (s : Module.End ℚ_[l] S.Z) (hu : ι ∘ₗ u = s ∘ₗ ι)
    (hs : ∀ j ∈ InducedHomLattice X E, IsInSaturation (InducedHomLattice X E) (A ∘ₗ j ∘ₗ s)) : ∀ j ∈ MapSubgroupAlongEmbedding X E ι, IsInSaturation (MapSubgroupAlongEmbedding X E ι) (A ∘ₗ j ∘ₗ u) := by
  let Fm : (V →ₗ[ℚ_[l]] E.toSv.Z) →+ (V →ₗ[ℚ_[l]] E.toSv.Z) :=
    { toFun := fun j => A ∘ₗ j ∘ₗ u
      map_zero' := by simp
      map_add' := fun x y => by simp [LinearMap.add_comp, LinearMap.comp_add] }
  intro j hj
  refine isInSaturation_map_of_mem_closure (MapSubgroupAlongEmbedding X E ι) _ Fm ?_ j hj
  rintro j ⟨j', hj', rfl⟩
  have e : Fm (j' ∘ₗ ι) = (A ∘ₗ j' ∘ₗ s) ∘ₗ ι := by
    show A ∘ₗ (j' ∘ₗ ι) ∘ₗ u = (A ∘ₗ j' ∘ₗ s) ∘ₗ ι
    simp only [LinearMap.comp_assoc, hu]
  rw [e]
  exact saturation_Lv_comp X E ι _ (hs j' hj')

section M
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F)

theorem io0_comp_eq_comp_io0 {V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (io0 : V0 →ₗ[ℚ_[l]] S.Z) (hIc : CoverInclusionCondition X T io0)
    (φ : Pic Ω F →+ Pic Ω F) (s'' : Module.End ℚ_[l] S.Z) (hIn : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (φ ∘ y) (s'' z))
    (u : Module.End ℚ_[l] V0) (hu : ∀ v, (u v).1 = mq T φ v) : io0 ∘ₗ u = s'' ∘ₗ io0 :=
  LinearMap.ext fun v => lift_map_eq_of_sequence_lift torsionBasisMatrixStatement_holds X T io0 hIc φ u hu v _ (hIn _ _ (hIc v))

theorem In_comp_aeval (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (hs : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z))
    (φ : Pic Ω F →+ Pic Ω F) (q : Polynomial ℤ)
    (hq : (φ.toIntLinearMap : Module.End ℤ (Pic Ω F)) = Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) q) :
    ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (φ ∘ y) (Polynomial.aeval s' q z) := by
  intro y z h
  have e : (⇑φ ∘ y) = (⇑(Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) q) ∘ y) := by
    funext n; exact LinearMap.congr_fun hq (y n)
  rw [e]; exact In_aeval_push X s s' hs q y z h
end M

theorem Lf_one₂ (hN1 : N1) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) :
    E.C.LiftsCoefficientMap E.C (fun c => (1 : Au l) c ^ l ^ 0) ρ ((1 : (Module.End ℚ_[l] E.toSv.Z)ˣ).1.toAddMonoidHom) := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have h0 := lifts_id_id (l := l) hN1 E.C hρ0 P.ul.2.2.2.1
  have e1 : (fun c : ℂ_[l] => (1 : Au l) c ^ l ^ 0) = id := by funext c; simp
  have e2 : ((1 : (Module.End ℚ_[l] E.toSv.Z)ˣ) : Module.End ℚ_[l] E.toSv.Z).toAddMonoidHom = AddMonoidHom.id _ := by
    ext x; simp
  rw [e1, e2]; exact h0

theorem Wm_one_zero {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsInverseFrobeniusPowerLift k (1 : Au l) 0 := ⟨fun z => rfl, fun c => Iff.rfl, fun c _ => by simp⟩

theorem saturation_of_mem {H : Type} [AddCommGroup H] (L : AddSubgroup H) : ∀ j ∈ L, IsInSaturation L j := fun j hj => ⟨1, one_ne_zero, by rw [one_smul]; exact hj⟩

theorem inv_one_comp_comp {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    (j : V →ₗ[ℚ_[l]] W) (s : Module.End ℚ_[l] V) : ((1 : (Module.End ℚ_[l] W)ˣ)⁻¹).1 ∘ₗ j ∘ₗ s = j ∘ₗ s := by ext x; simp

theorem coverActionData_of_parts (hU4 : U4) (hU5 : U5) (hN1 : N1) : LatticesStableUnderActions := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
  obtain ⟨_h0, hζ, _h1, hζt, _h2, _h3, m₀, q, _h4, _h5, hq, _h6⟩ := hSc
  obtain ⟨s', hIn, hs'⟩ := weil_twist_saturation_La hU5 E Y M τ S X ζ 1 1 0 1 hζ (fun c => rfl) (Wm_one_zero k) hζt (Lf_one₂ hN1 E)
  have hs1 : ∀ j ∈ InducedHomLattice X E, IsInSaturation (InducedHomLattice X E) (j ∘ₗ s') := fun j hj => inv_one_comp_comp j s' ▸ hs' j hj
  have hu0 : io0 ∘ₗ g0 none = Polynomial.aeval s' q ∘ₗ io0 :=
    io0_comp_eq_comp_io0 X T io0 hIc φ _ (In_comp_aeval X ζ s' hIn φ q hq) (g0 none) (fun v => (hg0 v).1)
  refine ⟨fun j hj => ⟨?_, fun q' => ?_⟩, fun σ m w hσ hW hL j hj => ?_, fun q' F' _ _ M' τ' r' S' X' h j hj => ?_,
    fun σ m w hσ hW hL F' _ _ M' τ' r' S' X' h => exists_weil_twist_saturation_La hU5 E Y M' τ' S' X' k₀ h σ m w hσ hW hL⟩
  · have h := saturation_Lv_of_intertwine X E io0 LinearMap.id (g0 none) (Polynomial.aeval s' q) hu0
      (fun j hj => by rw [LinearMap.id_comp]; exact saturation_comp_aeval (InducedHomLattice X E) s' hs1 q j (saturation_of_mem _ j hj)) j hj
    rwa [LinearMap.id_comp] at h
  · have h := saturation_Lv_of_intertwine X E io0 (Y.I q') LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (fun j hj => by rw [LinearMap.comp_id]; exact saturation_of_mem _ _ (quaternion_comp_mem_La hU4 E Y M τ S X k₀ hGc q' j hj)) j hj
    rwa [LinearMap.comp_id] at h
  · obtain ⟨s'', hIn'', hs''⟩ := exists_weil_twist_saturation_La hU5 E Y M τ S X k₀ hGc σ m w hσ hW hL
    exact saturation_Lv_of_intertwine X E io0 (w⁻¹).1 (g0 (some σ)) s'' (io0_comp_eq_comp_io0 X T io0 hIc _ s'' hIn'' _ fun v => (hg0 v).2 σ hσ) hs'' j hj
  · exact saturation_of_mem _ _ (quaternion_comp_mem_La hU4 E Y M' τ' S' X' k₀ h q' j hj)

end PadicSections.G.LocalCurveModels
