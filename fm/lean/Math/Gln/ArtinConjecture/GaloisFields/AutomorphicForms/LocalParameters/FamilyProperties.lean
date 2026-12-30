import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.CentralCharacterDeterminant
set_option autoImplicit false
open Matrix NumberField NumberField.InfinitePlace Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.InducedSatakeParameters ArtinGaloisProofs.HeckeCharacterOfForm

variable {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec}

def DetBy (a : LocalCorrespondence.ArtinMapFamily) (θ : Fam F) (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) : Prop :=
  (∀ v (w : (LocalCorrespondence.lf v).W), ((θ.fin v).ρ w).det = (χ (uF v (a (LocalCorrespondence.lf v) w)) : ℂ)) ∧
  (∀ w (hw : InfinitePlace.IsReal w) (x : ℝˣ),
    (χ (uI w (Completion.ringEquivRealOfIsReal hw) x) : ℂ) = RealUnitsCharacter (detReal (θ.re w hw)) (x : ℝ)) ∧
  ∀ w (hw : InfinitePlace.IsComplex w) (x : ℂˣ),
    (χ (uI w (Completion.ringEquivComplexOfIsComplex hw) x) : ℂ) =
      ArchimedeanLanglandsParameter.complexQuasiCharacter (detComplex (θ.co w hw)).1 (detComplex (θ.co w hw)).2 (x : ℂ)

theorem re_replace (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {θ : Fam F} {ψ : AutomorphicRepresentation.Fam F θ.n} (hX : IsSameParameterFamily θ ψ) {τ : F →+* ℂ}
    (hτ : τ = (InfinitePlace.mk τ).embedding) (hw : (InfinitePlace.mk τ).IsReal) {P : RealParameter₄} (hP : HasRealParameter₂ (ψ.inf τ) P)
    (hn : (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = θ.n) : θ.re _ hw = P := by
  let re' : ∀ w : InfinitePlace F, w.IsReal → RealParameter₄ :=
    fun w h => if w = InfinitePlace.mk τ then P else θ.re w h
  let θ' : Fam F :=
    { θ with
      re := re'
      dimR := fun w h => by
        show ((re' w h).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = θ.n
        simp only [re']
        split_ifs with e
        · exact hn
        · exact θ.dimR w h }
  have hX' : IsSameParameterFamily θ' ψ := by
    refine ⟨hX.1, fun t ht => ?_, hX.2.2⟩
    show HasRealParameter₂ (ψ.inf t) (re' _ ht)
    simp only [re']
    split_ifs with e
    · obtain rfl : t = τ := by
        rcases mk_eq_iff.1 e with e1 | e1
        · exact e1
        · rw [← e1]
          exact ((ComplexEmbedding.isReal_iff).1 (isReal_mk_iff.1 ht)).symm
      exact hP
    · exact hX.2.1 t ht
  have hiso : ψ.Iso ψ := ⟨fun v => iso_refl _, fun t => ⟨Representation.Equiv.refl _⟩⟩
  have h := ((hbr F).2.2.1 θ θ' rfl ψ ψ hX hX').1.2 hiso
  have e1 := congrFun (congrFun h.1.1 (InfinitePlace.mk τ)) hw
  rw [e1]
  show re' _ hw = P
  simp [re']

theorem det_fam (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (θ : Fam F) (π : AutomorphicRepresentation.Rep F θ.n) (ψ : AutomorphicRepresentation.Fam F θ.n) (hc : π.Cuspidal) (hr : π.Rec r ψ) (hX : IsSameParameterFamily θ ψ)
    {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : IsCentralCharacterOf π χ) : DetBy a θ χ := by
  refine ⟨fun v w => by rw [iso_det (hX.1 v)]; exact det_fin hL hc hχ hr.1 v w, fun w h x => ?_, fun w h x => ?_⟩
  · obtain ⟨τ, rfl, hτ⟩ : ∃ τ, InfinitePlace.mk τ = w ∧ τ = (InfinitePlace.mk τ).embedding :=
      ⟨w.embedding, mk_embedding w, by rw [mk_embedding]⟩
    obtain ⟨P, hP, hn, hdet⟩ := det_real hc hχ (Completion.ringEquivRealOfIsReal h) (hr.2 τ)
    rw [re_replace hbr hX hτ h hP hn, hdet x]
  · obtain ⟨τ, rfl, hτ⟩ : ∃ τ, InfinitePlace.mk τ = w ∧ τ = (InfinitePlace.mk τ).embedding :=
      ⟨w.embedding, mk_embedding w, by rw [mk_embedding]⟩
    have hP := hX.2.2 τ h
    rw [if_pos hτ] at hP
    refine det_complex hc hχ _ ?_ (fun y => ?_) (hr.2 τ) hP x
    · show Continuous (Completion.extensionEmbedding (InfinitePlace.mk τ))
      exact (Completion.isometry_extensionEmbedding (InfinitePlace.mk τ)).continuous
    · rw [Completion.ringEquivComplexOfIsComplex_apply]
      conv_rhs => rw [hτ]
      exact Completion.extensionEmbedding_coe (InfinitePlace.mk τ) (WithAbs.toAbs _ y)

theorem det_form (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {a : LocalCorrespondence.ArtinMapFamily}
    {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {θ : Fam F} (hθ : OfForm r f θ) {π : AutomorphicRepresentation.Rep F f.n}
    (hπ : RepOf f π) {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : IsCentralCharacterOf π χ) : DetBy a θ χ := by
  obtain ⟨h, π', ψ, hπ', hr, hX⟩ := hθ
  obtain rfl := rep_unique hfl hmo hπ hπ'
  have key : ∀ {m : ℕ} (π : AutomorphicRepresentation.Rep F m) (h : m = θ.n) (ψ : AutomorphicRepresentation.Fam F m), π.Cuspidal → π.Rec r ψ →
      IsSameParameterFamily θ (h ▸ ψ) → IsCentralCharacterOf π χ → DetBy a θ χ := by
    intro m π h ψ hc hr hX hχ
    subst h
    exact det_fam hbr hL θ π ψ hc hr hX hχ
  exact key π h ψ hπ.1 hr hX hχ

theorem tr_form (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hΦ : ∀ v : RamanujanSelberg.Pl F, ∃ Φ : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg Φ = -1) {f : RamanujanSelberg.Form F}
    (hs : ArtinGalois.Aut.Sph f.φ) {θ : Fam F} (hθ : OfForm r f θ) :
    ∀ᶠ v in cofinite, ∀ (w : (LocalCorrespondence.lf v).W) (m : ℕ), LocalCorrespondence.LF.deg w = -(m : ℤ) →
      (θ.fin v).tr w = ArtinGalois.Pair.cuspFormDatum f v m := by
  obtain ⟨h, π, ψ, hπ, hr, hX⟩ := hθ
  obtain ⟨π₀, hc, hu, hs0⟩ := (hfl F).2 f
  obtain rfl := rep_unique hfl hmo hπ (show RepOf f π₀ from ⟨hc, hu, hs.mono fun v ⟨b, hb⟩ => ⟨b, hb, hs0 v b hb⟩⟩)
  refine hs.mono fun v hv w m hw => ?_
  have hb : RamanujanSelberg.Sat v f.φ (ArtinGalois.Pair.sat f.φ v) := by
    rw [ArtinGalois.Pair.sat, dif_pos hv]
    exact hv.choose_spec
  obtain ⟨Φ, hΦv⟩ := hΦ v
  have e1 := (hsat a ε r hL F f.n π ψ hr.1 v)
  have e2 := unr_tr (e1.1.2 ⟨_, hs0 v _ hb⟩) hΦv hw
  rw [e1.2 _ (hs0 v _ hb) Φ hΦv] at e2
  have key : ∀ {m' : ℕ} (h : m' = θ.n) (ψ : AutomorphicRepresentation.Fam F m'), IsSameParameterFamily θ (h ▸ ψ) → (θ.fin v).tr w = (ψ.fin v).tr w := by
    intro m' h ψ hX
    subst h
    exact iso_tr (hX.1 v) w
  rw [key h ψ hX]
  exact e2

theorem char_rep (hex : AutomorphicRepresentation.Examples) (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) (hk : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) :
    ∃ (g : RamanujanSelberg.Form F) (π : AutomorphicRepresentation.Rep F g.n), g.n = 1 ∧ ArtinGalois.Aut.Sph g.φ ∧ RepOf g π ∧ IsCentralCharacterOf π χ := by
  have hs : ArtinGalois.Aut.Sph (toG χ) := spherical_formOfCharacter hk
  let c : RamanujanSelberg.G F 1 →* ℂˣ := (Circle.toUnits.comp χ).comp GeneralLinearGroup.det
  have hcc : Continuous c := by
    have h1 : Continuous (toG χ) := (isCuspForm_formOfCharacter hk).cont
    refine Units.continuous_iff.2 ⟨h1, ?_⟩
    exact Continuous.inv₀ h1 (fun g => Circle.coe_ne_zero _)
  obtain ⟨π, hc, hV⟩ := ((hex F).2 (Submodule.span ℂ {toG χ})).2 ⟨c, hcc, fun γ => Units.ext (by
    have e := (isCuspForm_formOfCharacter hk).inv γ 1
    rw [mul_one] at e
    exact e.trans (by simp [toG])), rfl⟩
  have hW := hc.2.1
  have hmem : toG χ ∈ π.V := hV ▸ Submodule.mem_span_singleton_self _
  have hne : toG χ ≠ 0 := (isCuspForm_formOfCharacter hk).ne
  have descentField1 : IsCentralCharacterOf π χ := by
    intro φ hφ z g
    rw [hV, Submodule.mem_span_singleton] at hφ
    obtain ⟨s, rfl⟩ := hφ
    show s * toG χ _ = _ * (s * toG χ g)
    rw [formOfCharacter_mul, show toG χ (RamanujanSelberg.blockScalarDiagonal 1 z) = (χ z : ℂ) by rw [toG, det_diagonalUnit_fin_one]]
    ring
  refine ⟨⟨1, one_pos, toG χ, isCuspForm_formOfCharacter hk⟩, π, rfl, hs, ⟨hc, fun z => ⟨χ z, Circle.norm_coe _, fun φ hφ => ?_⟩,
    hs.mono fun v ⟨b, hb⟩ => ⟨b, hb, hb.1, toG χ, hmem, ?_, fun k hk => funext fun g => hb.2.1 k hk g,
      fun ϖ hϖ i hi => ?_⟩⟩, descentField1⟩
  · rw [hW, Submodule.mem_bot, sub_eq_zero]
    funext g
    exact descentField1 φ hφ z g
  · rw [hW, Submodule.mem_bot]
    exact hne
  · rw [hW, Submodule.mem_bot, sub_eq_zero]
    funext g
    exact hb.2.2 ϖ hϖ i hi g

end ArtinGaloisProofs.e_comp
