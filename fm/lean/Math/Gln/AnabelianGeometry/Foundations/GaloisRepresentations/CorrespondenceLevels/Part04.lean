import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem LtL_existsEquivariantCorrespondence_rel_tr {K H1 H2 V W S1 S2 S1' S2' : Type} [Field K] [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup S1] [Module K S1] [AddCommGroup S2] [Module K S2] [AddCommGroup S1'] [Module K S1']
    [AddCommGroup S2'] [Module K S2'] {ι : Type} [Fintype ι] (η : H1 ≃ₗ[K] H2) (io1 : V →ₗ[K] S1) (io2 : V →ₗ[K] S2)
    (io1' : W →ₗ[K] S1') (io2' : W →ₗ[K] S2') (ps : V →ₗ[K] W) (J : S1' →ₗ[K] H1) (J2 : S2' →ₗ[K] H2)
    (Jv : ι → S1 →ₗ[K] H1) (Jv2 : ι → S2 →ₗ[K] H2) (Ns : ℤ) (hJ : ∀ x, η (J (io1' x)) = J2 (io2' x))
    (hJv : ∀ i x, η (Jv i (io1 x)) = Jv2 i (io2 x)) (hR : Ns • (J ∘ₗ io1' ∘ₗ ps) = (∑ i, Jv i) ∘ₗ io1) :
    Ns • (J2 ∘ₗ io2' ∘ₗ ps) = (∑ i, Jv2 i) ∘ₗ io2 := by
  apply LinearMap.ext; intro x
  have hx := congrArg η (LinearMap.congr_fun hR x)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_zsmul,
    map_sum] at hx ⊢
  rw [hJ] at hx
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => hJv i x

theorem LtL_existsEquivariantCorrespondence_ind_tr {K H1 H2 V S1 S2 : Type} [Field K] [AddCommGroup H1] [Module K H1]
    [AddCommGroup H2] [Module K H2] [AddCommGroup V] [Module K V]
    [AddCommGroup S1] [Module K S1] [AddCommGroup S2] [Module K S2] {ι : Type} [Fintype ι] {m : ℕ}
    (η : H1 ≃ₗ[K] H2) (io1 : V →ₗ[K] S1) (io2 : V →ₗ[K] S2) (Jw : Fin m → ι → S1 →ₗ[K] H1)
    (Jw2 : Fin m → ι → S2 →ₗ[K] H2) (hJ : ∀ q i x, η (Jw q i (io1 x)) = Jw2 q i (io2 x))
    (hli : LinearIndependent K fun q => (∑ i, Jw q i) ∘ₗ io1) :
    LinearIndependent K fun q => (∑ i, Jw2 q i) ∘ₗ io2 := by
  let Φ : (V →ₗ[K] H1) →ₗ[K] (V →ₗ[K] H2) := LinearMap.llcomp K V H1 H2 η.toLinearMap
  have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr fun f g hfg =>
    LinearMap.ext fun x => η.injective (LinearMap.congr_fun hfg x)
  have h := hli.map' Φ hker
  have e : (fun q => (∑ i, Jw2 q i) ∘ₗ io2) = Φ ∘ fun q => (∑ i, Jw q i) ∘ₗ io1 := by
    funext q
    apply LinearMap.ext; intro x
    simp only [Function.comp, Φ, LinearMap.llcomp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearEquiv.coe_coe, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hJ q i x).symm
  rw [e]; exact h

end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}
  {k2 : FinitePadicSubfield l} {ρ2 : ℝ} {f2 : ℕ} {R2 : Type} [NormedCommRing R2] {P2 : HeightTwoPeriodRing k2 ρ2 f2 R2} {r2 : ℕ} {S2 : Sv P2 r2}

theorem exists_Lt_add_ct (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    (u : PtL a (M.Fb i)) : ∃ c x y, M.LiftsAffineCoordinates a i (u + ct a c) x y := by
  obtain ⟨k₀, hk⟩ := hG3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, aB, ⟨Y⟩⟩ := (hk k ρ f R P).2 E
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  obtain ⟨⟨c, p, δ, hN⟩, -⟩ := hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u
  obtain ⟨-, -, x, hx, y, hy, hco, -⟩ := hN
  exact ⟨c, x, y, hx, hy, hco⟩

theorem Uc_compatible_of_two_levels (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (E2 : El P2 b a ε)
    (X2 : ModelInDiscsAtInfinity M τ S2.C) (η : E.toSv.Z ≃ₗ[ℚ_[l]] E2.toSv.Z)
    (hη : ∀ i i' u u' x y j j', M.V i = M.V i' → M.LiftsAffineCoordinates a i u x y → M.LiftsAffineCoordinates a i' u' x y → IsInducedByPoint X E i u j →
      IsInducedByPoint X2 E2 i' u' j' → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j' z') :
    ∀ i u j j2, IsInducedByPoint X E i u j → IsInducedByPoint X2 E2 i u j2 → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j2 z' := by
  intro i u j j2 hj hj2 v z z' hz hz'
  obtain ⟨c, x, y, hLt⟩ := exists_Lt_add_ct hG3 hY0 hU0 X E i u
  exact hη i i (u + ct a c) (u + ct a c) x y j j2 rfl hLt hLt ((Uc_add_ct_iff X E i u c j).mpr hj)
    ((Uc_add_ct_iff X2 E2 i u c j2).mpr hj2) v z z' hz hz'

theorem Uc_compatible_of_chart_change (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (E2 : El P2 b a ε)
    (t2 : F) (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U)
    (X2 : ModelInDiscsAtInfinity {M with t := t2, ff := h} τ S2.C) (η : E.toSv.Z ≃ₗ[ℚ_[l]] E2.toSv.Z)
    (hη : ∀ i i' u u' x y j j', M.V i = GaussModel.V {M with t := t2, ff := h} i' → M.LiftsAffineCoordinates a i u x y →
      GaussModel.LiftsAffineCoordinates {M with t := t2, ff := h} a i' u' x y → IsInducedByPoint X E i u j →
      IsInducedByPoint X2 E2 i' u' j' → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j' z') :
    ∀ i u j j2, IsInducedByPoint X E i u j → IsInducedByPoint X2 E2 i u j2 → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j2 z' := by
  intro i u j j2 hj hj2 v z z' hz hz'
  obtain ⟨c, x, y, hLt⟩ := exists_Lt_add_ct hG3 hY0 hU0 X E i u
  exact hη i i (u + ct a c) (u + ct a c) x y j j2 rfl hLt hLt ((Uc_add_ct_iff X E i u c j).mpr hj)
    ((Uc_add_ct_iff X2 E2 i u c j2).mpr hj2) v z z' hz hz'

end D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}
  {k2 : FinitePadicSubfield l} {ρ2 : ℝ} {f2 : ℕ} {R2 : Type} [NormedCommRing R2] {P2 : HeightTwoPeriodRing k2 ρ2 f2 R2} {r2 : ℕ} {S2 : Sv P2 r2}
  {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {r' r2' : ℕ} {S' : Sv P r'}
  {S2' : Sv P2 r2'} {t2 : F}
  {h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U}

theorem LtL_existsEquivariantCorrespondence_H4_rel (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C) (E : El P b a ε)
    (E2 : El P2 b a ε) (X2 : ModelInDiscsAtInfinity {M with t := t2, ff := h} τ S2.C) (X2' : ModelInDiscsAtInfinity M' τ' S2'.C)
    (η : E.toSv.Z ≃ₗ[ℚ_[l]] E2.toSv.Z) {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W]
    [Module ℚ_[l] W] (io : V →ₗ[ℚ_[l]] S.Z) (io2 : V →ₗ[ℚ_[l]] S2.Z) (io' : W →ₗ[ℚ_[l]] S'.Z)
    (io2' : W →ₗ[ℚ_[l]] S2'.Z) (ps : V →ₗ[ℚ_[l]] W) (sq : V → ℕ → Pic Ω F) (sq' : W → ℕ → Pic Ω F')
    (hI1 : ∀ x, X.PicardSequenceMapsTo (sq x) (io x)) (hI2 : ∀ x, X2.PicardSequenceMapsTo (sq x) (io2 x)) (hI1' : ∀ x, X'.PicardSequenceMapsTo (sq' x) (io' x))
    (hI2' : ∀ x, X2'.PicardSequenceMapsTo (sq' x) (io2' x))
    (tsrc : ∀ i u j j2, IsInducedByPoint X E i u j → IsInducedByPoint X2 E2 i u j2 → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j2 z')
    (ttgt : ∀ i u j j2, IsInducedByPoint X' E i u j → IsInducedByPoint X2' E2 i u j2 → ∀ v z z', X'.PicardSequenceMapsTo v z → X2'.PicardSequenceMapsTo v z' → η (j z) = j2 z')
    (i' : Fin M'.n) (u' : PtL a (M'.Fb i')) (vs : ∀ i, PtL a (M.Fb i)) (Ns : ℤ)
    (hR : ∀ (J : CoverHom E S') (Jv : Fin M.n → CoverHom E S), IsInducedByPoint X' E i' u' J → (∀ i, IsInducedByPoint X E i (vs i) (Jv i)) →
      Ns • (J ∘ₗ io' ∘ₗ ps) = (∑ i, Jv i) ∘ₗ io) :
    ∀ (J2 : CoverHom E2 S2') (Jv2 : Fin M.n → CoverHom E2 S2), IsInducedByPoint X2' E2 i' u' J2 → (∀ i, IsInducedByPoint X2 E2 i (vs i) (Jv2 i)) →
      Ns • (J2 ∘ₗ io2' ∘ₗ ps) = (∑ i, Jv2 i) ∘ₗ io2 := by
  intro J2 Jv2 hJ2 hJv2
  obtain ⟨J, hJ, -⟩ := existsUnique_Uc hG3 hY0 hU0 X' E i' u'
  choose Jv hJv using fun i => (existsUnique_Uc hG3 hY0 hU0 X E i (vs i)).exists
  exact LtL_existsEquivariantCorrespondence_rel_tr η io io2 io' io2' ps J J2 Jv Jv2 Ns
    (fun x => ttgt _ _ J J2 hJ hJ2 _ _ _ (hI1' x) (hI2' x))
    (fun i x => tsrc i _ (Jv i) (Jv2 i) (hJv i) (hJv2 i) _ _ _ (hI1 x) (hI2 x)) (hR J Jv hJ hJv)

theorem LtL_existsEquivariantCorrespondence_H4_ind (hG3 : G3) (hY0 : Y0) (hU0 : U0) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε)
    (E2 : El P2 b a ε) (X2 : ModelInDiscsAtInfinity {M with t := t2, ff := h} τ S2.C)
    (η : E.toSv.Z ≃ₗ[ℚ_[l]] E2.toSv.Z) {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (io : V →ₗ[ℚ_[l]] S.Z) (io2 : V →ₗ[ℚ_[l]] S2.Z) (sq : V → ℕ → Pic Ω F)
    (hI1 : ∀ x, X.PicardSequenceMapsTo (sq x) (io x)) (hI2 : ∀ x, X2.PicardSequenceMapsTo (sq x) (io2 x))
    (tsrc : ∀ i u j j2, IsInducedByPoint X E i u j → IsInducedByPoint X2 E2 i u j2 → ∀ v z z', X.PicardSequenceMapsTo v z → X2.PicardSequenceMapsTo v z' → η (j z) = j2 z')
    {m : ℕ} (wq : Fin m → ∀ i, PtL a (M.Fb i))
    (hI : ∀ Jw : Fin m → Fin M.n → CoverHom E S, (∀ q i, IsInducedByPoint X E i (wq q i) (Jw q i)) →
      LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ io) :
    ∀ Jw2 : Fin m → Fin M.n → CoverHom E2 S2, (∀ q i, IsInducedByPoint X2 E2 i (wq q i) (Jw2 q i)) →
      LinearIndependent ℚ_[l] fun q => (∑ i, Jw2 q i) ∘ₗ io2 := by
  intro Jw2 hJw2
  choose Jw hJw using fun q i => (existsUnique_Uc hG3 hY0 hU0 X E i (wq q i)).exists
  exact LtL_existsEquivariantCorrespondence_ind_tr η io io2 Jw Jw2
    (fun q i x => tsrc i _ _ _ (hJw q i) (hJw2 q i) _ _ _ (hI1 x) (hI2 x)) (hI Jw hJw)

end D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem LtL_existsEquivariantCorrespondence_H4_holds (hN1 : N1) (hG1 : G1) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hCH : ChartEnlargementStatement) : LevelTransfer := by
  intro l _ Ω κ F F' _ _ _ _ _ _ b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ' t2 h hdisc hOv L L2 n u u' N0 ps v Ns m w
    hl hSs hBl hBl2 hRel hInd
  have hds : ∀ s, ∃ s', M.V (L.X.w s).1 = GaussModel.V {M with t := t2, ff := h} (L2.X.w s').1 ∧
      ∀ Q, M.PlaceReducesTo₂ Q (L.X.w s) ↔ GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h} Q (L2.X.w s') := by
    intro s
    obtain ⟨s', hs'⟩ := (L2.X.pl.2.2.2.1 (L.X.w s)).mp (hdisc _ ((L.X.pl.2.2.2.1 (L.X.w s)).mpr ⟨s, rfl⟩))
    exact ⟨s', by rw [hs'], fun Q => by rw [hs']; exact (hOv _ Q).symm⟩
  have hdt : ∀ s, ∃ s', M'.V (L.X'.w s).1 = M'.V (L2.X'.w s').1 ∧
      ∀ Q, M'.PlaceReducesTo₂ Q (L.X'.w s) ↔ M'.PlaceReducesTo₂ Q (L2.X'.w s') := by
    intro s
    obtain ⟨s', hs'⟩ := (L2.X'.pl.2.2.2.1 (L.X'.w s)).mp ((L.X'.pl.2.2.2.1 (L.X'.w s)).mpr ⟨s, rfl⟩)
    exact ⟨s', by rw [hs'], fun Q => by rw [hs']⟩
  obtain ⟨-, η1, hη1t, hη1⟩ := hCH l L.f L.r L.k1 L.rh L.R Ω κ F L.B L.P b e ε L.E L2.f L2.r L2.k1 L2.rh L2.R
    L2.P L2.E M {M with t := t2, ff := h} τ L.S L2.S L.X L2.X hds
  obtain ⟨-, η2, hη2t, hη2⟩ := hCH l L.f L.r' L.k1 L.rh L.R Ω κ F' L.B L.P b e ε L.E L2.f L2.r' L2.k1 L2.rh L2.R
    L2.P L2.E M' M' τ' L.S' L2.S' L.X' L2.X' hdt
  have heq : ∀ z, η2 z = η1 z := fun z => eq_of_tc_gamma_at_eq hG1 hN1 L2.E (fun n => by rw [hη1t, hη2t])
  have tsrc := Uc_compatible_of_chart_change hG3 hY0 hU0 L.X L.E L2.E t2 h L2.X η1 hη1
  have ttgt := Uc_compatible_of_two_levels hG3 hY0 hU0 L.X' L.E L2.E L2.X' η2 hη2
  have Ic1 := L.ok.2.2.2.1
  have Ic1' := L.ok.2.2.2.2.1
  have Ic2 := L2.ok.2.2.2.1
  have Ic2' := L2.ok.2.2.2.2.1
  have ttgt' : ∀ i u j j2, IsInducedByPoint L.X' L.E i u j → IsInducedByPoint L2.X' L2.E i u j2 → ∀ v z z', L.X'.PicardSequenceMapsTo v z →
      L2.X'.PicardSequenceMapsTo v z' → η1 (j z) = j2 z' := fun i u j j2 hj hj2 v z z' hz hz' =>
    (heq (j z)).symm.trans (ttgt i u j j2 hj hj2 v z z' hz hz')
  have hR2 := fun s : (Σ i, Fin (n i)) => LtL_existsEquivariantCorrespondence_H4_rel hG3 hY0 hU0 L.X L.X' L.E L2.E L2.X L2.X' η1 L.io L2.io
    L.io' L2.io' ps _ _ Ic1 Ic2 Ic1' Ic2' tsrc ttgt' s.1 (u' s.1 s.2) (v s) (Ns s) (hRel s)
  have hI2 := LtL_existsEquivariantCorrespondence_H4_ind hG3 hY0 hU0 L.X L.E L2.E L2.X η1 L.io L2.io _ Ic1 Ic2 tsrc w hInd
  exact ⟨hR2, hI2⟩

end PadicSections.G.LocalCurveModels
