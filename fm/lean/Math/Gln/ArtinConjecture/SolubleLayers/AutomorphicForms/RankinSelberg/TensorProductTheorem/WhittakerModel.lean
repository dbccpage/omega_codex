import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConjugatePolarised
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ConjugatePlace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.DualUniqueness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedParameter.SphericalVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
open NumberField Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Tens
open ArtinGalois.SliceCentralCharacter ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mz
open ArtinGalois.PW (conjOf places)
open ArtinGaloisProofs.F8B_tw (dualIrr conjIrr)
open ArtinGaloisProofs.ConjugateCompletionIso (E E_cont E_alg E_uniq)
open ArtinGalois.Aut (Loc)
variable {k : DworkFamily.St.Fld} [NumberField k] {N n : ℕ} {w u : RamanujanSelberg.Pl k}

theorem whittakerModel_map {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} {ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) u)} (f : AdelicSymplecticBasics.Fv k w →+* AdelicSymplecticBasics.Fv k u) (T : ρ.Y →ₗ[ℂ] ρ'.Y)
    (e : ∀ g y, T (ρ.π g y) = ρ'.π (GeneralLinearGroup.map f g) (T y)) {ψ : AddChar _ Circle} {ψ' : AddChar _ Circle} (h : ∀ x, ψ' (f x) = ψ x) {W}
    (m : W ∈ AutomorphicRepresentationsGL.Wh ρ' ψ') (s : Function.Surjective T) : (fun g => W (GeneralLinearGroup.map f g)) ∈ AutomorphicRepresentationsGL.Wh ρ ψ := by
  obtain ⟨L, hL, y, rfl⟩ := m
  obtain ⟨y, rfl⟩ := s y
  refine ⟨L ∘ₗ T, fun u m y => ?_, y, funext fun g => congrArg L (e g y).symm⟩
  rw [LinearMap.comp_apply, e, hL _ (m.map f), ← h]
  congr 3
  simp [SymplecticTransfer.supA, apply_ite f]

theorem whittakerModel_eq_of_iso {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (ψ) : AutomorphicRepresentationsGL.Wh ρ ψ = AutomorphicRepresentationsGL.Wh ρ' ψ :=
  have key {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → AutomorphicRepresentationsGL.Wh ρ' ψ ⊆ AutomorphicRepresentationsGL.Wh ρ ψ := fun ⟨T, e⟩ _ m =>
    whittakerModel_map (.id _) T.toLinearMap e (fun _ => rfl) m T.surjective
  (key (let ⟨T, e⟩ := h; ⟨T.symm, fun g y => T.injective (by simp [e])⟩)).antisymm (key h)

theorem whittakerModel_eq_rp0 (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (ψ) : σ.Wh ψ = AutomorphicRepresentationsGL.Wh (ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 σ) ψ := LocalCorrespondence.generic_induced_data_holds.wh _ _ σ ψ

theorem isDual_dualIrr (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) : σ.IsDual (dualIrr σ) := by
  obtain ⟨P, hm, ho⟩ := ArtinGaloisProofs.F8B_tw.ex_lies w
  exact (LocalCorrespondence.generic_induced_data_holds.dual _ _ _ _).2 ((LocalLanglandsCorrespondence.recs.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).gk ⟨k, inferInstance, w, P, hm, ho⟩ N σ.rp (dualIrr σ).rp (LocalCorrespondence.generic_induced_data_holds.good _ _ σ)
    ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)

variable [IsCMField k] {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {f : RamanujanSelberg.G k (2 * n + 1) → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))}

theorem whittakerModel_eq_loc {σ} (l : RamanujanSelberg.Link f π) (h : Loc w f σ) (ψ) : σ.Wh ψ = AutomorphicRepresentationsGL.Wh (π.loc w) ψ :=
  (whittakerModel_eq_rp0 σ ψ).trans (whittakerModel_eq_of_iso (ArtinGaloisProofs.UnramifiedWeilDeligneSum.component_iso_local_of_linked (Nat.succ_pos _) h π l) ψ)

theorem conjugateWhittakerFunction_mem_iff (g : GlobalChoices k) (m : IsFormOfMember τ f) (l : RamanujanSelberg.Link f π) {σ σ'} (h : Loc w f σ) (d : σ.IsDual σ') (W) :
    ConjugateWhittakerFunction w W ∈ σ'.Wh ((g.Z (2 * n + 1)).ψl w)⁻¹ ↔ W (conjOf w) ∈ AutomorphicRepresentationsGL.Wh (π.loc (conjOf w)) ((g.Z (2 * n + 1)).ψl (conjOf w)) := by
  have ex : ∃ e : (conjOf w).adicCompletion k ≃+* w.adicCompletion k, Continuous e ∧
    ∀ x : k, e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) := ⟨E w, E_cont w, E_alg w⟩
  have : ConjugateWhittakerFunction w W = fun y => W (conjOf w) (GeneralLinearGroup.map (E w).symm.toRingHom y) := funext fun y => by
    rw [ConjugateWhittakerFunction, cjE, dif_pos ex, RingEquiv.ext (E_uniq w _ ex.choose_spec.1 ex.choose_spec.2)]
  have key (u : RamanujanSelberg.Pl k) (eu : u = AutomorphicRepresentationsGL.plE (ConjPol.cc k) w) (e : AdelicSymplecticBasics.Fv k u ≃+* AdelicSymplecticBasics.Fv k w) (c : Continuous e)
      (a : ∀ x : k, e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x)) (ψ : AddChar _ Circle) (ψ' : AddChar _ Circle) (p : ∀ z, ψ' z = ψ (e z))
      (W : AutomorphicComparison.GLv (Fin (2 * n + 1)) u → ℂ) :
      (fun y => W (GeneralLinearGroup.map e.symm.toRingHom y)) ∈ AutomorphicRepresentationsGL.Wh (ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (dualIrr σ)) ψ ↔ W ∈ AutomorphicRepresentationsGL.Wh (π.loc u) ψ' := by
    subst eu
    obtain rfl : e = AutomorphicRepresentationsGL.completionTransportEquiv (ConjPol.cc k) w := DFunLike.coe_injective ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap k _).equalizer c
      (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w) (funext fun x => (a x).trans (AutomorphicRepresentationsGL.completionTransportEquiv_toV (σ := ConjPol.cc k) w x).symm))
    rw [← whittakerModel_eq_of_iso (ArtinGaloisProofs.UnramifiedWeilDeligneSum.component_iso_local_of_linked (Nat.succ_pos _) (ConjPol.loc m.2.1.2.2 h) π l)]
    refine ⟨fun m => ?_, fun m => whittakerModel_map (ρ := ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (dualIrr σ)) (ρ' := ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (conjIrr (ConjPol.cc k) (dualIrr σ))) _ .id
      (fun g y => congrArg ((dualIrr σ).π · y) (ArtinGaloisProofs.F8B_tw.localTransport_localTransportInv (ConjPol.cc k) w g).symm) (fun x => by simp [p]) m Function.surjective_id⟩
    have := whittakerModel_map (ρ' := ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (dualIrr σ)) (ρ := ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (conjIrr (ConjPol.cc k) (dualIrr σ))) (AutomorphicRepresentationsGL.completionTransportEquiv (ConjPol.cc k) w).toRingHom .id
      (fun _ _ => rfl) (fun x => (p x).symm) m Function.surjective_id
    exact Set.mem_of_eq_of_mem (funext fun g => congrArg W (Units.ext (Matrix.ext fun _ _ => ((AutomorphicRepresentationsGL.completionTransportEquiv (ConjPol.cc k) w).symm_apply_apply _).symm))) this
  rw [this]
  exact (Set.ext_iff.1 ((whittakerModel_eq_rp0 σ' _).trans (whittakerModel_eq_of_iso (ρ' := ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 (dualIrr σ)) ((LocalCorrespondence.generic_induced_data_holds.iso _ _ _ _).1 (ArtinGaloisProofs.SplitPlacesMass.dual_iso d (isDual_dualIrr σ))) _)) _).trans
    (key _ (by
      have ex : ∃ u, UnitaryTraceFormula.IsConjugatePlace w u := ⟨_, ConjPol.conjPl_iff.2 rfl⟩
      rw [conjOf, dif_pos ex]; exact ConjPol.conjPl_iff.1 ex.choose_spec) (E w) (E_cont w) (E_alg w) _ _
      (fun z => (ArtinGaloisProofs.AdditiveCharacterNormalisation.localAdditiveCharacter_conjOf g _ w z).trans (AddChar.inv_apply' _ _).symm) _)

theorem inMod2_iff (g : GlobalChoices k) (m : IsFormOfMember τ f) (l : ∀ f, IsFormOfMember τ f → RamanujanSelberg.Link f π) (E₀) (W) :
    InMod2 g E₀ τ W ↔ SphOff E₀ W ∧ ∀ w, W w ∈ AutomorphicRepresentationsGL.Wh (π.loc w) ((g.Z (2 * n + 1)).ψl w) := by
  have pS (v h) : (g.Qs v h).D.ψ = (g.Z (2 * n + 1)).ψl (g.Qs v h).w := DFunLike.ext _ _ fun y => ((g.hs v h).2.2.2 y).trans (ArtinGaloisProofs.AdditiveCharacterNormalisation.localAdditiveCharacter_eq_single g _ _ y).symm
  have pI (v h) : (g.Qi v h).Dx.ψ = (g.Z (2 * n + 1)).ψl (g.Qi v h).w := DFunLike.ext _ _ fun y => ((g.hi v h).2.2.2 y).trans (ArtinGaloisProofs.AdditiveCharacterNormalisation.localAdditiveCharacter_eq_single g _ _ y).symm
  simp only [InMod2, InMod, pS, pI]
  refine ⟨fun ⟨⟨s, on⟩, off⟩ => ⟨s, fun w => ?_⟩, fun ⟨s, h⟩ => ⟨⟨s, fun v _ => ⟨fun _ f _ _ m c d =>
    ⟨(whittakerModel_eq_loc (l f m) c _).ge (h _), (conjugateWhittakerFunction_mem_iff g m (l f m) c d W).2 (h _)⟩, fun _ f _ m c => (whittakerModel_eq_loc (l f m) c _).ge (h _)⟩⟩,
    fun w _ f _ m c => (whittakerModel_eq_loc (l f m) c _).ge (h _)⟩⟩
  have ex (w : RamanujanSelberg.Pl k) : ∃ σ, Loc w f σ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨_, Nat.succ_pos _, f, m.1⟩ m.2.1.2.2.1 w
  choose σ c using ex
  by_contra no
  refine no ((whittakerModel_eq_loc (l f m) (c w) _).le (off w (fun v hv => ?_) f _ m (c w)))
  by_cases h : (places k).split v
  · obtain ⟨a, b⟩ := (on v hv).1 h f _ _ m (c _) (isDual_dualIrr _)
    rw [← (g.hs v h).1]
    constructor <;> rintro rfl
    exacts [no ((whittakerModel_eq_loc (l f m) (c _) _).le a), no ((conjugateWhittakerFunction_mem_iff g m (l f m) (c _) (isDual_dualIrr _) W).1 b)]
  · rw [show conjOf v.1 = v.1 from not_not.1 h, and_self, ← (g.hi v h).1]
    rintro rfl
    exact no ((whittakerModel_eq_loc (l f m) (c _) _).le ((on v hv).2 h f _ m (c _)))

end ArtinSoluble.X.A12.Tens
