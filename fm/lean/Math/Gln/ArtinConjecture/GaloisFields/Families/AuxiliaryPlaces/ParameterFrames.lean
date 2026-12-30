import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.LocalIdentification
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Existence
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (WD lf)
variable {B : Base} {D : Datum B} {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K}

section tw
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem th2 (g : GL (Fin N) x.K) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := Units.ext (by rfl)

theorem continuous_thetaGL : Continuous (inverseTransposeHom₄ : GL (Fin N) x.K →* GL (Fin N) x.K) := by
  rw [Units.continuous_iff]
  exact ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose, Units.continuous_val.matrix_transpose⟩

def thI (σ : LocalCorrespondence.Irr x N) : LocalCorrespondence.Irr x N :=
  @LocalCorrespondence.Irr.mk x N σ.V σ.addCommGroup₂ σ.mod (σ.π.comp inverseTransposeHom₄)
    (fun a => (σ.smooth a).preimage continuous_thetaGL)
    ((OrderIso.isSimpleOrder_iff (α := Subrepresentation (σ.π.comp inverseTransposeHom₄)) (β := Subrepresentation σ.π)
      { toFun := fun p => ⟨p.toSubmodule, fun g v hv => by
          rw [show g = inverseTransposeHom₄ (inverseTransposeHom₄ g) from (th2 g).symm]
          exact p.apply_mem_toSubmodule (inverseTransposeHom₄ g) hv⟩
        invFun := fun p => ⟨p.toSubmodule, fun g v hv => p.apply_mem_toSubmodule (inverseTransposeHom₄ g) hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }).2 σ.irr)

theorem thetaTwist_isThetaTwist (σ : LocalCorrespondence.Irr x N) : IsThTw σ (thI σ) :=
  ⟨(LinearEquiv.refl ℂ σ.V : (thI σ).V ≃ₗ[ℂ] σ.V), fun _ _ => rfl⟩

end tw

theorem str_iff (hv : PlaceLiesAbove w (D.q i n)) : Str D w ↔ PlaceLiesAbove w (D.qt i n) := by
  rw [Str, if_neg (p_not_mem hv)]
  refine ⟨fun ⟨i', n', h⟩ => ?_, fun h => ⟨i, n, h⟩⟩
  have hFk : D.F ≤ B.E ⊔ D.F := le_sup_right
  have hu := ((ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK _ _).1 hv).symm
  have h' := (ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn ArtinGaloisProofs.LevelGaloisStability.E_sup_F_le_K w _).1 h
  have hq : D.q i' n' = D.q i n := HeightOneSpectrum.ext (by
    ext x
    rw [← hu, ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.mem_asIdeal_iff_incl_mem_of_liesOver hFk (D.hqt i' n') x, h', ArtinGaloisProofs.LevelGaloisStability.dn, ArtinGaloisProofs.LevelGaloisStability.dn, Ideal.mem_comap, Ideal.mem_comap]
    rfl)
  obtain ⟨rfl, rfl⟩ : i' = i ∧ n' = n := by simpa using D.hq (a₁ := (i', n')) (a₂ := (i, n)) hq
  exact h

theorem frame_ex (hv : PlaceLiesAbove w (D.q i n)) (σ : LocalCorrespondence.Irr (lf w) D.N) :
    ∃ (σ' : LocalCorrespondence.Irr (lf w) D.N) (e : σ'.V ≃ₗ[ℂ] σ.V), (∀ g v, e (σ'.π g v) = σ.π (th w g) (e v)) ∧
      (PlaceLiesAbove w (D.qt i n) → σ' = σ) ∧ (¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ σ') := by
  by_cases hs : Str D w
  · refine ⟨σ, LinearEquiv.refl ℂ _, fun g v => ?_, fun _ => rfl, fun h => absurd ((str_iff hv).1 hs) h⟩
    simp [th, hs]
  · obtain ⟨e, he⟩ := thetaTwist_isThetaTwist σ
    refine ⟨thI σ, e, fun g v => ?_, fun h => absurd ((str_iff hv).2 h) hs, fun _ => thetaTwist_isThetaTwist σ⟩
    rw [he g v, show th w g = inverseTransposeHom₄ g by simp [th, hs]]

theorem sum_frame (hS : StrongMultiplicityOneHypothesis) (hK : GelfandKazhdanDuality) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ) {σ σ' : LocalCorrespondence.Irr (lf w) D.N} (hσ : ArtinGalois.Aut.Loc w φ σ)
    (h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ) (h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ σ')
    {V V' : WD (lf w) D.N} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) (hV1 : PlaceLiesAbove w (D.qt i n) → V' = V)
    (hV2 : ¬ PlaceLiesAbove w (D.qt i n) → WD.IsDual V V') {U : Fin D.N → WD (lf w) 1}
    (hU : WD.IsSum U 0 (r (lf w) D.N σ')) :
    ∃ W : Fin D.N → WD (lf w) 1, WD.IsSum W 0 V' ∧ ∀ k g, ArtinGaloisProofs.F8_blocks.weilCharacterValue (W k) g = ArtinGaloisProofs.F8_blocks.weilCharacterValue (U k) g := by
  have hiso := ((hS D.K D.N φ (ArtinGaloisProofs.F8_blocks.N_pos D) hcu).1 ar ε r hL w).2.1 _ _
    (show ArtinGalois.Aut.HasFiniteLocalParameter r w φ (r (lf w) D.N σ) from ⟨σ, hσ, ⟨1, by simp, fun w => by simp⟩⟩) hV
  by_cases ho : PlaceLiesAbove w (D.qt i n)
  · rw [h1 ho] at hU
    rw [hV1 ho]
    exact ⟨U, ArtinGaloisProofs.l3b.isSum_of_iso₂ hU hiso, fun _ _ => rfl⟩
  · have hd := hL.2.2.dual (lf w) D.N σ σ' (hK _ _ _ _ (h2 ho))
    obtain ⟨W, hW, hWc⟩ := ArtinGaloisProofs.F8_blocks.dual_sum hU (ArtinGaloisProofs.LocalParameterResInd.dual_symm hd)
    obtain ⟨W2, hW2, hW2c⟩ := ArtinGaloisProofs.F8_blocks.dual_sum (ArtinGaloisProofs.l3b.isSum_of_iso₂ hW hiso) (hV2 ho)
    exact ⟨W2, hW2, fun k g => by rw [hW2c, hWc, inv_inv]⟩

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
