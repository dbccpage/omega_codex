import Gln.ArtinConjecture.GaloisFields.NumberFields.Globalization.CompletionEmbedding
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.FieldConstruction
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.globN
open LocalCorrespondence LocalCorrespondence.LF
open DworkFamily.St (Fld Zb Gal DecompositionGroupAt Qb)

theorem per_w (hL : LocalCorrespondence.LLC) (k : Fld) [NumberField k] (w : RamanujanSelberg.Pl k) (y : LF) (jw : Ext (lf w) y) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ (A : Fld) [NumberField A] (hA : k ≤ A) (v1 : RamanujanSelberg.Pl A),
      (letI := ArtinGalois.alg hA; v1.under (𝓞 k) = w) →
      (∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 A) = v1.asIdeal → DecompositionGroupAt Q ⊓ Gal A ≤ Gal K) →
      ∃ (j1 : Ext (lf w) (lf v1)) (i : Ext y (lf v1)), (letI := ArtinGalois.alg hA; j1.Over) ∧ ArtinGalois.DeepPlaceCyclicExtension.Compat jw i j1 := by
  obtain ⟨K, nfK, hkK, u, e, ⟨-, hov, huniq⟩, hsub⟩ := loc_field hL k w y jw
  refine ⟨K, inferInstance, fun A _ hA v1 hv1 hD => ?_⟩
  obtain ⟨j0, hj0, hc⟩ := at_A hL hkK w u e hov huniq A hA v1 hv1 hD
  obtain ⟨i, hi⟩ := ext_of_sub jw j0 fun b => by
    obtain ⟨c, hc1⟩ := hsub b
    obtain ⟨c', hc2⟩ := hc c
    exact ⟨c', hc2.trans hc1⟩
  refine ⟨j0, i, hj0, ?_⟩
  intro w'' w' w0 hi' hj z
  have key : ∀ t, j0.b t = i.b (jw.b t) := fun t => by rw [hi, RingEquiv.symm_apply_apply]
  rw [key (w0.1.1 z), hj z, hi' (jw.b z), ← key z]

end ArtinGaloisProofs.globN

theorem ArtinGalois.GaloisTowerLayers.globalization_holds : ArtinGalois.GaloisTowerLayers.NormalFieldControllingCompletions := by
  unfold ArtinGalois.GaloisTowerLayers.NormalFieldControllingCompletions
  intro hL _ k L _ hkL hLf Z y jw
  have hw := fun w : Z => ArtinGaloisProofs.globN.per_w hL k w.1 (y w) (jw w)
  choose K hKfd hK using hw
  haveI : ∀ w : Z, FiniteDimensional ℚ (K w) := hKfd
  obtain ⟨M, hM⟩ : ∃ M : DworkFamily.St.Fld, M = L ⊔ ⨆ w : Z, K w := ⟨_, rfl⟩
  haveI : FiniteDimensional ℚ M := hM ▸ IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N, hN⟩ : ∃ N : DworkFamily.St.Fld, N = IntermediateField.normalClosure ℚ M DworkFamily.St.Qb := ⟨_, rfl⟩
  haveI : Normal ℚ DworkFamily.St.Qb := IsAlgClosure.normal ℚ DworkFamily.St.Qb
  haveI : FiniteDimensional ℚ N := hN ▸ inferInstance
  haveI : Normal ℚ N := hN ▸ normalClosure.normal ℚ M DworkFamily.St.Qb
  have hMN : M ≤ N := hN ▸ IntermediateField.le_normalClosure M
  have hLN : L ≤ N := le_trans (hM ▸ le_sup_left) hMN
  have hKN : ∀ w : Z, K w ≤ N := fun w =>
    le_trans (le_trans (le_iSup (fun w : Z => K w) w) (hM ▸ le_sup_right)) hMN
  refine ⟨N, inferInstance, hLN, fun g x hx => ?_, fun A _ hA w v1 hv1 hD => ?_⟩
  · exact (IntermediateField.normal_iff_forall_map_le.1 (inferInstance : Normal ℚ N)) (g : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb)
      ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
  · exact hK w A hA v1 hv1 fun Q hQ hQA g hg => ArtinGaloisProofs.PlacesOverExtension.gal_anti (hKN w) (hD Q hQ hQA hg)
