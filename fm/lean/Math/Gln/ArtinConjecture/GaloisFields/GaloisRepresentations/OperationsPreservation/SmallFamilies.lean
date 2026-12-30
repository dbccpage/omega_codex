import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.DeterminantCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem small_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) {V : WD x n} (hV : SmallF V) : SmallF (h ▸ V : WD x m) := by
  subst h; exact hV

theorem ext_above (hLLC : LocalCorrespondence.LLC) (v : RamanujanSelberg.Pl F) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v})
      (e : ∀ i, LocalCorrespondence.Ext (lf v) (lf (w i).1)), ∀ i, (e i).Over := by
  haveI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).fintype
  refine ⟨_, inferInstance, Equiv.refl _, ?_⟩
  have h : ∀ i : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf i.1), e.Over := by
    rintro ⟨w, rfl⟩
    exact hLLC.2.1.2.2 F K w
  choose e he using h
  exact ⟨e, he⟩

theorem ind_small (hM : Main) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (hs : Small φ') : Small φ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨ι, _, w, e, he⟩ := ext_above (K := K) hM.llc v
    exact small_ind e (h1 v ι w e he) fun i => hs.1 _
  · rw [h2]
    refine smallR_sum _ _ fun w _ => ?_
    split_ifs with hw
    · exact hs.2.1 _ _
    · exact smallR_weilInductionComplexReal (hs.2.2 _ _)
  · rw [h3]
    refine smallC_sum _ _ fun w _ => ?_
    split_ifs with hw
    · exact smallC_orient _ _ (hs.2.2 _ _)
    · exact ⟨fun c hc => absurd hc (Multiset.notMem_zero c), Multiset.map_zero _⟩

theorem res_small (hM : Main) {φ : Fam F} {φ' : Fam K} (h : Res φ φ') (hs : Small φ) : Small φ' := by
  obtain ⟨e0, f1, f2, f3, f4⟩ := h
  refine ⟨fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hM.llc.2.1.2.2 F K w
    exact small_res e (f1 w e he) (small_cast e0 (hs.1 _))
  · rw [f2 w hw (hw.comap _)]
    exact hs.2.1 _ _
  · rcases (w.comap (algebraMap F K)).isReal_or_isComplex with hv | hv
    · rw [f3 w hw hv]; exact small_restrict_real_complex (hs.2.1 _ _)
    · rw [f4 w hw hv]; exact smallC_orient _ _ (hs.2.2 _ _)

theorem dual_small {φ η : Fam F} (h : Dual φ η) (hs : Small φ) : Small η := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨fun v => small_dual ⟨e, h1 v⟩ (hs.1 v), fun w hw => by rw [h2]; exact smallR_dual (hs.2.1 w hw),
    fun w hw => by rw [h3]; exact smallC_dual (hs.2.2 w hw)⟩

theorem small_of_hecke_twist {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hM : Main) (hO : OpsEx) (hk : HeckeCharacterRankOneForm) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {φ η : Fam F} (h : IsHeckeCharacterTwist r φ η) (hs : Small φ) : Small η := by
  obtain ⟨χ, c, hn, hc, t1, t2, t3⟩ := h
  have hc1 : c.n = 1 := chr_n ⟨χ, hn, hc⟩
  obtain ⟨sR, sC⟩ := chr_shape hM hL (r := r) ⟨χ, hn, hc⟩
  have hsc : Small c := hM.small a ε r hL F (single χ) c
    ⟨fun _ => rfl, fun _ => ArtinGaloisProofs.e_r1.sph_one hk χ hn⟩ (((hO a ε r hL F F).2.2.2.2.2 χ c).2 hc)
  refine ⟨fun v => smallF_tensor_character hc1 (t1 v) (hs.1 v) (hsc.1 v), fun w hw => ?_, fun w hw => ?_⟩
  · rw [t2]
    obtain ⟨e, t, he⟩ := sR w hw
    exact smallR_tensor_of_zero (hs.2.1 w hw) fun b hb => by rw [he, Multiset.mem_singleton] at hb; rw [hb]
  · rw [t3]
    obtain ⟨k, t, he⟩ := sC w hw
    exact smallC_tensor_of_re_zero (hs.2.2 w hw) fun b hb => by rw [he, Multiset.mem_singleton] at hb; rw [hb]; simp

end ArtinGaloisProofs.SmallnessUnderOperations
