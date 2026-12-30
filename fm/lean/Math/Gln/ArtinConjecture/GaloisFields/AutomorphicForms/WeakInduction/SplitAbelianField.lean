import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedCharacterStatement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (trAt)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem exists_abelian_field_data_split_at (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hW : ArtinGalois.EL.WDa) (hSC : ArtinGalois.AbelianExtensionCharacters.StepChars) (hR1 : ArtinGalois.EL.R1)
    (hDeg : ArtinGalois.AbelianUnramifiedComparison.Deg) (hP2 : MinkowskiUnramifiedCharacter r) (hUnramifiedParameterMatch : UnramifiedParameterMatch) (hA01 : ArtinGalois.FieldTowers.A01')
    (L₀ K₀ : Fld) [NumberField K₀] (hHyp : ArtinGalois.FieldTowers.InducibilityHypothesisPrimeRank L₀ K₀) (σ : RamanujanSelberg.Form K₀) (hσ : Sph σ.φ)
    (hT : HasTowerBaseChanges σ) (φ : Fam K₀) (hφ : OfForm r σ φ) (φ₀ : Fam ℚ) (hφ₀ : Ind φ φ₀)
    (hZf : {l : RamanujanSelberg.Pl ℚ | ¬ (φ₀.fin l).Unr}.Finite) (T : Set (RamanujanSelberg.Pl ℚ)) (hTf : T.Finite) :
    ∃ G : AuxiliaryAbelianFieldData r (ind ℚ (cuspFormDatum σ)) φ₀ {l | ¬ (φ₀.fin l).Unr}, ∀ l ∈ T, G.sp l := by
  set Z0 : Set (RamanujanSelberg.Pl ℚ) := {l | ¬ (φ₀.fin l).Unr} with hZ0
  choose pr hpr using fun l : RamanujanSelberg.Pl ℚ => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.prime_mem l
  let P : Finset ℕ := (hTf.union hZf).toFinset.image pr ∪ (discr K₀).natAbs.primeFactors
  obtain ⟨k, k', hk, hcm, hk', hK, hS, hbf, hG, hab, hsplit, hH'⟩ := hHyp P
  let sp : RamanujanSelberg.Pl ℚ → Prop := fun l => ∃ p : ℕ, p.Prime ∧ (p : 𝓞 ℚ) ∈ l.asIdeal ∧ ArtinGalois.FieldTowers.SplitsCompletely p k'
  have hspTZ : ∀ l, l ∈ T ∨ l ∈ Z0 → sp l := fun l hl =>
    ⟨pr l, (hpr l).1, (hpr l).2, hsplit _ (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨l, (Set.Finite.mem_toFinset _).2 hl, rfl⟩)) (hpr l).1⟩
  have hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K₀ → ArtinGalois.FieldTowers.SplitsCompletely p k' := fun p hp hd =>
    hsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero K₀)⟩)) hp
  obtain ⟨A, hA, hAd⟩ := automorphic_ind_mul_ind_one H.base hA01 K₀ σ hσ hT k k' (L₀ ⊔ k') hS hbf hH' hG hab hdisc
  haveI hAb : IsAbelianGalois ℚ k' := { toIsGalois := hG, is_comm := ⟨hab⟩ }
  obtain ⟨u, α, hu1, hus, hud, hα, hdist, hex⟩ := hSC ℚ k' hAb
  let T' : RamanujanSelberg.RealIsobaricSum ℚ := ⟨Module.finrank ℚ k', α, fun _ => 0⟩
  have hTs : IsSum T' := ⟨fun _ => rfl, fun j => (hα j).1.2.1⟩
  have hsumα : EqAtAlmostAllPlaces (fun v m => ∑ j, cuspFormDatum (α j) v m) (ind ℚ (cuspFormDatum u)) := by
    have e := ((H.base.dict ℚ k').1 u T' hus hTs).1 hex.1
    refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans (Eventually.of_forall fun v m _ => ?_) e
    exact (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary hTs.1 v m).symm
  obtain ⟨cu, θ, hcu, hθi, hθs⟩ := hex.2 a ε r H.isl
  have hd : 0 < Module.finrank ℚ k' := Module.finrank_pos
  obtain ⟨j₀, hj₀⟩ := triv_exists H _ hd α u hα hud hsumα
  choose c hc using fun j => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H (α j) (hα j).1.2.1
  have trivAt : ∀ l, sp l → ∀ j, InertiaActsTriviallyAt r (α j) l ∧ ∀ w, trAt r (α j) l w = 1 := by
    rintro l ⟨p, -, hpl, hs⟩ j
    have h1 := p1 H hR1 hDeg k' (α j) (c j) (hα j).1.1 (hα j).2 (hc j) l p hpl hs
    exact ⟨inertiaActsTriviallyAt_of_trace_eq_one H (hα j).1.2.1 (hα j).1.1 (hc j) h1, fun w =>
      (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_eq H (hα j).1.2.1 (hc j) l w).trans (h1 w)⟩
  have uw_of_unr : ∀ j l, ((c j).fin l).Unr → InertiaActsTriviallyAt r (α j) l := fun j l h =>
    (inertiaActsTriviallyAt_iff_inv_eq_top H (hα j).1.2.1 (hc j) l).2 h.2
  let bad : Set (RamanujanSelberg.Pl ℚ) := {l | ∃ j, ¬ InertiaActsTriviallyAt r (α j) l}
  have bad_finite₂ : bad.Finite := by
    have : bad = ⋃ j, {l | ¬ InertiaActsTriviallyAt r (α j) l} := by ext l; simp [bad]
    rw [this]
    exact Set.finite_iUnion fun j => (Filter.eventually_cofinite.1 (c j).unr).subset fun l hl h => hl (uw_of_unr j l h)
  have hAd' : EqAtAlmostAllPlaces (isobaricSumDatum A) (ind ℚ (cuspFormDatum σ) * ind ℚ (cuspFormDatum u)) :=
    ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hAd) (ae_mul (ae_refl _) (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hud)))
  obtain ⟨X, hX⟩ := (H.main.comp a ε r H.isl ℚ A hA.2).1
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl ℚ ℚ).1 φ₀ θ).1
  have hdφ : HasDat φ (cuspFormDatum σ) := by
    have e := (H.ops.1 a ε r H.isl K₀ K₀).2.2.2.2.2 σ φ
    have := ((H.main.comp a ε r H.isl K₀ (single σ) fun _ => hσ).2 φ (e.2 hφ)).2.1
    rwa [show isobaricSumDatum (single σ) = cuspFormDatum σ from funext₂ (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_single_apply σ)] at this
  have hdcu : HasDat cu (cuspFormDatum u) := by
    have e := (H.ops.1 a ε r H.isl k' k').2.2.2.2.2 u cu
    have := ((H.main.comp a ε r H.isl k' (single u) fun _ => hus).2 cu (e.2 hcu)).2.1
    rwa [show isobaricSumDatum (single u) = cuspFormDatum u from funext₂ (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_single_apply u)] at this
  have hdφ₀ := ((H.ops.2.1 a ε r H.isl ℚ K₀).1 φ φ₀ hφ₀).2.2.2 _ hdφ
  have hdθ := ((H.ops.2.1 a ε r H.isl ℚ k').1 cu θ hθi).2.2.2 _ hdcu
  have hdη := ((H.ops.2.1 a ε r H.isl ℚ ℚ).2.2.1 φ₀ θ η hη).2.2 _ _ hdφ₀ hdθ
  have hdX := ((H.main.comp a ε r H.isl ℚ A hA.2).2 X hX).2.1
  have hn : X.n = η.n := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_unique
    (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_ae hAd' (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.hasDat_rk H.main.llc X hdX)) (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.hasDat_rk H.main.llc η hdη)
  have hnear : ArtinGalois.Par.Near X η :=
    ((H.ops.2.1 a ε r H.isl ℚ ℚ).2.2.2.2.2 X η _ _ hdX hdη).2 ⟨hn, hAd'⟩
  have hex' := hUnramifiedParameterMatch a ε r H.isl K₀ k' σ A φ φ₀ θ η X u cu hφ hφ₀ hu1 hud hcu hθi hη hA hX hnear
  refine ⟨{
    sp := sp
    spZ := fun l hl => hspTZ l (Or.inr hl)
    d := Module.finrank ℚ k'
    α := α
    n1 := fun j => (hα j).1.1
    sph := fun j => (hα j).1.2.1
    dist := hdist
    j₀ := j₀
    triv := hj₀
    trivAt := trivAt
    ram := ?_
    bad := bad
    bad_finite₂ := bad_finite₂
    hbad := fun j l hl => by by_contra h; exact hl ⟨j, h⟩
    bad_not_split := fun l hl hsp => by obtain ⟨j, hj⟩ := hl; exact hj (trivAt l hsp j).1
    A := A
    hA := hA
    dat := ?_
    mem := ?_
    exact := ?_ }, fun l hl => hspTZ l (Or.inl hl)⟩
  · intro j hj T'' hT''
    by_contra hne
    push Not at hne
    have hall : ∀ l, ((c j).fin l).inv = ⊤ := fun l => by
      by_cases hl : l ∈ T''
      · exact (inertiaActsTriviallyAt_iff_inv_eq_top H (hα j).1.2.1 (hc j) l).1 (trivAt l (hT'' l hl) j).1
      · exact (inertiaActsTriviallyAt_iff_inv_eq_top H (hα j).1.2.1 (hc j) l).1 (hne l hl)
    have h1 := hP2 (α j) (c j) (hα j).1 (hc j) hall
    exact hj (hdist j j₀ (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans h1 (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hj₀)))
  · exact ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans hAd' (ae_mul (ae_refl _) (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hsumα))
  · intro i l hl hb
    have hφl : (φ₀.fin l).inv = ⊤ := (not_not.1 hl).2
    have hθl : (θ.fin l).inv = ⊤ := inv_eq_top_of_forall_inertiaActsTriviallyAt H hTs hθs fun j => by
      by_contra h; exact hb ⟨j, h⟩
    have hηl := tensor_inv_eq_top_of_both (hη.1 l) hφl hθl
    have hXl := inv_of_tr hW (η.fin l) (X.fin l) (hex' l (not_not.1 hl)).symm hηl
    exact inertiaActsTriviallyAt_summand_of_inv_eq_top H hA hX hXl i
  · intro l hl w
    rw [← sum_trAt H hR hA hX l w, hex' l (not_not.1 hl), congrFun (hR.2.2.2.1 _ _ _ _ _ _ _ (hη.1 l)) w,
      Pi.mul_apply, sum_trAt H hR hTs hθs l w]

end ArtinGaloisProofs.WeakInductionTransitivity
