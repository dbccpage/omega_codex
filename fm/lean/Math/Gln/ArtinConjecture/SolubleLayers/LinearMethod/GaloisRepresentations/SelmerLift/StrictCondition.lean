import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.PairExistence
noncomputable section
namespace ArtinSoluble.L.Rep
open R Setting IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : Slice D} {B : D.Layer} {Q : Finset D.Probe}

@[reducible] scoped instance strictAll : D.Strict where
  set _ := pPlaces p
  isPrimeSet _ := (isLevel_pPlaces _).1
  subset _ := le_rfl
  nonempty _ := ⟨_, D.E.v_mem⟩

open Matrix Lines ModelComparison₂ in
theorem lineSpace_map {A C C' ν ι : Type} [CommRing A] [IsNoetherianRing A] [CommRing C] [CommRing C'] [Algebra A C] [Algebra A C'] [Fintype ν] [DecidableEq ν]
    {K : LimitField p} (ρ : MatRep K.toSubgroup ν A) (φ : C →ₐ[A] C') {S Z} {Q : ι → Marked p} (ℓ : ι → ν → A) {v} :
    v ∈ (ρ.base C).lineSpace A S Z Q (fun i => algebraMap A C ∘ ℓ i) → φ ∘ v ∈ (ρ.base C').lineSpace A S Z Q fun i => algebraMap A C' ∘ ℓ i := by
  rintro ⟨c, ⟨h, tr⟩, rfl⟩
  let f := φ.toLinearMap.compLeft ν
  have e (g x) : f (ρ.tensor C g x) = ρ.tensor C' g (f x) := (mulVec_comp₂ φ.toLinearMap _ x).symm
  refine ⟨f ∘ c, ⟨isContCocycle_base.2 ((isContCocycle_base.1 h).transport (.id _) continuous_id (fun _ => id) f e), ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, mem_trivialOn, MatRep.lin, MatRep.base_tensor] at tr ⊢
    exact fun z m => (tr z m).elim fun x h => ⟨f x, fun g m => by rw [← e, ← map_sub, ← h g m]; rfl⟩
  · ext (i | i) <;> simp [f, dotProduct]

namespace SelmerModules
variable [X.Principal] (Y : SelmerModules X)

@[reducible] def bundles : X.Bundles where
  W o := Y.W o.isNone
  W_le _ := Bundle.Family.bundle_mono fun L Q _ h => ⟨h.1, Y.le L Q h.2.1, h.2.2⟩
  splitOn o hL hs h := .of_local fun I _ hu hT => by
    obtain ⟨y, rfl⟩ := Layers.exists_pt I hu
    have s := h y hT
    obtain ⟨Z, a⟩ := Y.atlas o.isNone ⟨hL.bottom.isAnticyclotomic.safe, s.splits, s.inU, s.simple⟩ hL.bottom.isAnticyclotomic (.inl hL.bottom.clean) s
    exact a.splitOn s.simple ⟨hL.le, hs, fun w hw => hL.unram w fun x => hw (.inl x)⟩
  enlargeOn o hL hs hQ h0 h := .of_local ((⊥ : D.Pt X.toSliceRing).asIdeal.comap (X.reduction D.Γ).π) (X.reduction D.Γ).π_u h0 fun I _ hu hT => by
    obtain ⟨y, rfl⟩ := Layers.exists_pt I hu
    obtain ⟨s, sim⟩ := h y hT
    obtain ⟨Z, a⟩ := Y.atlas o.isNone ⟨hL.bottom.isAnticyclotomic.safe, s.splits, s.inU, s.simple⟩ hL.bottom.isAnticyclotomic (.inl hL.bottom.clean) s
    exact a.enlargeOn hQ sim ⟨hL.le, hs, fun w hw => hL.unram w fun x => hw (.inl x)⟩

theorem atGauss (w) (hB : B.IsBottom X.n) (s : B.Sufficient (⊥ : D.Pt X.toSliceRing) Q) :
    ModelComparison₂.AtGauss (Y.W w) Y.relabel (cond w ∅ (pPlaces p)) B Q := fun y => by
  obtain ⟨Z, a⟩ := Y.atlas w ⟨hB.isAnticyclotomic.safe, s.splits, s.inU, s.simple⟩ hB.isAnticyclotomic (.inl hB.clean) s
  let S := Localization.AtPrime (⊥ : D.Pt X.toSliceRing).asIdeal
  let r := X.reduction D.Γ
  have fn := Y.relabel.isFn_inverse y
  have key (x) : Y.relabel.equiv B Q S (r.red ⊥ ∘ x) = (algebraMap _ S).comp r.π ∘ y ↔
      ∀ k, r.uO ⊥ ^ 1 ∣ algebraMap _ _ (B.toFin Q (Y.relabel.un y) k) - x k := by
    rw [← Y.relabel.equiv_un (_ ∘ y), EmbeddingLike.apply_eq_iff_eq, ← Y.relabel.push_inverse, eq_comm, funext_iff]
    simp only [pow_one, ← r.red_eq_zero_iff, map_sub, r.red_algebraMap, sub_eq_zero]; rfl
  refine (a.mem_lat_iff le_rfl s.splits hB.isAnticyclotomic.safe fn).trans (Iff.trans ?_
    ((Set.ext_iff.1 (Y.truth w hB.isAnticyclotomic s) ((algebraMap _ S).comp r.π ∘ y)).trans ?_))
  · refine ⟨fun ⟨x, m, h⟩ => ⟨_, m.2.1, (key _).2 fun _ => h _ _⟩, fun ⟨x, m, h⟩ => ⟨B.ofFin Q x,
      ⟨Layer.isFn_ofFin _, by rwa [Layer.toFin_ofFin], absurd ⟨hB.isAnticyclotomic.safe, s.splits⟩⟩, fun i g => ?_⟩⟩
    rw [← Layer.ofFin_toFin fn]
    cases i <;> simp only [Layer.ofFin, Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [(key _).1 h _, by simp, (key _).1 h _, by simp]
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom (Iwasawa X.Λbar D.Γ) S (⊥ : D.Pt X.toSliceRing).asIdeal.ResidueField)
    ⟨show Function.Injective (residue S) by
      rw [RingHom.injective_iff_ker_eq_bot, ker_residue, ← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_bot, residue_surjective⟩
  have {C C' : Type} [CommRing C] [CommRing C'] [Algebra (Iwasawa X.Λbar D.Γ) C] [Algebra (Iwasawa X.Λbar D.Γ) C']
      (φ : C →ₐ[Iwasawa X.Λbar D.Γ] C') {Z} (h : algebraMap _ C ∘ r.π ∘ y ∈ B.selmerBundle X.toSliceRing Q C Z) :
      algebraMap _ C' ∘ r.π ∘ y ∈ B.selmerBundle X.toSliceRing Q C' Z := by
    rw [← φ.comp_algebraMap]
    exact lineSpace_map (K := B.U) ((D.VΓ X.toSliceRing).res B.le_K) φ (fun w : B.Places Q => D.VΓ X.toSliceRing (B.lift w.2)⁻¹ 0) h
  exact ⟨this e.toAlgHom, this e.symm.toAlgHom⟩

theorem allRed : ModelComparison₂.AllRed Y.bundles Y.relabel := ⟨fun | none => Y.atGauss true | some _ => Y.atGauss false⟩

variable (K : D.Cover X.toSliceRing 5) (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]

theorem glue_models : Glue.Family.ModelsXY (F := D.frame X.n Y.relabel.lam) ℭ (Y.bundles.glue K) :=
  Y.allRed.modelsXY (ModelComparison₂.nonempty_small X).some ℭ (Big.base ℭ K).deep

theorem glue_truth : Nonempty (Tri.TruthXY ((D.frame X.n Y.relabel.lam).stages (K.probing X.n))
    ((maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ ℭ)) ((Y.bundles.glue K).tri (.hat _ K.lift ℭ))) :=
  have h := Y.bundles.glue_hyp K Y.relabel.lam
  have r := Big.ringHyp D X.toSliceRing ℭ
  ModelComparison₂.Inputs.truthXY (j := Y.relabel) (π := Glue.Coeff.red _ K.lift ℭ) ⟨Y.allRed, Big.base ℭ K, le_rfl,
    (h.liftedX r (Y.glue_models K ℭ)).isRed, fun t => (h.liftedQuot r (Y.glue_models K ℭ) t).isRed⟩ (ModelComparison₂.nonempty_small X).some

def pair : Pair (D.frame X.n Y.relabel.lam) ((maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ ℭ)) :=
  have h := Y.bundles.glue_hyp K Y.relabel.lam
  have r := Big.ringHyp D X.toSliceRing ℭ
  have := Big.torsionFree (Iwasawa X.Λ D.Γ) ℭ
  Tri.pair (D.frame_isNormalPGroupFrame X.n Y.relabel.lam) (fun _ _ h _ hg => h hg) (Ideal.mem_of_dvd _ r.dvd (Big.base ℭ K).mem)
    (h.raw_triangle_X r (Y.glue_models K ℭ)) (h.raw_triangle_Y r (Y.glue_models K ℭ)) (Y.glue_truth K ℭ).some

theorem pair_loc (t) : (Y.pair K ℭ).loc t =
    (Two.Hom.strict (P := K.probing X.n) (((Y.bundles.glue K).tri (.hat _ K.lift ℭ)).loc t)).bar := rfl

end SelmerModules
end ArtinSoluble.L.Rep
