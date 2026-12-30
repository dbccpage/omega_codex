import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open Z NumberField Classical TateFactorsClassNumber.Lat
open PadicHodge (Γ Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} {g : GQ}
  {F : IntermediateField ℚ Qb} [NumberField F] {η : AutomorphicRepresentationsGL.Hecke F} {κ : (F →+* ℂ) → ℤ}

variable (B) in
def placeOfEmbedding₃ (τ : F →+* ℂ) : Pl F := pl F (B.inducedPlace (emb_onto F τ).choose)

theorem plOf_emb_eq_pl_inducedPlace (g : GQ) : placeOfEmbedding₃ B (emb F g) = pl F (B.inducedPlace g) :=
  (place_eq_iff_exists_smul F).2 ⟨_, inv_mem ((emb_eq_iff F).1 (emb_onto F (emb F g)).choose_spec), by rw [← B.inducedPlace_mul, mul_inv_cancel_left]⟩

variable (B κ) in
def algAt (v : Pl F) (x : F) : ℂ := ∏ τ with placeOfEmbedding₃ B τ = v, τ x ^ κ τ

theorem avatar_art_eq_rs_mul_algAt (h : IsPadicAvatar₂ B.ι η χ) (al : LocalCoefficients.Alg η (-κ)) (v : QPlace) (x : Fˣ) :
    χ (art F v x) = B.ι (rs η (pl F v) x * algAt B κ (pl F v) x) := by
  obtain ⟨j, c⟩ := PadicHeckeCharacter.exists_compatible_embedding B.ι
  obtain ⟨ν, r, e⟩ := h.exists_rChar c al
  have l : ((ν (art F v x)).1 : Qp p) = j.symm (η.loc (pl F v) (ArtinReciprocity.inc (pl F v) x)) * ∏ τ : F →+* ℂ,
      (WeilDeligneTheory.R.lAt (j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) (ArtinReciprocity.inc (pl F v) x)) : Qp p) ^ (-(-κ) τ) := by
    rw [← ArtinReciprocity.localReciprocity_lift]; exact r.loc v.ideal v.isMaximal (ArtinReciprocity.lift F v x)
  rw [← e _ ((isArt F).mem v x).2, l, PadicComplex.coe_eq, map_mul, map_mul, algAt, Finset.prod_filter, map_prod, map_prod]
  refine congrArg₂ _ (c _ (PadicHeckeCharacter.algebraic al _ _)) (Finset.prod_congr rfl fun τ _ => ?_)
  obtain ⟨g, rfl⟩ := emb_onto F τ
  obtain ⟨e, E⟩ := ClassFieldsTheory.LT.exists_emb (y := ArtinReciprocity.pt F (B.inducedPlace g)) (B.ind_inducedPlace g)
  obtain ⟨e, ex, he⟩ : ∃ e, WeilDeligneTheory.R.ExtendsEmbeddingToCompletion (v := pl F (B.inducedPlace g)) (j.symm.toRingHom.comp (emb F g)) e ∧
      e (ArtinReciprocity.inc (pl F (B.inducedPlace g)) x).1 = B.emb g x.1 :=
    ⟨e, ⟨E.2.1, RingHom.ext fun y => (E.2.2 y).trans ((algebraMap (Qp p) ℂ_[p]).injective ((B.coe_emb g y).trans
      (c _ (mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) (g y)).map Qb.toC.toRatAlgHom))).symm))⟩, E.2.2 x.1⟩
  rw [ex.lAt, plOf_emb_eq_pl_inducedPlace, Pi.neg_apply, neg_neg]
  split_ifs with q
  · rw [← q, map_zpow₀, map_zpow₀]
    exact congrArg (· ^ _) ((congrArg _ ((congrArg e (AutomorphicRepresentationsGL.ev_update_self _ 1 _)).trans he)).trans (B.coe_emb g _))
  · rw [show (WeilDeligneTheory.evI (pl F (B.inducedPlace g)) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) (ArtinReciprocity.inc (pl F v) x))).1 = 1 from
      (AutomorphicRepresentationsGL.ev_update_ne q 1 _).trans (map_one (AutomorphicRepresentationsGL.ev _)), e.map_one]
    simp

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢]
  [IsFiniteZpModule p 𝒢] {A : Rec.Ab K 𝒢} (hK : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F) {j : F →+* K}
  (hj : ∀ x, (j x : Qp p) = B.emb g x) {ψ : Rec.Char p 𝒢} (e : ∀ s : K.fixingSubgroup, ψ.toC (A.gal s) = χ (B.loc g s))
include hK

theorem exists_compl : ∃ j : F →+* K, (∀ x, (j x : Qp p) = B.emb g x) ∧ IsCompl p (pl F (B.inducedPlace g)) j :=
  isCompl (H := K.fixingSubgroup) (K := K) (i := K.val)
    (fun x => ⟨fun ⟨a, h⟩ _ hs => h ▸ hs a, fun h => ⟨⟨x, Rec.ClassFieldTheory₂.mem_of_fix h⟩, rfl⟩⟩) B F g (Subgroup.ext fun s => (hK s).symm)

include hj

theorem compl : IsCompl p (pl F (B.inducedPlace g)) j := by
  obtain ⟨i, h, c⟩ := exists_compl hK
  rwa [show j = i from RingHom.ext fun x => Subtype.ext ((hj x).trans (h x).symm)]

omit hK hj in
theorem recEmb_surj : Function.Surjective (Rec.emb K) := Rec.ClassFieldTheory₂.toEmb.surjective.comp Rec.ClassFieldTheory₂.embeddingOfGalois_surjective

theorem exists_complexEmbeddings_above : ∃ cx : Rec.Emb p K → F →+* ℂ, (∀ s, cx (Rec.emb K s) = emb F (g * B.loc g s)) ∧ (∀ τ x, B.ι (cx τ x) = τ (j x)) ∧
    Function.Injective cx ∧ ∀ τ, placeOfEmbedding₃ B τ = pl F (B.inducedPlace g) ↔ ∃ σ, cx σ = τ := by
  have key (s x) : B.ι (emb F (g * B.loc g s) x) = Rec.emb K s (j x) :=
    (B.coe_emb (g * B.loc g s) x.1).symm.trans (by rw [B.emb_mul, B.emb_loc, ← hj]; rfl)
  choose cx h using (recEmb_surj (K := K)).forall (p := fun τ => ∃ σ : F →+* ℂ, ∀ x, B.ι (σ x) = τ (j x)).2 fun s => ⟨_, key s⟩
  have eq (s) : cx (Rec.emb K s) = emb F (g * B.loc g s) := RingHom.ext fun x => B.ι.injective ((h _ x).trans (key s x).symm)
  refine ⟨cx, eq, h, fun σ τ e => DFunLike.ext' ((compl hK hj).dense.equalizer σ.toLinearMap.continuous_of_finiteDimensional
    τ.toLinearMap.continuous_of_finiteDimensional (funext fun x => by simp [← h, e])), fun τ => ?_⟩
  simp only [recEmb_surj.exists, eq]
  constructor
  · obtain ⟨a, rfl⟩ := emb_onto F τ
    rw [plOf_emb_eq_pl_inducedPlace, place_eq_iff_exists_smul]
    rintro ⟨b, m, e⟩
    obtain ⟨s, hs⟩ := (B.inducedPlace_eq_iff g (a * b⁻¹)).1 (by rw [B.inducedPlace_mul, inv_inv, e])
    exact ⟨s, (emb_eq_iff F).2 (by rwa [← hs, mul_inv_rev, inv_mul_cancel_right, inv_inv])⟩
  · rintro ⟨s, rfl⟩; rw [plOf_emb_eq_pl_inducedPlace, (B.inducedPlace_eq_iff g _).2 ⟨s, rfl⟩]

include e

theorem on_artin_eq (x : Fˣ) : ψ.on A.art (j x) = χ (art F (B.inducedPlace g) x) := by
  obtain ⟨i, E⟩ := ClassFieldsTheory.LT.exists_emb (y := ArtinReciprocity.pt F (B.inducedPlace g)) (B.ind_inducedPlace g)
  have m := (isArt F).mem (B.inducedPlace g) x
  obtain ⟨s, hs⟩ := (B.mem_D_inducedPlace g).1 m.1
  have ms := (hK s).2 (hs ▸ m.2)
  rw [← hs, ← e ⟨s, ms⟩, ← A.art_eq_gal_of_recL E (Subgroup.ext fun s => by rw [LarsenPink.mem_localGaloisSubgroup_iff (B.ind_inducedPlace g), ← B.loc_eq_res, hK]; rfl)
    (ArtinReciprocity.lift F _ x) (a := Units.map j.toMonoidHom x) (by rw [← B.loc_eq_res, hs]; rfl)
    (by rw [ArtinReciprocity.localReciprocity_lift]; exact (E.2.2 x.1).trans (hj _).symm)]
  exact Rec.ClassFieldTheory₂.on_unit ψ A.art (Units.map j.toMonoidHom x)

omit hj in
theorem hasWts_iff (a : IsAlg B (grp F) χ k) {l} : Rec.HasIntegerWeights (ψ.on A.art) l ↔ ∀ s, l (Rec.emb K s) = k (g * B.loc g s) := by
  obtain ⟨μ, h, w⟩ := a.wt
  rw [A.hasWts_iff (μ := μ ∘ B.loc g) fun s => (algebraMap (Qp p) ℂ_[p]).injective.comp Units.val_injective
    ((h _ ((hK _).1 s.2)).trans (e s).symm)]
  simp only [w, Int.cast_inj, eq_comm]

theorem smooth_eq (a : IsAlg B (grp F) χ k) (v : IsPadicAvatar₂ B.ι η χ) {l} (w : Rec.HasIntegerWeights (ψ.on A.art) l) (x : Fˣ) :
    B.ι (rs η (pl F (B.inducedPlace g)) x) = Rec.smooth (ψ.on A.art) l (j x) := by
  obtain ⟨η', κ, v', al, hκ⟩ := exists_hecke a
  obtain rfl := v.unique v'
  obtain ⟨cx, eq, h, inj, onto⟩ := exists_complexEmbeddings_above hK hj
  rw [Rec.smooth, on_artin_eq hK hj e, avatar_art_eq_rs_mul_algAt v al, map_mul, eq_div_iff (Rec.LF.algChar_ne _ (by simp)), algAt, map_prod]
  refine congrArg _ (Finset.prod_nbij cx (by simp [onto]) inj.injOn (fun τ => by simp [onto]) fun τ _ => ?_)
  obtain ⟨s, rfl⟩ := recEmb_surj τ
  rw [map_zpow₀, h, eq, hκ, (hasWts_iff hK e a).1 w]

end ArtinSoluble.C.Zeta.TateFactors
