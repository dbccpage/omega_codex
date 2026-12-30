import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockEnds.TruncatedTwistedData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem datum_delta_last_val (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) : (w.datum y).Ok ∧
    ∀ a, IsOfFinOrder a ∨ a ∈ C.S.U → ((w.datum y).δ (.last n) a).val = w.hom.sq (y.δ (.last n) a) := by
  refine ⟨⟨ok.deep, w.st, fun i => ⟨fun k a => ?_, fun v k => ?_⟩⟩, fun a ha => ?_⟩
  · have := (w.st i.1).isLocal
    have old (k : Fin (n + 1)) : IsNilpotent (w.hom.sq (y.δ k a) i - 1) := by
      have h := (ArtinAllFieldsProofs.TruncatedTwistedDatum.nil_of_not_isUnit (𝔯.st i.1) ((ok.small i).δ k a)).map (w.hom.φ i)
      rw [map_sub, map_one] at h
      exact h
    have new (g : ClassGroupModTorsion C.S) : IsNilpotent (𝔯.of (ClassGroupModTorsion C.S) g i - 1) := ArtinAllFieldsProofs.TruncatedTwistedDatum.of_sub_one_nilpotent i.1 (w.st i.1) g
    refine IsNilpotent.not_isUnit ?_
    induction k using Fin.lastCases with
    | cast k => simpa [Rings.IwasawaLimitData.datum, Datum.at_, Datum.map, Fin.init] using old k.castSucc
    | last =>
      let q : (StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)))ˣ := (𝔯.of (ClassGroupModTorsion C.S)).toHomUnits (ClassGroupModTorsion.mk C.S (C.S.art a))
      let b : (StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)))ˣ := Units.map w.hom.sq.toMonoidHom (y.δ (Fin.last n) a)
      have e : (((w.datum y).at_ i).δ (Fin.last n) a : 𝔯.Grp (ClassGroupModTorsion C.S) i.1) = (b / q).val i := by
        simp [Rings.IwasawaLimitData.datum, Datum.at_, Datum.map, b, q]
        rw [← map_div]
        rfl
      have e1 : (b / q).val i - 1 = (b.val i - q.val i) * (q⁻¹).val i := by
        have h1 : q.val i * (q⁻¹).val i = 1 := congrFun q.mul_inv i
        rw [div_eq_mul_inv, Units.val_mul, Pi.mul_apply, sub_mul, h1]
      have h := (Commute.all _ _).isNilpotent_sub (old (Fin.last n)) (new (ClassGroupModTorsion.mk C.S (C.S.art a)))
      rw [sub_sub_sub_cancel_right] at h
      rw [e, e1]
      exact (Commute.all _ _).isNilpotent_mul_right h
  · have := (w.st i.1).isLocal
    exact not_isUnit_zero
  · simp [Rings.IwasawaLimitData.datum, Datum.map, ArtinAllFieldsProofs.TruncatedTwistedDatum.mk_artin_eq_one a ha]

theorem numbered_map {N : ℕ} {Λ A : Type} [CommRing Λ] [CommRing A] {S : F.Lev} {y : Datum N Λ S} (nb : y.Numbered) (f : Λ →+* A) :
    (y.map f).Numbered := by
  refine ⟨fun v => ?_, fun v i => ?_⟩
  · funext k
    simp only [Datum.map, Function.comp_apply, nb.s v, esym, map_sum, map_prod]
    rfl
  · have h := congrArg f (nb.τ v i)
    simp only [Datum.map, Datum.poly, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_add, map_one, map_sum, map_mul, map_pow, map_sub] at h ⊢
    exact h

theorem exists_last (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) :
    ∃ y₂ : Datum 1 (StageRingProduct w.rings.R) C.S, y₂.Ok ∧ y₂.Numbered ∧ y₂.δ = fun _ => (w.datum y).δ (.last n) := by
  obtain ⟨okw, -⟩ := datum_delta_last_val w ok
  refine ⟨⟨fun _ => (w.datum y).δ (.last n), fun v _ => ((w.datum y).δ (.last n) v.τ : StageRingProduct w.rings.R) - 1,
    fun v => esym fun _ => ((w.datum y).δ (.last n) v.φ : StageRingProduct w.rings.R)⟩,
    ⟨okw.deep, okw.ring, fun i => ⟨fun _ a => (okw.small i).δ (.last n) a, fun v _ => ?_⟩⟩, ⟨fun _ => rfl, fun v _ => ?_⟩, rfl⟩
  · have h := (okw.small i).δ (.last n) v.τ
    simpa [Datum.at_, Datum.map] using h
  · simp [Datum.poly]

theorem datum_append (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (y' : Datum n (StageRingProduct 𝔯.R) C.S) (h : y'.δ = Fin.init y.δ)
    (y₂ : Datum 1 (StageRingProduct w.rings.R) C.S) (h₂ : y₂.δ = fun _ => (w.datum y).δ (.last n)) :
    (w.datum y).δ = Fin.append (y'.map w.hom.sq).δ y₂.δ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]
    show Fin.snoc (α := fun _ => _) _ _ (Fin.castSucc i) = _
    rw [Fin.snoc_castSucc]
    simp only [Fin.init, Datum.map, h]
  · rw [Fin.append_right, h₂]
    have e : Fin.natAdd n i = Fin.last n := Fin.ext (by simp [Fin.fin_one_eq_zero i])
    rw [e]

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
