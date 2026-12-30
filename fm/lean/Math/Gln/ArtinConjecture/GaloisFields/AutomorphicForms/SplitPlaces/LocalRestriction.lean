import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceBaseChange

theorem cast_inj {x y : WeilDeligneTheory.Pt} (h : x = y) (a b : WeilDeligneTheory.Par x) (e : (h ▸ a : WeilDeligneTheory.Par y) = h ▸ b) : a = b := by
  subst h; exact e

theorem model_character_injective₂ {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) (t t' : x.W → ℂ) (e : M.ch t = M.ch t') : t = t' := by
  funext w
  have := congrFun e (M.θ w : CharactersWithLocalConditions.G)
  simpa [LocalCorrespondence.LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃] using this

theorem tr_of_par {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (v : RamanujanSelberg.Pl K)
    {n m : ℕ} (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (U : LocalCorrespondence.WD (LocalCorrespondence.lf v) m) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))
    (hV : WeilDeligneDictionary.FinPar σ v V φ) (hU : WeilDeligneDictionary.FinPar σ v U φ) : V.tr = U.tr := by
  obtain ⟨M, hpt, hE⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
  have e : M.par V = M.par U := cast_inj hpt _ _ ((hV M hpt hE).trans (hU M hpt hE).symm)
  have c1 := ((WeilDeligneDictionary.flat (LocalCorrespondence.lf v) M).2 n).1 V
  have c2 := ((WeilDeligneDictionary.flat (LocalCorrespondence.lf v) M).2 m).1 U
  apply model_character_injective₂ M
  rw [← c1.2.2.1, ← c2.2.2.1, e]

theorem res_cast {p p' q q' : WeilDeligneTheory.Pt} (h : p = q) (h' : p' = q') (t : CharactersWithLocalConditions.G) (a : WeilDeligneTheory.Par p) :
    (h' ▸ AutomorphicRepresentationsGL.resP p p' t a : WeilDeligneTheory.Par q') = AutomorphicRepresentationsGL.resP q q' t (h ▸ a) := by subst h h'; rfl

section
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a))

include hc in
theorem exists_over_models (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : e.Over)
    (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) (m1 : M.pt = WeilDeligneDictionary.ptOf s v) (m2 : WeilDeligneDictionary.Ext' s M)
    (M' : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf w)) (m1' : M'.pt = WeilDeligneDictionary.ptOf σ w) (m2' : WeilDeligneDictionary.Ext' σ M') :
    ∃ t, LocalCorrespondence.ModelLiesOver e M M' t ∧ WeilDeligneTheory.Ov (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) t ∧ AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s v) (AutomorphicRepresentationsGL.plE σ w) := by
  obtain ⟨t, ht⟩ := WeilDeligneDictionary.indep.1 _ (e.b.toRingHom.comp M.ι) M'.ι
  have ht' : ∀ z, e.b (M.ι z) = M'.ι (t z) := ht
  have hk : M.pt.k = f := congrArg WeilDeligneTheory.Pt.k m1
  have hk' : M'.pt.k = k := congrArg WeilDeligneTheory.Pt.k m1'
  have fix : ∀ a : f, t (a : CharactersWithLocalConditions.Qb) = a := fun a => by
    have ma : (a : CharactersWithLocalConditions.Qb) ∈ M.pt.k := hk ▸ a.2
    have mb : (a : CharactersWithLocalConditions.Qb) ∈ M'.pt.k := hk'.symm ▸ h a.2
    have e1 : M.ι (a : CharactersWithLocalConditions.Qb) = algebraMap _ _ (algebraMap F (LocalCorrespondence.lf v).K (s a)) := by
      have := M.alg ⟨a, ma⟩
      rw [m2 ⟨a, ma⟩ a rfl] at this
      exact this
    have e2 : M'.ι (a : CharactersWithLocalConditions.Qb) = algebraMap _ _ (algebraMap K (LocalCorrespondence.lf w).K (σ (AutomorphicRepresentationsGL.incl h a))) := by
      have := M'.alg ⟨a, mb⟩
      rw [m2' ⟨a, mb⟩ (AutomorphicRepresentationsGL.incl h a) rfl] at this
      exact this
    apply M'.ι.injective
    rw [← ht', e1, e.comm, e2, hc, he]
  have mem : t ∈ CharactersWithLocalConditions.Gal f := IntermediateField.mem_fixingSubgroup_iff _ _ |>.2 fun a ha => fix ⟨a, ha⟩
  have ov : LocalCorrespondence.ModelLiesOver e M M' t := ⟨by rw [hk, hk']; exact h, by rw [hk]; exact mem, ht'⟩
  have wov : WeilDeligneTheory.Ov (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) t := WeilDeligneDictionary.WeilDeligneExtensionRestriction.point_over_congr m1 m1' (WeilDeligneDictionary.Fin1.ovFact _ _ e M M' t ov).1
  have hov : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s v) (AutomorphicRepresentationsGL.plE σ w) :=
    WeilDeligneTheory.F.liesOver_of_smul_eq (x := WeilDeligneDictionary.ptOf s v) (y := WeilDeligneDictionary.ptOf σ w) (AutomorphicRepresentationsGL.incl h) t (fun a => (fix a).symm) wov.eq
  exact ⟨t, ov, wov, hov⟩

include hc in
theorem finite_parameter_restrict (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (he : e.Over) {n : ℕ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) n) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf s v)) (hV : WeilDeligneDictionary.FinPar s v V φ)
    (hR : LocalCorrespondence.WD.IsRes e V U) :
    AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s v) (AutomorphicRepresentationsGL.plE σ w) ∧
      WeilDeligneDictionary.FinPar σ w U (AutomorphicRepresentationsGL.resP (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) (WeilDeligneTheory.mv (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w)) φ) := by
  obtain ⟨M, m1, m2⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds f F s v
  obtain ⟨M0, m10, m20⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ w
  obtain ⟨-, -, -, hov⟩ := exists_over_models h s σ hc v w e he M m1 m2 M0 m10 m20
  refine ⟨hov, fun M' m1' m2' => ?_⟩
  obtain ⟨t, ov, wov, -⟩ := exists_over_models h s σ hc v w e he M m1 m2 M' m1' m2'
  have mvO : WeilDeligneTheory.Ov (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) (WeilDeligneTheory.mv (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w)) :=
    ⟨wov.le, (WeilDeligneTheory.weil.mv (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) wov.le wov.mid.ov).1,
      (WeilDeligneTheory.weil.mv (WeilDeligneDictionary.ptOf s v) (WeilDeligneDictionary.ptOf σ w) wov.le wov.mid.ov).2⟩
  have r := (WeilDeligneDictionary.Fin1.pRes (LocalCorrespondence.lf v) (LocalCorrespondence.lf w) e M M' t ov n V U).1 hR
  rw [r, res_cast m1 m1' t, hV M m1 m2, ← congrFun (WeilDeligneDictionary.indep.2.1 _ _ t _ wov mvO).1]
end

end ArtinGaloisProofs.SplitPlaceBaseChange
