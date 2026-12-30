import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.GaloisCharacter
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part05
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.GaloisRepresentations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false
variable {F : DworkFamily.St.Fld} [NumberField F] {ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ}

theorem nil_one {N : Matrix (Fin 1) (Fin 1) ℂ} (h : IsNilpotent N) : N = 0 := by
  obtain ⟨n, hn⟩ := h
  have e : N = Matrix.scalar (Fin 1) (N 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  have h0 : N 0 0 = 0 := by
    refine IsNilpotent.eq_zero ⟨n, ?_⟩
    have := congrFun (congrFun hn 0) 0
    rw [e, ← map_pow] at this
    simpa using this
  rw [e, h0, map_zero]

theorem chP_cast {x y : WeilDeligneTheory.Pt} (h : x = y) (φ : WeilDeligneTheory.Par x) : WeilDeligneTheory.chP y (h ▸ φ) = WeilDeligneTheory.chP x φ := by
  subst h; rfl

theorem chP_parQ_eq_chQ (x : WeilDeligneTheory.Pt) {c : x.Kˣ →* ℂˣ} (hc : Continuous c) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.chP x (WeilDeligneTheory.parameterOfQuasicharacter x c) g = WeilDeligneTheory.chQ x c g := by
  rw [WeilDeligneTheory.parameterCharacter_eq_invariant WeilDeligneTheory.weil, WeilDeligneTheory.parameterOfQuasicharacter, WeilDeligneTheory.invariant_parameterOfCharacter WeilDeligneTheory.weil x (WeilDeligneTheory.isWeilCharacter_iff.1 (((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).ch1 x _).2 ⟨c, hc, rfl⟩))]

theorem fin_tr (hρ : ArtinGalois.Aut.ArtinRep F ρ) {η : AutomorphicRepresentationsGL.Hecke F} (a : AutomorphicRepresentationsGL.IsArt (chi ρ hρ) η) (v : RamanujanSelberg.Pl F)
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1)
    (hp : WeilDeligneDictionary.FinPar (RingEquiv.refl F) v V ((AutomorphicRepComparison.famC η.cusp).fin (AutomorphicRepresentationsGL.plE (RingEquiv.refl F) v)))
    (i : DworkFamily.St.Qb →+* (LocalCorrespondence.lf v).Kb) (hi : RegularReciprocity.St.Over v i) (w : (LocalCorrespondence.lf v).W) (g : DworkFamily.St.AbsGaloisRat)
    (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : V.tr w = (ρ g).val.trace := by
  obtain ⟨M, hpt, hE⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds F F (RingEquiv.refl F) v
  have h1 := hp M hpt hE
  set x := WeilDeligneDictionary.ptOf (RingEquiv.refl F) v with hx
  have h2 : WeilDeligneTheory.chP x (η.cusp.par x) = M.ch V.tr := by
    have e : (AutomorphicRepComparison.famC η.cusp).fin (AutomorphicRepresentationsGL.plE (RingEquiv.refl F) v) = η.cusp.par x := rfl
    rw [← e, ← h1, chP_cast]
    exact (((WeilDeligneDictionary.flat _ M).2 1).1 V).2.2.1
  have h5 : AutomorphicRepresentationsGL.Cusp.par x η.cusp = WeilDeligneTheory.parameterOfQuasicharacter x (η.loc x.v) := AutomorphicRepresentationsGL.Hecke.par_cusp LocalCoefficients.locF_holds (LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) x η
  rw [h5] at h2
  have hw : ((M.θ w : M.pt.W) : CharactersWithLocalConditions.G) ∈ x.W := hpt ▸ (M.θ w).2
  have h3 : V.tr w = WeilDeligneTheory.chQ x (η.loc x.v) (M.θ w) := by
    rw [← chP_parQ_eq_chQ x (AutomorphicRepresentationsGL.Hecke.loc_cont η _), h2]
    simp [LocalCorrespondence.LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃]
  have hwF : ((M.θ w : M.pt.W) : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal F := WeilDeligneDictionary.GaloisRepresentationFamily.WW_le_galoisGroup hw
  have h4 : WeilDeligneTheory.chQ x (η.loc x.v) (M.θ w) = chi ρ hρ ⟨_, hwF⟩ := by
    unfold WeilDeligneTheory.chQ
    rw [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hw]
    have e1 : η.loc x.v (WeilDeligneTheory.weilReciprocityMap x ⟨_, hw⟩) = chi ρ hρ ⟨_, hwF⟩ :=
      (AutomorphicRepresentationsGL.Hecke.loc_apply η _ _).trans ((a _).trans (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (chi_cont hρ) x.v x.P x.max x.ov
        ⟨_, hw⟩ ⟨_, hwF⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _)))
    exact congrArg Units.val e1
  rw [h3, h4]
  obtain ⟨s, hs⟩ := WeilDeligneDictionary.indep.1 _ i M.ι
  have hk : M.pt.k = F := by rw [hpt]; rfl
  have hsF : s ∈ CharactersWithLocalConditions.Gal F := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => M.ι.injective ?_
    rw [← hs a]
    let a' : M.pt.k := ⟨a, by rw [hk]; exact ha⟩
    have e2 := M.alg a'
    rw [hE a' ⟨a, ha⟩ rfl] at e2
    rw [hi ⟨a, ha⟩]
    exact e2.symm
  have hgs : s * g = (M.θ w : CharactersWithLocalConditions.G) * s := AlgEquiv.ext fun z => M.ι.injective (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hs (g z), hg z, hs z, M.eq w (s z)])
  have hgF : g ∈ CharactersWithLocalConditions.Gal F := by
    have : g = s⁻¹ * ((M.θ w : CharactersWithLocalConditions.G) * s) := by rw [← hgs, inv_mul_cancel_left]
    rw [this]
    exact (CharactersWithLocalConditions.Gal F).mul_mem ((CharactersWithLocalConditions.Gal F).inv_mem hsF) ((CharactersWithLocalConditions.Gal F).mul_mem hwF hsF)
  have e3 : chi ρ hρ ⟨s, hsF⟩ * chi ρ hρ ⟨g, hgF⟩ = chi ρ hρ ⟨_, hwF⟩ * chi ρ hρ ⟨s, hsF⟩ := by
    rw [← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext hgs)
  rw [mul_comm] at e3
  rw [← chi_val hρ ⟨g, hgF⟩, ← mul_right_cancel e3]

end ArtinGaloisProofs.ClassFieldTheoryCharacters
