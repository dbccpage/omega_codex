import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.ArtinDedekind
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinRepLocalWeilGroups
open DworkFamily.St (Qb Fld AbsGaloisRat)
variable {k : Fld} [NumberField k] {N : ℕ}

def dU (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) : CharactersWithLocalConditions.Gal k →* GL (Fin N) ℂ := (ArtinSatoTate.dualI ρ).toHomUnits

theorem dualUnit_val (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (g : CharactersWithLocalConditions.Gal k) : (dU ρ g).val = ArtinSatoTate.dualI ρ g := rfl

def rq (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) : AbsGaloisRat → GL (Fin N) ℂ :=
  fun g => if h : g ∈ CharactersWithLocalConditions.Gal k then dU ρ ⟨g, h⟩ else 1

theorem rq_val_eq_dualI (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (g : CharactersWithLocalConditions.Gal k) : (rq ρ g.1).val = ArtinSatoTate.dualI ρ g := by
  simp [rq, dualUnit_val]

theorem dual_apply_eq_inv_transpose (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (g : CharactersWithLocalConditions.Gal k) :
    ArtinSatoTate.dualI ρ g = ((ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g))⁻¹).valᵀ := rfl

theorem exists_dual_pow_eq_one {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hfin : Finite ρ.range) (g : CharactersWithLocalConditions.Gal k) :
    ∃ m : ℕ, 0 < m ∧ ArtinSatoTate.dualI ρ g ^ m = 1 := by
  obtain ⟨m, hm, e⟩ := (isOfFinOrder_of_finite (⟨ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g), _, rfl⟩ : ρ.range)).exists_pow_eq_one
  refine ⟨m, hm, ?_⟩
  have e' : ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g) ^ m = 1 := congrArg Subtype.val e
  rw [← map_pow, dual_apply_eq_inv_transpose, map_pow, map_pow, e']
  simp

theorem isSemisimple_of_pow_eq_one₂ {A : Matrix (Fin N) (Fin N) ℂ} {m : ℕ} (hm : 0 < m) (h : A ^ m = 1) :
    Module.End.IsSemisimple A.mulVecLin := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ m - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast (by omega : m ≠ 0)) one_ne_zero).squarefree ?_
  have : (Matrix.toLinAlgEquiv' A) ^ m = 1 := by rw [← map_pow, h, map_one]
  have h2 : (A.mulVecLin : Module.End ℂ (Fin N → ℂ)) ^ m = 1 := this
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, h2, sub_self]

theorem weilGroup_le_galois (P : Ideal CharactersWithLocalConditions.Zb) : WeilDeligneTheory.WW k P ≤ CharactersWithLocalConditions.Gal k :=
  (Subgroup.closure_le _).2 fun _ h => h.1

theorem finLev {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hc : Continuous ρ) :
    ∃ M : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ M ∧ CharactersWithLocalConditions.GalOver k M ∧
      ∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal M → ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g) = 1 := by
  have : IsGalois k Qb := inferInstance
  obtain ⟨M, hMf, hM⟩ := ((ArtinSatoTate.openKer k Qb N ρ).1).1 hc
  obtain ⟨M₀, hf, hG, h⟩ := ArtinSatoTate.UnramifiedEulerFactors.enlarge M
  exact ⟨M₀, hf, hG, fun g hg => hM _ (h g hg)⟩

theorem finRange {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hc : Continuous ρ) : Finite ρ.range := by
  have : IsGalois k Qb := inferInstance
  exact (ArtinSatoTate.openKer k Qb N ρ).2 (((ArtinSatoTate.openKer k Qb N ρ).1).1 hc)

def contragredientWeilDeligne (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (P : Ideal CharactersWithLocalConditions.Zb) : WeilDeligneTheory.WeilDeligneRep₂ k P ℂ N where
  ρ := (ArtinSatoTate.dualI ρ).comp (Subgroup.inclusion (weilGroup_le_galois P))
  N := 0
  smooth := by
    obtain ⟨M, hf, -, hM⟩ := finLev hc
    refine ⟨M, hf, fun g _ hg => ?_⟩
    simp only [MonoidHom.comp_apply, dual_apply_eq_inv_transpose]
    rw [hM _ hg]
    simp
  nil := IsNilpotent.zero
  rel _ := by simp

theorem contragredientWeilDeligne_frobeniusSemisimple {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hc : Continuous ρ) (P : Ideal CharactersWithLocalConditions.Zb) :
    (contragredientWeilDeligne ρ hc P).IsFrobeniusSemisimple := fun w _ => by
  obtain ⟨m, hm, e⟩ := exists_dual_pow_eq_one (finRange hc) (Subgroup.inclusion (weilGroup_le_galois P) w)
  exact isSemisimple_of_pow_eq_one₂ hm e

theorem model (v : RamanujanSelberg.Pl k) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (hu : P.under (𝓞 k) = v.asIdeal) :
    ∃ (i : Qb →+* (LocalCorrespondence.lf v).Kb) (θ : (LocalCorrespondence.lf v).W ≃* WeilDeligneTheory.WW k P), RegularReciprocity.St.Over v i ∧
      (∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) ∧ (∀ w, WeilDeligneTheory.deg k P (θ w).1 = LocalCorrespondence.LF.deg w) ∧
      ∀ (n : ℕ) (V' : WeilDeligneTheory.WeilDeligneRep₂ k P ℂ n), V'.IsFrobeniusSemisimple → ∃ U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, U.N = V'.N ∧
        (∀ w, U.ρ w = V'.ρ (θ w)) ∧ ∀ Φ s, LocalCorrespondence.LF.deg Φ = -1 → U.WeilDeligneLFactorInv Φ s = V'.InverseLFactor₂ s := by
  let pt : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, hu⟩
  let c : pt.K ≃+* (LocalCorrespondence.lf v).K := RingEquiv.refl _
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) pt c ⟨fun _ => rfl, rfl⟩
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  refine ⟨ι', θ', fun a => alg' a, fun w z => eq' w z, fun w => deg' w, fun n V' hV => ?_⟩
  let M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨pt, c, tp', ι', alg', ind', θ', eq', deg', q', sm'⟩
  obtain ⟨U, rfl⟩ := WeilDeligneDictionary.WeilDeligneTransport.sharp M V' hV
  refine ⟨U, rfl, fun w => (WeilDeligneDictionary.WeilDeligneTransport.flat_rho_weilIso M U w).symm, fun Φ s hΦ => ?_⟩
  simp only [LocalCorrespondence.WD.WeilDeligneLFactorInv, WeilDeligneTheory.WeilDeligneRep₂.InverseLFactor₂]
  rw [WeilDeligneDictionary.WeilDeligneLFactor.inertiaInvariantsKerN_flat]
  have hq : GaloisComparison.qq M.pt.k M.pt.P = (LocalCorrespondence.lf v).q := M.q
  rw [hq]
  exact (WeilDeligneDictionary.WeilDeligneLFactor.detOn_congr fun a ha => by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      WeilDeligneDictionary.WeilDeligneLFactor.rho_agree M U hΦ (Submodule.mem_inf.1 ha).1]).trans (WeilDeligneDictionary.WeilDeligneLFactor.detOn_eq _ _)

theorem invLFactor_eq_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n V Φ s hΦ, WeilDeligneDictionary.pLE WeilDeligneDictionary.flat x M n U Φ s hΦ, ((WeilDeligneDictionary.pIso x M n).1 V U).1 h]

theorem inverse_lFactor_eq_euler_factor (hA : ArtinGalois.EL.WDa) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (v : RamanujanSelberg.Pl k) {n : ℕ}
    (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hN : W.N = 0)
    (htr : ∀ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i → ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → W.tr w = (rq ρ g).val.trace)
    (Ψ : ArtinSatoTate.FrobAt Qb v) (Φ : (LocalCorrespondence.lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    W.WeilDeligneLFactorInv Φ s = Ψ.euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  obtain ⟨i, θ, hi, himg, -, hU⟩ := model v (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max (WeilDeligneTheory.ptV k v).ov
  obtain ⟨U, hUN, hUρ, hL⟩ := hU N (contragredientWeilDeligne ρ hc _) (contragredientWeilDeligne_frobeniusSemisimple hc _)
  have e : W.tr = U.tr := funext fun w => by
    rw [htr i hi w _ (himg w)]
    simp only [LocalCorrespondence.WD.tr, hUρ]
    exact congrArg Matrix.trace (rq_val_eq_dualI ρ (Subgroup.inclusion (weilGroup_le_galois _) (θ w)))
  obtain ⟨h, g, hg⟩ := (hA _).1 n N W U e
  subst h
  have hIso : U.Iso W := ⟨g, by simp [hN, hUN, contragredientWeilDeligne], hg⟩
  rw [← invLFactor_eq_of_iso hIso Φ hΦ, hL Φ s hΦ]
  obtain ⟨Φ₀, h₀⟩ := ArtinSatoTate.frobeniusContragredientCompat₂ k N ρ (finRange hc) v (contragredientWeilDeligne ρ hc _) rfl fun w g hg => by
    simp only [contragredientWeilDeligne, MonoidHom.comp_apply]
    exact congrArg _ (Subtype.ext hg.symm)
  rw [h₀ s]
  exact ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds k Qb _ (ArtinSatoTate.rep ρ) v Φ₀ Ψ _

end ArtinGaloisProofs.ArtinRepLocalWeilGroups
