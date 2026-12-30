import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentSupports
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
set_option autoImplicit false
open NumberField Matrix MeasureTheory SymmetricPowerDeduction.Loc
noncomputable section
namespace ArtinGaloisProofs.SmallParameterTraceDetermination
set_option backward.isDefEq.respectTransparency false

theorem multiset_sum_map_apply₂ {ι : Type} (M : Multiset ι) (f : ι → CharactersWithLocalConditions.G → ℂ) (g : CharactersWithLocalConditions.G) :
    (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]

theorem z_sup (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (t : ℂˣ) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.Z x (sup (l := WeilDeligneTheory.locOf x) φ) t g = WeilDeligneTheory.chP x φ g := by
  rw [WeilDeligneTheory.chP, multiset_sum_map_apply₂]
  refine (WeilDeligneTheory.Z_bind ..).trans ?_
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  rw [WeilDeligneTheory.Z_apply, Multiset.map_map, Pi.mul_apply, WeilDeligneTheory.seg, Finset.sum_apply, Finset.mul_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
  show (a.1.1.1 * WeilDeligneTheory.nrm x.k x.P ((a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - (i : ℝ)) : ℝ) : ℂ)) g * WeilDeligneTheory.sg 0 t = _
  rw [WeilDeligneTheory.symPowTrace_zero, mul_one, Pi.mul_apply]
  congr 2
  push_cast
  ring

theorem support_eq_of_character_eq (x : WeilDeligneTheory.Pt) (φ ψ : WeilDeligneTheory.Par x) (e : WeilDeligneTheory.chP x φ = WeilDeligneTheory.chP x ψ) :
    sup (l := WeilDeligneTheory.locOf x) φ = sup (l := WeilDeligneTheory.locOf x) ψ := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x (funext fun t => funext fun g => ?_)
  rw [z_sup, z_sup, e]

theorem par_eq (x : WeilDeligneTheory.Pt) (φ ψ : WeilDeligneTheory.Par x) (s : SymmetricPowerDeduction.Loc.Small φ) (s' : SymmetricPowerDeduction.Loc.Small ψ)
    (e : WeilDeligneTheory.chP x φ = WeilDeligneTheory.chP x ψ) : φ = ψ := by
  refine TotallyRealFunctoriality.sup_inj (l := WeilDeligneTheory.locOf x) (fun a b h1 h2 => ?_) (fun a => Nat.succ_pos _) _ φ ψ rfl s s' (support_eq_of_character_eq x φ ψ e)
  have h1' : ((a.1, 0) : WeilDeligneTheory.IrrF x) = (b.1, 0) := h1
  have h2' : a.2 + 1 = b.2 + 1 := h2
  exact Prod.ext (Prod.mk.inj h1').1 (by omega)

theorem small_par {x : LocalCorrespondence.LF} {n : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (U : LocalCorrespondence.WD x n) (h : ArtinGalois.Par.SmallF U) :
    SymmetricPowerDeduction.Loc.Small (M.par U) := by
  obtain ⟨k, d, V, t, hV, hs, -⟩ := h
  have e := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d V t n U).1 hs
  intro a ha
  rw [e, Multiset.mem_sum] at ha
  obtain ⟨i, -, hi⟩ := ha
  obtain ⟨b, hb⟩ := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 (d i) (V i) 0).1 (hV i).1
  rw [hb] at hi
  obtain rfl : a = (b, 0 + t i) := by simpa [shift] using hi
  simpa using (hV i).2

theorem chP_par_eq_of_trace_eq {x : LocalCorrespondence.LF} {n : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (U V : LocalCorrespondence.WD x n) (h : U.tr = V.tr) :
    WeilDeligneTheory.chP M.pt (M.par U) = WeilDeligneTheory.chP M.pt (M.par V) := by
  rw [LocalCorrespondence.LocalFieldModel.par, LocalCorrespondence.LocalFieldModel.par, WeilDeligneTheory.P.character_par, WeilDeligneTheory.P.character_par]
  unfold WeilDeligneTheory.ch
  congr 1
  funext w
  exact congrFun h (M.θ.symm w)

theorem iso_of_tr (x : LocalCorrespondence.LF) (n : ℕ) (U V : LocalCorrespondence.WD x n) (hU : ArtinGalois.Par.SmallF U) (hV : ArtinGalois.Par.SmallF V)
    (h : U.tr = V.tr) : U.Iso V := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact ((WeilDeligneDictionary.pIso x M n).1 U V).2 (par_eq M.pt _ _ (small_par M U hU) (small_par M V hV) (chP_par_eq_of_trace_eq M U V h))

end ArtinGaloisProofs.SmallParameterTraceDetermination
