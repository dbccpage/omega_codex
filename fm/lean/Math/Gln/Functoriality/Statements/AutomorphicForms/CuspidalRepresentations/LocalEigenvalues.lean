import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeTensorSymmetric
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.LocalFrobeniusEigenvalues
def EigAt {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (c : Multiset ℂ) : Prop :=
  V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = c
theorem unrCast {p q : WeilDeligneTheory.Pt} (h : p = q) (φ : WeilDeligneTheory.Par p) : SymmetricPowerDeduction.Loc.Unr (h ▸ φ : WeilDeligneTheory.Par q) ↔ SymmetricPowerDeduction.Loc.Unr φ := by
  subst h; rfl
theorem satCast {p q : WeilDeligneTheory.Pt} (h : p = q) (φ : WeilDeligneTheory.Par p) : SymmetricPowerDeduction.Loc.sat (h ▸ φ : WeilDeligneTheory.Par q) = SymmetricPowerDeduction.Loc.sat φ := by
  subst h; rfl
theorem core {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n : ℕ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (p : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) (h : WeilDeligneDictionary.FinPar σ v V p) :
    (V.Unr ↔ SymmetricPowerDeduction.Loc.Unr p) ∧ (V.Unr → ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = SymmetricPowerDeduction.Loc.sat p) := by
  obtain ⟨M, e, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
  have H := h M e E
  subst H
  have P := WeilDeligneDictionary.Fin1.pUnr (LocalCorrespondence.lf v) M n V
  rw [unrCast, satCast]
  exact P
theorem eigAt {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n : ℕ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (p : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) (h : WeilDeligneDictionary.FinPar σ v V p) (c : Multiset ℂ) :
    EigAt V c ↔ SymmetricPowerDeduction.Loc.Unr p ∧ SymmetricPowerDeduction.Loc.sat p = c := by
  have C := core σ v V p h
  constructor
  · rintro ⟨u, r⟩
    obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)
    exact ⟨C.1.1 u, (C.2 u Φ hΦ).symm.trans (r Φ hΦ)⟩
  · rintro ⟨u, r⟩
    exact ⟨C.1.2 u, fun Φ hΦ => (C.2 (C.1.2 u) Φ hΦ).trans r⟩
theorem uniqAt {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {n : ℕ} {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} {c c' : Multiset ℂ}
    (h : EigAt V c) (h' : EigAt V c') : c = c' := by
  obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)
  exact (h.2 Φ hΦ).symm.trans (h'.2 Φ hΦ)
end TransferCuspidality.R.LocalFrobeniusEigenvalues
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.LocalEigenvalueOperations
open TransferCuspidality.R.LocalFrobeniusEigenvalues
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F]
theorem isoAt (kt : AutomorphicRepComparison.AutomorphicHypotheses) (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n : ℕ} (V U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hI : V.Iso U)
    (c : Multiset ℂ) (h : EigAt V c) : EigAt U c := by
  have E := ((kt.df.ex k F σ v n).2 V)
  obtain ⟨p, hp⟩ := E.1
  have hU := ((E.2 p hp).2.2 U).2 hI
  exact (eigAt σ v U p hU c).2 ((eigAt σ v V p hp c).1 h)
theorem unrSum {x : WeilDeligneTheory.Pt} {r : ℕ} (p : Fin r → WeilDeligneTheory.Par x) :
    SymmetricPowerDeduction.Loc.Unr (∑ i, p i) ↔ ∀ i, SymmetricPowerDeduction.Loc.Unr (p i) := by
  simp only [SymmetricPowerDeduction.Loc.Unr, Multiset.mem_sum]; aesop
theorem satSum {x : WeilDeligneTheory.Pt} {r : ℕ} (p : Fin r → WeilDeligneTheory.Par x) :
    SymmetricPowerDeduction.Loc.sat (∑ i, p i) = ∑ i, SymmetricPowerDeduction.Loc.sat (p i) := by
  have : ∀ s : Finset (Fin r), SymmetricPowerDeduction.Loc.sat (∑ i ∈ s, p i) = ∑ i ∈ s, SymmetricPowerDeduction.Loc.sat (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [SymmetricPowerDeduction.Loc.sat]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [SymmetricPowerDeduction.Loc.sat]
  exact this _
theorem shiftZero {x : WeilDeligneTheory.Pt} (p : WeilDeligneTheory.Par x) : SymmetricPowerDeduction.Loc.shift 0 p = p := by
  simp [SymmetricPowerDeduction.Loc.shift]
theorem sumAt (kt : AutomorphicRepComparison.AutomorphicHypotheses) (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {r n : ℕ} {d : Fin r → ℕ} (V : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf v) (d i))
    (U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hS : LocalCorrespondence.WD.IsSum V 0 U) (c : Fin r → Multiset ℂ) (h : ∀ i, EigAt (V i) (c i)) :
    EigAt U (∑ i, c i) := by
  choose p hp using fun i => ((kt.df.ex k F σ v (d i)).2 (V i)).1
  have hU := ((kt.df.lc k F σ v).1 (Fin r) d V 0 p n U hp).2 hS
  simp only [Pi.zero_apply, shiftZero] at hU
  refine (eigAt σ v U _ hU _).2 ⟨(unrSum p).2 fun i => ((eigAt σ v _ _ (hp i) _).1 (h i)).1, ?_⟩
  rw [satSum]
  exact Finset.sum_congr rfl fun i _ => ((eigAt σ v _ _ (hp i) _).1 (h i)).2
theorem tenAt (kt : AutomorphicRepComparison.AutomorphicHypotheses) (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n m l : ℕ} (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (V' : LocalCorrespondence.WD (LocalCorrespondence.lf v) m)
    (U : LocalCorrespondence.WD (LocalCorrespondence.lf v) l) (hT : V.IsTensorProductWD V' U) (c c' : Multiset ℂ) (h : EigAt V c) (h' : EigAt V' c') :
    EigAt U (CyclicBaseChange.pairs (· * ·) c c') := by
  obtain ⟨p, hp⟩ := ((kt.df.ex k F σ v n).2 V).1
  obtain ⟨p', hp'⟩ := ((kt.df.ex k F σ v m).2 V').1
  obtain ⟨q, hq⟩ := ((kt.df.ex k F σ v l).2 U).1
  have e := ((kt.df.lc k F σ v).2.1 n m l V V' U p p' q hp hp' hq).1.2 hT
  subst e
  obtain ⟨u, s⟩ := (eigAt σ v V p hp c).1 h
  obtain ⟨u', s'⟩ := (eigAt σ v V' p' hp' c').1 h'
  have t := AutomorphicRepComparison.SatakeTensorSymmetric.tenAt _ u u'
  rw [s, s'] at t
  exact (eigAt σ v U _ hq _).2 t
end TransferCuspidality.R.LocalEigenvalueOperations
end
end
