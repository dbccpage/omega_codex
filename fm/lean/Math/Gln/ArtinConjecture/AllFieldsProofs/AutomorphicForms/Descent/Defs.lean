import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Desc
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField

variable {p : ℕ} [Fact p.Prime]

def IsOne {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  S.r = 1 ∧ ∀ j, Sph (S.f j).φ

def Cyc (F : Fld) (m : ℕ) (t : ℕ → Fld) : Prop :=
  t 0 = F ∧ ∀ i < m, ∃ e, e.Prime ∧ CycExt e (t i) (t (i + 1))

def FullAt {F : Fld} [NumberField F] {n : ℕ} (ι : Ql p ≃+* ℂ) (r : LocalCorrespondence.Rec) (S : RamanujanSelberg.RealIsobaricSum F) (ρ : Rep p n)
    (v : RamanujanSelberg.Pl F) : Prop :=
  ∀ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i → ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, IsobaricHasFiniteParameter r v S V ∧
    ((p : 𝓞 F) ∉ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) ∧ ((p : 𝓞 F) ∈ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP False ι ρ i V 0)

def SemisimpleMatchAt {F : Fld} [NumberField F] {n : ℕ} (ι : Ql p ≃+* ℂ) (r : LocalCorrespondence.Rec) (S : RamanujanSelberg.RealIsobaricSum F) (ρ : Rep p n)
    (v : RamanujanSelberg.Pl F) : Prop :=
  ∀ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i → ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, IsobaricHasFiniteParameter r v S V ∧
    ((p : 𝓞 F) ∉ v.asIdeal → ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g → ι (ρ g).val.trace = V.tr w) ∧
    ((p : 𝓞 F) ∈ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP False ι ρ i V 0)

def WtAt {F : Fld} [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (P : InfinitePlace F → Multiset (ℤ × ℂ)) : Prop :=
  ∀ (w : InfinitePlace F) (hw : w.IsComplex), IsobaricHasComplexParameter w hw S (P w)

def WtUp {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (S : RamanujanSelberg.RealIsobaricSum K)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) : Prop :=
  letI := ArtinGalois.alg h
  ∀ (w : InfinitePlace K) (hw : w.IsComplex),
    IsobaricHasComplexParameter w hw S (orient (w.comap (algebraMap F K)) w (P (w.comap (algebraMap F K))))

def Carries {n : ℕ} (ι : Ql p ≃+* ℂ) (F K : Fld) [NumberField F] (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) : Prop :=
  ∃ (_ : NumberField K) (h : F ≤ K) (S : RamanujanSelberg.RealIsobaricSum K),
    (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → RegularReciprocity.St.UnrAt K Q ρ) ∧ IsOne S ∧ WtUp h S P ∧
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ u : RamanujanSelberg.Pl K, FullAt ι r S ρ u

def Purged {n : ℕ} (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (S0 : Finset ℕ) (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) : Prop :=
  ∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S0 →
    ∃ (m : ℕ) (t : ℕ → Fld), 0 < m ∧ ArtinGalois.BEnd.CycTower T T' F m t ∧ Carries ι F (t m) ρ P

def Fixed {n : ℕ} (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)) : Prop :=
  ∀ (v : RamanujanSelberg.Pl F) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (w : (LocalCorrespondence.lf v).W), RegularReciprocity.St.Over v i → LocalCorrespondence.LF.deg w ≠ 0 →
    ∃ (m : ℕ) (t : ℕ → Fld), Cyc F m t ∧ (∃ g ∈ Gal (t m), RegularReciprocity.St.IsWeilGroupImage i w g) ∧ Carries ι F (t m) ρ P

end ThetaMeasures.Desc
