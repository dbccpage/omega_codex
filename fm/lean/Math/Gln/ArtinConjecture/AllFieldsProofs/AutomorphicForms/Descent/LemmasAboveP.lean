import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Desc
open DworkFamily.St NumberField ArtinGalois.Aut ArtinGalois.Data

def Up : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (ι : Ql p ≃+* ℂ) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K)
    (S' : RamanujanSelberg.RealIsobaricSum K) (ρ : Rep p n) (v : RamanujanSelberg.Pl F) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (j : Qb →+* Ql p) (Q : Ideal Zb),
    RegularReciprocity.St.Over v i → (p : 𝓞 F) ∈ v.asIdeal → RegularReciprocity.St.InduceSamePrime i j Q →
    (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ u : RamanujanSelberg.Pl K, FullAt ι r S' ρ u) → ∃ r N, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j K Q) (pullbackToLocalGalois j ρ) r N

def Desc26G : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (S0 : Finset ℕ) (ρ : Rep p n),
    IsTotallyComplexField K → IsRep K ρ → (∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt K Q ρ) →
    (∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S0 → ∃ (m : ℕ) (t : ℕ → Fld), 0 < m ∧
      ArtinGalois.BEnd.CycTower T T' K m t ∧ ∃ (_ : NumberField (t m)) (S : RamanujanSelberg.RealIsobaricSum (t m)),
        (∃ x, Shift S x) ∧ (∀ j, Sph (S.f j).φ) ∧
        (∀ w : RamanujanSelberg.Pl (t m), (∃ l ∈ T, (l : 𝓞 (t m)) ∈ w.asIdeal) → ∃ b, IsobaricHasSatakeParameter S w b ∧ FrobAt ι (t m) ρ w b) ∧
        ∀ᶠ w in Filter.cofinite, ∃ b, IsobaricHasSatakeParameter S w b ∧ FrobAt ι (t m) ρ w b) →
    ∃ S : RamanujanSelberg.RealIsobaricSum K, MatchOff ι K S0 ρ S

end ThetaMeasures.Desc
