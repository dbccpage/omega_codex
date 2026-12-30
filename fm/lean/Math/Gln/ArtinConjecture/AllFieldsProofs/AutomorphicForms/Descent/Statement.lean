import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Defs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Desc
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField

variable (p : ℕ) [Fact p.Prime] in
def Target : Prop :=
  ∀ (n : ℕ) (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (S0 : Finset ℕ) (ρ : Rep p n)
    (P : InfinitePlace F → Multiset (ℤ × ℂ)),
    IsTotallyComplexField F → IsRep F ρ → p ∈ S0 →
    (∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q ρ) → Purged ι F S0 ρ P → Fixed ι F ρ P →
    ∃ S : RamanujanSelberg.RealIsobaricSum F, IsOne S ∧ WtAt S P ∧ (∀ v : RamanujanSelberg.Pl F, (p : 𝓞 F) ∉ v.asIdeal → ∀ j, NoMon v (S.f j).φ) ∧
      ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ v : RamanujanSelberg.Pl F, SemisimpleMatchAt ι r S ρ v

theorem cyc_zero (F : Fld) : Cyc F 0 (fun _ => F) := ⟨rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩

end ThetaMeasures.Desc
