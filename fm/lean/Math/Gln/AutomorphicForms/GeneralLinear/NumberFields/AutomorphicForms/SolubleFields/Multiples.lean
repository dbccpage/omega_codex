import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Descent

namespace Part
variable {k : Type} [Field k] [NumberField k] {c γ : Sys k}

theorem nsmul_eq (l : ℕ) (c : Sys k) : l • c = ∑ _i : Fin l, c := by simp
theorem weaklyAutomorphic_nsmul (h : IsWeaklyAutomorphic c) (l : ℕ) : IsWeaklyAutomorphic (l • c) := nsmul_eq l c ▸ IsWeaklyAutomorphic.sum _ _ fun _ _ => h
theorem pairing_nsmul_of_weaklyAutomorphic (h : IsWeaklyAutomorphic c) (g : IsWeaklyAutomorphic γ) (l : ℕ) : pr γ (l • c) = l * pr γ c := by
  rw [nsmul_eq, pairing_sum_right _ _ g fun _ _ => h]; simp
theorem multiple (g : IsWeaklyAutomorphic γ) (h : ∀ α, Member α γ → α =ᶠ[cofinite] c) : ∃ m : ℕ, γ =ᶠ[cofinite] m • c := by
  obtain ⟨r, a, ha, e⟩ := fam g
  have : ∀ i, a i =ᶠ[cofinite] c := fun i => h _ (member_congr ((member_sum _ a fun i _ => wa_of_cuspidal (ha i)).2
    ⟨i, Finset.mem_univ _, (member_iff_of_isCuspidalSystem (ha i)).2 .rfl⟩) .rfl e.symm)
  refine ⟨r, e.trans ((eventually_all.2 this).mono fun v hv => ?_)⟩
  simp [hv]
end Part

theorem s_part (k : Type) [Field k] [NumberField k] : St_part k := by
  intro c γ δ l hc h1 hγ hδ h
  have cu : IsCuspidalSystem c := (isCuspidalSystem_iff_pairing_eq_one hc).2 (pairing_eq_of_pair (by simpa [Pair] using h1))
  have e := (waP k _ _ (hγ.add hδ) (Part.weaklyAutomorphic_nsmul hc l)).2.1 h
  have mem : ∀ α, Member α γ ∨ Member α δ → α =ᶠ[cofinite] c := fun α a => by
    have := member_congr ((member_add hγ hδ).2 a) .rfl e
    rw [Part.nsmul_eq, member_sum _ _ fun _ _ => hc] at this
    exact this.elim fun _ b => (member_iff_of_isCuspidalSystem cu).1 b.2
  obtain ⟨m, hm⟩ := Part.multiple hγ fun α a => mem α (.inl a)
  obtain ⟨m', hm'⟩ := Part.multiple hδ fun α a => mem α (.inr a)
  have := pairing_congr₂ hc (hγ.add hδ) .rfl e
  rw [pairing_add_right₅ hc hγ hδ, pairing_congr₂ hc hγ .rfl hm, pairing_congr₂ hc hδ .rfl hm', Part.pairing_nsmul_of_weaklyAutomorphic hc hc, Part.pairing_nsmul_of_weaklyAutomorphic hc hc, Part.pairing_nsmul_of_weaklyAutomorphic hc hc, pairing_self_of_cuspidal cu] at this
  exact ⟨m, by omega, hm, by rwa [show l - m = m' by omega]⟩

end GeneralLinearForms.Soluble
