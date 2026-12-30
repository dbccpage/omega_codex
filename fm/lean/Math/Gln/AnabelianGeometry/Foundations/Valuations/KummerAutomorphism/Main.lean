import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements
import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.DiscreteParameter
import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.TrivialValuation

namespace PadicSections
namespace G

theorem exists_kummer_automorphism (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : ParameterKummerAutExists p ka E A := by
  intro hS W hW s t ht hv hpar
  obtain ⟨hp, -, hka, -, hcl⟩ := hS
  have : Fact p.Prime := ⟨hp⟩
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have : IsAlgClosed A := hcl.isAlgClosed
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  set F := ConstantsAdjoinFinset p E A s with hF
  have : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.tower_top (K := E) F
  have hchar : ∀ n : ℕ, ¬ p ∣ n → (n : A) ≠ 0 := fun n h h0 =>
    h ((CharP.cast_eq_zero_iff A p n).mp h0)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hW
    apply top_of_triv (E := E)
    intro e
    have he : algebraMap E A e ∈ F := F.algebraMap_mem e
    by_cases he0 : algebraMap E A e = 0
    · rw [he0]; exact W.zero_mem
    obtain ⟨n, hn⟩ := hpar _ he he0
    rw [map_zero] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [zpow_zero] at hn
      exact (ValuationSubring.valuation_le_one_iff _ _).mp hn.le
    · rw [zero_zpow n hn0] at hn
      exact absurd hn ((Valuation.ne_zero_iff _).mpr he0)
  have hμ : ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ ω : A, ω ^ N = 1 →
      ∃ c : F, algebraMap F A c = ω := by
    intro N hN hpN ω hω
    have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
    have hmod : p ^ N.totient ≡ 1 [MOD N] := Nat.ModEq.pow_totient hcop
    have hconst : IsFrobeniusPeriodicConstant p A ω := by
      refine ⟨N.totient, Nat.totient_pos.mpr (by omega), ?_⟩
      have e : ∀ a : ℕ, ω ^ a = ω ^ (a % N) := fun a => by
        conv_lhs => rw [← Nat.mod_add_div a N, pow_add, pow_mul, hω, one_pow, mul_one]
      rw [e, hmod, ← e, pow_one]
    exact ⟨⟨ω, IntermediateField.subset_adjoin E _ (Or.inl hconst)⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_kummer_isPrimitiveRoot (F := F) W hp hchar (t := ⟨t, ht⟩)
    (fun h => ht0 (congrArg Subtype.val h)) hv
    (fun x hx => hpar x.1 x.2 (fun h => hx (Subtype.ext h))) hμ
  exact ⟨σ.restrictScalars E, fun x hx => σ.commutes ⟨x, hx⟩,
    fun N hN hpN y hy => hσ N hN hpN y hy⟩

end G
end PadicSections
