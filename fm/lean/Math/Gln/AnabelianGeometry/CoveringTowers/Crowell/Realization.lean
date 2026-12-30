import Gln.AnabelianGeometry.CoveringTowers.Crowell.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Large

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Realization

open Crowell

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {τ : E → Iwasawa p T} (R : Realization τ)

theorem trace_rep (n : R.domain) : R.complex.trace (R.rep n) = τ n :=
  R.complex.hasTrace_iff.1 (R.hasTrace n)

theorem exists_isGood {P : E → Prop} (h : ∀ᶠ n in large p E, P n) :
    ∃ (N : Subgroup E) (hN : N ≤ R.domain), (N : Set E) ∈ large p E ∧ (∀ n : N, P n) ∧
      R.complex.IsGood (Set.range (R.rep.comp (Subgroup.inclusion hN))) := by
  obtain ⟨N, -, -, hN, hsub⟩ := Large.exists_subgroup (Filter.inter_mem R.mem_large h)
  refine ⟨N, fun _ hn => (hsub hn).1, hN, fun n => (hsub n.2).2, (R.good _ hN).mono ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨⟨n, hn⟩, rfl⟩

theorem exists_linearEquiv_of_hasTrace {K : Crowell p T} {H : Subgroup E}
    (r : Representation ℤ_[p] H K.module)
    (h : ∀ᶠ n in large p E, ∃ (hn : n ∈ H) (f : Module.End (Iwasawa p T) K.module),
      (∀ v, f v = r ⟨n, hn⟩ v) ∧ HasTrace f (τ n)) :
    ∃ f : R.complex.module ≃ₗ[Iwasawa p T] K.module, ∀ᶠ n in large p E,
      ∀ (hn : n ∈ R.domain) (hn' : n ∈ H) v, f (R.rep ⟨n, hn⟩ v) = r ⟨n, hn'⟩ (f v) := by
  obtain ⟨N, _, hN, hP, hgood⟩ := R.exists_isGood h
  choose hH u hu ht using hP
  let ι : N →* H := Subgroup.inclusion fun n hn => hH ⟨n, hn⟩
  have hι (n v) : u n v = r (ι n) v := hu n v
  obtain ⟨f, hf⟩ := hgood.exists_linearEquiv
    ⟨⟨u, LinearMap.ext fun v => by simp [hι]⟩, fun _ _ => LinearMap.ext fun v => by simp [hι]⟩
    fun n => (K.hasTrace_iff.1 (ht n)).trans (R.trace_rep (Subgroup.inclusion _ n)).symm
  exact ⟨f, Filter.eventually_of_mem hN fun n hn _ _ v => (hf ⟨n, hn⟩ v).trans (hu _ _)⟩

end MainClauses.AnabelianReciprocity.Tower.Realization
