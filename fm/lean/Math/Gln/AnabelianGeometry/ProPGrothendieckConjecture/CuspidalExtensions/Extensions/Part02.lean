import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem xt_of_xa_xu_gm_dv : AddedCuspTheoremProfiniteBase → MovingCuspUnique → FunctionFieldExtensionLemma3 → FunctionFieldExtensionLemma4 → CurveOverPNextLevel := by
  intro xa xu gm dv p _ g n B F E _ _ _ _ _ _ _ _ _ χ M K Ω _ _ _ _ _ ρ hn hc hs hχ hL
  subst hχ
  have cc : Continuous ((cy p K Ω).comp ρ) := (cyclotomicCharacter.continuous p K Ω).comp hc
  have inf : ∀ (v : Ideal (𝓞 K)) (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), (p : 𝓞 K) ∈ v → w.IsMaximal →
      w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v → J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 →
      ∃ x ∈ J.comap ρ, ¬ IsOfFinOrder (((cy p K Ω).comp ρ) x) := by
    intro v w J hv hw e hJ
    obtain ⟨y, hy, hi⟩ := ProPGrothendieck.MeasureValuedCocycles.places_lemma_two_holds p K Ω w hw (by
      rw [← e, Ideal.mem_comap, map_natCast] at hv; exact hv)
    obtain ⟨a, ha, -, h1⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hJ hy
    obtain ⟨x, hx⟩ := hs (y ^ a)
    refine ⟨x, by rw [Subgroup.mem_comap, hx]; exact h1.1, fun h => hi ?_⟩
    rw [MonoidHom.comp_apply, hx, map_pow] at h
    exact h.of_pow ha.ne'
  obtain ⟨P, E', _, _, _, _, _, _, ⟨A⟩⟩ := xa p g n K Ω B F E ⟨ρ, hc⟩ M hn hs fun v hv hp => by
    obtain ⟨w, J, h1, h2, h3, h4⟩ := hL v hv hp
    obtain ⟨P, E', _, _, _, _, _, _, A, -⟩ := gm p g n B F E _ M _ hn cc (inf v w J hp h1 h2 h3) h4
    exact ⟨w, J, h1, h2, h3, P, E', _, _, ‹_›, _, _, ‹_›, ⟨A⟩⟩
  refine ⟨P, E', _, _, ‹_›, _, _, ‹_›, A, fun v hv hp => ?_⟩
  obtain ⟨w, J, h1, h2, h3, h4⟩ := hL v hv hp
  obtain ⟨P₀, E₀, _, _, _, _, _, _, A₀, h5⟩ := gm p g n B F E _ M _ hn cc (inf v w J hp h1 h2 h3) h4
  obtain ⟨α, h6, -⟩ := xu p g n B F E P₀ E₀ P E' _ M _ A₀ A hn cc (inf v w J hp h1 h2 h3)
  exact ⟨w, J, h1, h2, h3, dv p g n B F E _ M _ P₀ E₀ P E' A₀ A α hn h6 h5⟩
end ProPGrothendieck.CuspidalExtension
