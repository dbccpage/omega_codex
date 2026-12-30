import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

theorem fundamentalGroupAction_tenth_holds : PartnerSquare := by
  intro hB Z I _ _ _ τ w w' hw hw' z z' x y x' y' hx hy hx' hy' q hq β hβ
  obtain ⟨g, hgdef⟩ : ∃ g, g = profinitePathMap w' q * profinitePathMap (PuncturedLineFamily.fib τ z) β * (profinitePathMap w q)⁻¹ := ⟨_, rfl⟩
  have hg : g ∈ P (w z') (w' z') := by
    have h1 : profinitePathMap w q ∈ P (w z) (w z') := P.map w hq
    have h2 : profinitePathMap (PuncturedLineFamily.fib τ z) β ∈ P (w z) (w' z) := by
      have h := P.map (PuncturedLineFamily.fib τ z) hβ
      rwa [hx, hy] at h
    have h3 : profinitePathMap w' q ∈ P (w' z) (w' z') := P.map w' hq
    rw [hgdef]
    exact P.mul (P.mul h3 h2) (P.inv h1)
  have hprw : ∀ s : C(Z, PuncturedLineFamily τ), (∀ z, PuncturedLineFamily.pr τ (s z) = z) → ∀ p, profinitePathMap (PuncturedLineFamily.pr τ) (profinitePathMap s p) = p := by
    intro s hs p
    rw [← profinitePathMap_comp]
    have hc : (PuncturedLineFamily.pr τ).comp s = ContinuousMap.id Z := ContinuousMap.ext hs
    rw [hc, gmap_id_apply]
  have hprf : ∀ (z0 : Z) p, profinitePathMap (PuncturedLineFamily.pr τ) (profinitePathMap (PuncturedLineFamily.fib τ z0) p) = 1 := by
    intro z0 p
    rw [← profinitePathMap_comp]
    exact gmap_eq_one_of_const _ z0 (fun _ => rfl) p
  have hpg : profinitePathMap (PuncturedLineFamily.pr τ) g = 1 := by
    simp only [hgdef, map_mul, map_inv, hprw w hw, hprw w' hw', hprf, mul_one, mul_inv_cancel]
  have hupfib : ∀ z0, (PuncturedLineFamily.up τ).comp (PuncturedLineFamily.fib τ z0) = inc (τ z0) :=
    fun _ => ContinuousMap.ext fun _ => rfl
  have hfgup : (fg Function.Embedding.some).comp (PuncturedLineFamily.up τ) = (mk.comp τ).comp (PuncturedLineFamily.pr τ) :=
    ContinuousMap.ext fun _ => rfl
  have hux : PuncturedLineFamily.up τ (w z') = inc (τ z') x' := by rw [← hx']; rfl
  have huy : PuncturedLineFamily.up τ (w' z') = inc (τ z') y' := by rw [← hy']; rfl
  have hmem : profinitePathMap (PuncturedLineFamily.up τ) g ∈ P (inc (τ z') x') (inc (τ z') y') := by
    rw [← hux, ← huy]; exact P.map _ hg
  have hone : profinitePathMap (fg Function.Embedding.some) (profinitePathMap (PuncturedLineFamily.up τ) g) = 1 := by
    rw [← profinitePathMap_comp, hfgup, profinitePathMap_comp, hpg, map_one]
  obtain ⟨β', hβ', hβ'eq⟩ := (hB.ex I (τ z') x' y').surjOn ⟨hmem, hone⟩
  refine ⟨β', hβ', ?_⟩
  have hfb : profinitePathMap (PuncturedLineFamily.fib τ z') β' ∈ P (w z') (w' z') := by
    have h := P.map (PuncturedLineFamily.fib τ z') hβ'
    rwa [hx', hy'] at h
  have key : profinitePathMap (PuncturedLineFamily.fib τ z') β' = g := by
    apply (hB.fp Z I τ (w z') (w' z')).injOn hfb hg
    refine Prod.ext ?_ ?_
    · show profinitePathMap (PuncturedLineFamily.pr τ) (profinitePathMap (PuncturedLineFamily.fib τ z') β') = profinitePathMap (PuncturedLineFamily.pr τ) g
      rw [hprf, hpg]
    · show profinitePathMap (PuncturedLineFamily.up τ) (profinitePathMap (PuncturedLineFamily.fib τ z') β') = profinitePathMap (PuncturedLineFamily.up τ) g
      rw [← profinitePathMap_comp, hupfib, hβ'eq]
  rw [key, hgdef, inv_mul_cancel_right]

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
