import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.PointwiseReduction

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {U : Subgroup D} [U.Normal] {d : ℕ}

lemma sat_N (x : Fin d → D) (m : ℕ) (n : (D ⧸ U) × Fin d → ℤ_[l])
    (hn : n ∈ LinearMap.ker (generatorBoundaryMap l U x)) (h0 : ∀ c, PadicInt.toZModPow m (n c) = 0) :
    ∃ n' ∈ LinearMap.ker (generatorBoundaryMap l U x), n = ((l : ℤ_[l]) ^ m) • n' := by
  have hc : ∀ c, ∃ b : ℤ_[l], b * (l : ℤ_[l]) ^ m = n c := by
    intro c
    have : n c ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := h0 c
    rw [PadicInt.ker_toZModPow] at this
    exact Ideal.mem_span_singleton'.1 this
  choose b hb using hc
  have hnb : n = ((l : ℤ_[l]) ^ m) • b := by
    funext c; simp [← hb c, mul_comm]
  refine ⟨b, ?_, hnb⟩
  rw [LinearMap.mem_ker] at hn ⊢
  rw [hnb, map_smul] at hn
  have hl : ((l : ℤ_[l]) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  exact (smul_eq_zero.1 hn).resolve_left hl

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem universalCocycle_mem_ker_epsX {x : Fin d → D} (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hD : IsUniversalCocycle l U x Dc)
    (u : D) (hu : u ∈ U) : Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x) := by
  have h1 : ((u : D ⧸ U)) = 1 := (QuotientGroup.eq_one_iff u).2 hu
  rw [LinearMap.mem_ker, generatorBoundaryMap_cocycle_eq_single_sub hx hU Dc hD u, h1, sub_self]


def tSec (q : D ⧸ U) : D := if q = 1 then 1 else q.out

omit [TopologicalSpace D] [IsTopologicalGroup D] in
lemma tSec_mk (q : D ⧸ U) : ((tSec q : D) : D ⧸ U) = q := by
  unfold tSec; split_ifs with h
  · rw [h]; rfl
  · exact QuotientGroup.out_eq' q

theorem N_le_span [Finite (D ⧸ U)] {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hD : IsUniversalCocycle l U x Dc) :
    LinearMap.ker (generatorBoundaryMap l U x) ≤ Submodule.span ℤ_[l] (Set.range fun u : U => Dc u) := by
  have : Fintype (D ⧸ U) := Fintype.ofFinite _
  have hc := hD.1
  set S := Submodule.span ℤ_[l] (Set.range fun u : U => Dc u)
  set W := Submodule.span ℤ_[l] (Set.range fun q : D ⧸ U => Dc (tSec q))
  have hSN : S ≤ LinearMap.ker (generatorBoundaryMap l U x) := by
    rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; exact universalCocycle_mem_ker_epsX hx hU Dc hD u u.2
  have h1 : ∀ g, Dc g ∈ S ⊔ W := by
    intro g
    have hu : g * (tSec (g : D ⧸ U))⁻¹ ∈ U := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, tSec_mk,
        mul_inv_cancel]
    have : g = (g * (tSec (g : D ⧸ U))⁻¹) * tSec (g : D ⧸ U) := by group
    rw [this, universalCocycle_mul_of_mem hc _ _ hu]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨⟨_, hu⟩, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩)
  have h2 : ∀ c : (D ⧸ U) × Fin d, ∀ a : ℤ_[l], Pi.single c a ∈ S ⊔ W := by
    rintro ⟨q, i⟩ a
    have e1 : Pi.single (q, i) a = a • (Dc (tSec q * x i) - Dc (tSec q)) := by
      rw [hc, hD.2.1 i, quotientTranslationRep_single, tSec_mk, add_sub_cancel_left]
      ext c; simp [Pi.single_apply]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h1 _) (h1 _))
  intro p hp
  have hpSW : p ∈ S ⊔ W := by
    rw [← Finset.univ_sum_single p]
    exact Submodule.sum_mem _ (fun c _ => h2 c (p c))
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hpSW
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 hw
  have hes : generatorBoundaryMap l U x s = 0 := hSN hs
  have ha : ∀ q, q ≠ 1 → a q = 0 := by
    intro q hq
    have := congrFun (show generatorBoundaryMap l U x (s + ∑ q, a q • Dc (tSec q)) = 0 from hp) q
    simp only [map_add, hes, map_sum, map_smul, generatorBoundaryMap_cocycle_eq_single_sub hx hU Dc hD, tSec_mk, zero_add,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
    simpa [Pi.single_apply, Ne.symm hq, mul_sub, Finset.sum_sub_distrib] using this
  have hw0 : ∑ q, a q • Dc (tSec q) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq : q = 1
    · subst hq; simp [tSec, universalCocycle_one₂ hc]
    · rw [ha q hq, zero_smul]
  rw [hw0, add_zero]; exact hs

end UniversalCocycleSubgroupAction
end G
end PadicSections
