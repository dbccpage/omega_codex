import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem CentraliserLifting.onto (H : PureBraidPremises) (htw : TwistStatement) {I J : Type} [Finite I] (j : J ↪ I) {o L} {a : M I} {g}
    (ht : Tor o L a g) (c) (hc : c ∈ ProfiniteFundamentalGroup (fg j a))
    (hcm : ∀ A ∈ L, Commute c (profinitePathMap (fg j) (g A))) : ∃ d ∈ dec L a g, profinitePathMap (fg j) d = c := by
  have : Finite J := Finite.of_injective j j.injective
  obtain ⟨g', ht', hgg, -⟩ := IntervalDescent.down H j ht
  have h1 : c ∈ dec (L.map (j ⁻¹' ·)) (fg j a) g' := by
    refine ⟨hc, ?_⟩
    rintro _ ⟨A', hA', rfl⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
    rw [← hgg A (ht.2.2 A hA)]
    exact (hcm A hA).symm.eq
  rw [(htw J _ _ _ g' ht').1] at h1
  rw [(htw I _ _ _ g ht).1]
  refine ((H.h1.cl _ _).1 (profinitePathMap (fg j)) _).ge ?_
  refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) h1
  rintro _ ⟨B, ⟨hB, hcp⟩, rfl⟩
  obtain ⟨C, rfl, hC, hC'⟩ := H.li I J j o L B ht.2.1 ht.2.2 hB
    fun A hA => hcp _ (List.mem_map.2 ⟨A, hA, rfl⟩)
  exact ⟨g C, ⟨C, ⟨hC, hC'⟩, rfl⟩, hgg C hC⟩

theorem CentraliserLifting.tl (H : PureBraidPremises) (htw : TwistStatement) : ForgetOntoCentralisers := by
  intro I J _ j o L a g ht
  refine ⟨CentraliserLifting.onto H htw j ht, fun o' g' ht' he => ?_⟩
  obtain ⟨g'', hf, hg⟩ := (H.ro I a o).1 o' L g' ht' ht.2.2
  obtain ⟨q, hq, hqq⟩ := ((H.fr I o a).2.2 g ht.1).2.2.2.1 o a g'' (fun _ _ => Iff.rfl) hf
  have e : ∀ A ∈ L, g' A = q * g A * q⁻¹ := fun A hA => (hg A hA).symm.trans (hqq A (ht.2.2 A hA))
  obtain ⟨d, hd, hdq⟩ := CentraliserLifting.onto H htw j ht (profinitePathMap (fg j) q) (mem_Pi.2 (P.map _ hq))
    fun A hA => by
      have := he A hA
      rw [e A hA, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
      exact this
  refine ⟨q * d⁻¹, ⟨(ProfiniteFundamentalGroup a).mul_mem (mem_Pi.2 hq) ((ProfiniteFundamentalGroup a).inv_mem hd.1), ?_⟩, fun A hA => ?_⟩
  · show profinitePathMap (fg j) (q * d⁻¹) = 1
    rw [map_mul, map_inv, hdq, mul_inv_cancel]
  · have h : g A * d = d * g A := hd.2 _ ⟨A, hA, rfl⟩
    rw [e A hA, mul_inv_rev, inv_inv, mul_assoc (q * d⁻¹), ← mul_assoc (g A), h]
    group

end PadicSections.GrothendieckTeichmullerTheory
