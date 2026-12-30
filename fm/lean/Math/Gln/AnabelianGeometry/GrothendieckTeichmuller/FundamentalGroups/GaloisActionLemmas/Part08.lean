import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial

namespace EquivariantTuples

private def adjoinPoint {K : Type} [Field K] {I : Type} (S : I ↪ K) (u : K) (hu : u ∉ Set.range S) :
    Option I ↪ K :=
  ⟨fun o => o.elim u S, by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact (hu ⟨k, h.symm⟩).elim
    · exact (hu ⟨i, h⟩).elim
    · exact congrArg some (S.injective h)⟩

private theorem notMem_range_of_coe_eq_map {K : Type} [Field K] (ρ : K →+* ℂ) {I : Type} (S : I ↪ K)
    (z : PuncturedLine (cf ρ S)) (u : K) (h : z.1 = ρ u) : u ∉ Set.range S := by
  rintro ⟨i, rfl⟩
  exact z.2 ⟨i, h.symm⟩

private theorem inc_eq_pt_adjoinPoint {K : Type} [Field K] (ρ : K →+* ℂ) {I : Type} (S : I ↪ K)
    (z : PuncturedLine (cf ρ S)) (u : K) (h : z.1 = ρ u) (hu : u ∉ Set.range S) :
    inc (cf ρ S) z = pt ρ (adjoinPoint S u hu) := by
  change mk (lineToConf (cf ρ S) z) = mk (cf ρ (adjoinPoint S u hu))
  congr 1
  refine Subtype.ext (funext fun o => ?_)
  cases o
  · exact h
  · rfl

private theorem gmap_forget_inc_eq_one {I : Type} (a : PlaneConfiguration I) (p : G (PuncturedLine a)) :
    profinitePathMap (fg Function.Embedding.some) (profinitePathMap (inc a) p) = 1 := by
  rw [← profinitePathMap_comp]
  exact gmap_eq_one_of_const _ (mk a) (fun z => fg_inc a z) p

theorem fundamentalGroupAction_sixth_holds : PartnersExist := by
  rintro hB B K _ ι σ E hE I _ _ S x y x' y' ⟨u, hxu, hx'u⟩ ⟨v, hyv, hy'v⟩
  have hu := notMem_range_of_coe_eq_map ι S x u hxu
  have hv := notMem_range_of_coe_eq_map ι S y v hyv
  have e1 := inc_eq_pt_adjoinPoint ι S x u hxu hu
  have e2 := inc_eq_pt_adjoinPoint ι S y v hyv hv
  have e3 := inc_eq_pt_adjoinPoint σ S x' u hx'u hu
  have e4 := inc_eq_pt_adjoinPoint σ S y' v hy'v hv
  have hbij := hE.bij (Option I) (adjoinPoint S u hu) (adjoinPoint S v hv)
  rw [← e1, ← e2, ← e3, ← e4] at hbij
  have hfg := hE.forgetAux (Option I) I Function.Embedding.some (adjoinPoint S u hu) (adjoinPoint S v hv)
  rw [← e1, ← e2] at hfg
  have hinj := (hE.bij I S S).injOn
  have hex := hB.ex I (cf σ S) x' y'
  have hexι := hB.ex I (cf ι S) x y
  refine ⟨fun p hp => ?_, fun p' hp' => ?_⟩
  · have hq := P.map (inc (cf ι S)) hp
    have hEq := hbij.mapsTo hq
    have h1 : profinitePathMap (fg Function.Embedding.some) (E _ (profinitePathMap (inc _) p)) = 1 := by
      rw [hfg _ hq, gmap_forget_inc_eq_one, map_one]
    obtain ⟨p', hp', he⟩ := hex.surjOn ⟨hEq, h1⟩
    exact ⟨p', ⟨hp', he.symm⟩, fun r ⟨hr, hre⟩ => hex.injOn hr hp' (hre.symm.trans he.symm)⟩
  · have hq := P.map (inc (cf σ S)) hp'
    obtain ⟨q, hq1, hq2⟩ := hbij.surjOn hq
    have h1 : E I (profinitePathMap (fg Function.Embedding.some) q) = E I 1 := by
      rw [← hfg q hq1, hq2, gmap_forget_inc_eq_one, map_one]
    have hm : profinitePathMap (fg Function.Embedding.some) q ∈ P (pt ι S) (pt ι S) := by
      have := P.map (fg Function.Embedding.some) hq1
      rwa [fg_inc, fg_inc] at this
    have h2 := hinj hm (P.one _) h1
    obtain ⟨p, hp, he⟩ := hexι.surjOn ⟨hq1, h2⟩
    exact ⟨p, hp, by rw [he, hq2]⟩

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
