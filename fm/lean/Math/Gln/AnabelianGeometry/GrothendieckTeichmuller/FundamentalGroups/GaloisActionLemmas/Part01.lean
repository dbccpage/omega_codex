import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
namespace EquivariantTuples

theorem mem_profiniteFundamentalGroup_of_isClusterTwist {I : Type} {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) : g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))

theorem isClusterTwist_conj {I : Type} {A : Set I} {a a' : M I} {g c : G (M I)} (h : IsClusterTwist A a g)
    (hc : c ∈ P a a') : IsClusterTwist A a' (c * g * c⁻¹) := by
  obtain ⟨b, γ, hT, t, ht, rfl⟩ := h
  exact ⟨b, γ, hT, c * t, P.mul hc ht, by group⟩

theorem exists_twists_conj_by_line_loop (hb : Base) {I : Type} [Finite I] [Nontrivial I] (a : PlaneConfiguration I) (x : PuncturedLine a) (i : I)
    {s t : G (M (Option I))} (hs : IsClusterTwist {none, some i} (inc a x) s)
    (ht : IsClusterTwist {none, some i} (inc a x) t) :
    ∃ e ∈ ProfiniteFundamentalGroup x, s = profinitePathMap (inc a) e * t * (profinitePathMap (inc a) e)⁻¹ := by
  obtain ⟨g, -, hg⟩ := (hb.on (Option I)).1 {none, some i} (inc a x)
  obtain ⟨d1, hd1, e1⟩ := (hg s).1 hs
  obtain ⟨d2, hd2, e2⟩ := (hg t).1 ht
  have hd : d1 * d2⁻¹ ∈ ProfiniteFundamentalGroup (inc a x) := mul_mem hd1 (inv_mem hd2)
  obtain ⟨c, hc, hct, hcd⟩ := (hb.cx I i _ t ht).2.2 _
    (mem_Pi.2 (P.map (fg Function.Embedding.some) (mem_Pi.1 hd)))
  obtain ⟨e, he, hee⟩ := (hb.ex I a x x).surjOn (a := d1 * d2⁻¹ * c⁻¹)
    ⟨mem_Pi.1 (mul_mem hd (inv_mem hc)), by rw [map_mul, map_inv, hcd, mul_inv_cancel]⟩
  refine ⟨e, mem_Pi.2 he, ?_⟩
  have h1 : c⁻¹ * t * c = t := by rw [mul_assoc, ← hct]; group
  rw [hee]
  calc s = d1 * d2⁻¹ * t * (d1 * d2⁻¹)⁻¹ := by rw [e1, e2]; group
    _ = d1 * d2⁻¹ * (c⁻¹ * t * c) * (d1 * d2⁻¹)⁻¹ := by rw [h1]
    _ = _ := by group

theorem inc_cf_eq_pt {K I : Type} [Field K] (ρ : K →+* ℂ) (S : I ↪ K) (a : Option I ↪ K)
    (hS : ∀ i, a (some i) = S i) (x : PuncturedLine (cf ρ S)) (hx : x.1 = ρ (a none)) :
    inc (cf ρ S) x = pt ρ a := by
  refine congrArg mk (Subtype.ext (funext fun o => ?_))
  cases o with
  | none => exact hx
  | some i => exact (congrArg ρ (hS i)).symm

theorem fundamentalGroupAction_first_holds : CuspLoopPartners := by
  intro hb m B hB K _ ι σ E hE I _ _ S x x' ⟨u, hu, hu'⟩ i g g' hg hg'
  have hn : ∀ k, S k ≠ u := fun k h => x.2 ⟨k, by rw [hu, ← h]; rfl⟩
  let a : Option I ↪ K := ⟨fun o => o.elim u S, by
    rintro (_ | j) (_ | k) h
    · rfl
    · exact (hn k h.symm).elim
    · exact (hn j h).elim
    · exact congrArg some (S.injective h)⟩
  have e1 : inc (cf ι S) x = pt ι a := inc_cf_eq_pt ι S a (fun _ => rfl) x hu
  have e2 : inc (cf σ S) x' = pt σ a := inc_cf_eq_pt σ S a (fun _ => rfl) x' hu'
  have hT := ((hb.on I).2 _ x).2.2.1 i g hg
  have hT' := ((hb.on I).2 _ x').2.2.1 i g' hg'
  obtain ⟨c0, hc0, hcl⟩ := hE.cl (Option I) a
  rw [← e1, ← e2] at hc0
  rw [← e1] at hcl
  obtain ⟨c1, hc1, htw⟩ := hB.tw _ _ _ _ hT
  obtain ⟨e, he, hee⟩ := exists_twists_conj_by_line_loop hb _ x' i (isClusterTwist_conj hT (P.mul hc0 (mem_Pi.1 hc1))) hT'
  refine ⟨e⁻¹, inv_mem he, ?_⟩
  rw [hcl _ (mem_profiniteFundamentalGroup_of_isClusterTwist hT), htw, inv_inv, map_mul, map_mul, map_inv, PadicSections.GrothendieckTeichmullerTheory.K.lp_map, ← PadicSections.GrothendieckTeichmullerTheory.K.lp_conj (profinitePathMap _ e),
    ← hee, PadicSections.GrothendieckTeichmullerTheory.K.lp_conj]
  group

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
