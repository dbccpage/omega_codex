import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_map_subtype_eq_of_coeff_mem (k : Subfield ℂ) (a : ℂ[X]) (ha : ∀ i, a.coeff i ∈ k) :
    ∃ b : k[X], b.map k.subtype = a :=
  (mem_lifts a).1 ((lifts_iff_coeff_lifts a).2 fun i => ⟨⟨_, ha i⟩, rfl⟩)

private theorem coeff_comp_mem_subfield (k : Subfield ℂ) (a h : ℂ[X]) (ha : ∀ i, a.coeff i ∈ k)
    (hh : ∀ i, h.coeff i ∈ k) (i : ℕ) : (a.comp h).coeff i ∈ k := by
  obtain ⟨b, rfl⟩ := exists_map_subtype_eq_of_coeff_mem k a ha
  obtain ⟨c, rfl⟩ := exists_map_subtype_eq_of_coeff_mem k h hh
  rw [← Polynomial.map_comp, coeff_map]
  exact Subtype.prop _

private theorem evalEval_map_compRingHom (q : ℂ[X][X]) (h : ℂ[X]) (z w : ℂ) :
    (q.map (compRingHom h)).evalEval z w = q.evalEval (h.eval z) w := by
  have e : (evalRingHom z).comp (compRingHom h) = evalRingHom (h.eval z) :=
    RingHom.ext fun a => by simp [eval_comp]
  rw [← map_evalRingHom_eval, ← map_evalRingHom_eval, Polynomial.map_map, e]

theorem actionFourthImplication_holds : actionFourthImplication := by
  intro c1 c2 J L S T x y g h l hh hl hA
  refine ⟨P.map l hA.1, ?_⟩
  intro Y _ p hp f hf r s hr hs hm w hw hJ
  let q : C({w : Lf S × Y // l w.1 = p w.2}, Lf S) :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let k : C({w : Lf S × Y // l w.1 = p w.2}, Y) :=
    ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hq : IsFiniteCovering q := (c2 _ _ _ p l hp q fun _ => rfl).1
  have hc : p.comp k = l.comp q := ContinuousMap.ext fun w => w.2.symm
  obtain ⟨s', ⟨hs', hm'⟩, -⟩ := c1 _ _ q hq ⟨(x, r), hr.symm⟩ y g hA.1
  have h1 : p (k s') = l y := by rw [← hs']; exact s'.2.symm
  have h2 : MovesInCover p (profinitePathMap l g) r (k s') := by
    obtain ⟨a, ha, e⟩ := hm'
    refine ⟨profinitePathMap k a, P.map k ha, ?_⟩
    rw [← profinitePathMap_comp, hc, profinitePathMap_comp, e]
  have h3 : k s' = s :=
    (c1 _ _ p hp r (l y) (profinitePathMap l g) (by rw [hr]; exact P.map l hA.1)).unique ⟨h1, h2⟩ ⟨hs, hm⟩
  have hf' : f.comp k ∈ PolynomialIntegralFunctions kk q := by
    obtain ⟨Q, hQ, hC, hz⟩ := hf
    refine ⟨Q.map (compRingHom h), hQ.map _, fun i j => ?_, fun v => ?_⟩
    · rw [coeff_map]
      exact coeff_comp_mem_subfield kk _ h (hC i) hh j
    · have e : l (q v) = p (k v) := v.2
      rw [evalEval_map_compRingHom, ← hl, e]
      exact hz (k v)
  rw [← h3]
  exact hA.2 _ q hq _ hf' ⟨(x, r), hr.symm⟩ s' rfl hs' hm' w hw hJ

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
