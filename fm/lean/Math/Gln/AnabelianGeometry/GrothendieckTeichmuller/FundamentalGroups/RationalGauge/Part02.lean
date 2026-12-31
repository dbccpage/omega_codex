import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R

private theorem inc_comp_fill_eq_forget_comp_inc {I I' : Type} (j : I' ↪ I) (a : Option I ↪ ℚ) :
    (inc (cf q0 (Function.Embedding.some.trans (j.optionMap.trans a)))).comp
        (fill j (cf q0 (Function.Embedding.some.trans a)) :
          C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)),
            PuncturedLine (cf q0 (Function.Embedding.some.trans (j.optionMap.trans a))))) =
      (fg j.optionMap).comp (inc (cf q0 (Function.Embedding.some.trans a))) := by
  ext z
  show mk (lineToConf _ _) = mk (forgetConfiguration j.optionMap (lineToConf _ z))
  exact congrArg mk (Subtype.ext (funext fun o => by cases o <;> rfl))

theorem rationalGaugeClauseTwo_holds : rationalGaugeClauseTwo := by
  intro hb B I I' J _ j c d c' a α β hov hlp l' x' hl' hx' r' hr'
  have hx : q0 (a none) ∉ Set.range (cf q0 (Function.Embedding.some.trans a)).1 := by
    rintro ⟨i, hi⟩
    have hi' : q0 (a (some i)) = q0 (a none) := hi
    exact Option.some_ne_none i (a.injective (q0.injective hi'))
  let x : PuncturedLine (cf q0 (Function.Embedding.some.trans a)) := ⟨q0 (a none), hx⟩
  let f : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)),
      PuncturedLine (cf q0 (Function.Embedding.some.trans (j.optionMap.trans a)))) :=
    fill j (cf q0 (Function.Embedding.some.trans a))
  have hfx : f x = x' := Subtype.ext (by rw [hx']; rfl)
  have hr1 : r' ∈ P (f x) (f x) := by rw [hfx]; exact mem_Pi.1 hr'
  obtain ⟨r, hr, hrr⟩ := (hb.fi I I' j _ x x).1 hr1
  have hrr' : profinitePathMap f r = r' := hrr
  let l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)), M J) := l'.comp f
  have hl : Rep l (fun z j => α j * z.1 + β j) := fun z => hl' (f z)
  obtain ⟨r2, hr2, e1, e2⟩ := hlp l x hl rfl r (mem_Pi.2 hr)
  have hpt : inc (cf q0 (Function.Embedding.some.trans a)) x = pt q0 a := by
    show mk (lineToConf _ x) = mk (cf q0 a)
    exact congrArg mk (Subtype.ext (funext fun o => by cases o <;> rfl))
  have hm : profinitePathMap (inc (cf q0 (Function.Embedding.some.trans a))) r ∈ ProfiniteFundamentalGroup (pt q0 a) := by
    rw [← hpt]; exact mem_Pi.2 (P.map _ hr)
  have hc := inc_comp_fill_eq_forget_comp_inc j a
  refine ⟨profinitePathMap f r2, ?_, ?_, ?_⟩
  · have h := P.map f (mem_Pi.1 hr2)
    rw [hfx] at h
    exact mem_Pi.2 h
  · rw [← hrr', ← profinitePathMap_comp, hc, profinitePathMap_comp, ← hov _ hm, e1, ← profinitePathMap_comp, ← hc]
    exact profinitePathMap_comp _ f r2
  · rw [← hrr', ← profinitePathMap_comp]
    exact e2.trans (profinitePathMap_comp l' f r2)

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
