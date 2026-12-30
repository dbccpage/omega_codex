import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem covering_first_lemma_of_fibration (hFib : Fib) (hEx : FibreSequence) (slc_holds : ConfigurationSlice) (coveringThirdLemma : TcH) :
    FloorIsFibreProduct := by
  intro Z I _ _ _ τ w w'
  obtain ⟨f1, f2⟩ := hFib Z I τ
  have sq : ∀ p, profinitePathMap (mk.comp τ) (profinitePathMap (PuncturedLineFamily.pr τ) p) =
      profinitePathMap (fg Function.Embedding.some) (profinitePathMap (PuncturedLineFamily.up τ) p) := fun p => by
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
  let u : PuncturedLine (τ w.1.1) := ⟨w.1.2, w.2⟩
  have tr : ∀ c, profinitePathMap (PuncturedLineFamily.up τ) (profinitePathMap (PuncturedLineFamily.fib τ w.1.1) c) = profinitePathMap (inc (τ w.1.1)) c := fun c => by
    rw [← profinitePathMap_comp]; rfl
  have b := f2 w.1.1 u u
  have x := hEx I (τ w.1.1) u u
  refine ⟨fun p hp => ⟨P.map (PuncturedLineFamily.pr τ) hp, P.map (PuncturedLineFamily.up τ) hp, sq p⟩, fun p hp p' hp' h => ?_, fun q hq => ?_⟩
  · have h1 : profinitePathMap (PuncturedLineFamily.pr τ) p = profinitePathMap (PuncturedLineFamily.pr τ) p' := congrArg Prod.fst h
    have h2 : profinitePathMap (PuncturedLineFamily.up τ) p = profinitePathMap (PuncturedLineFamily.up τ) p' := congrArg Prod.snd h
    obtain ⟨c, hc, e⟩ := b.surjOn ⟨P.mul (P.inv hp) hp', by
      rw [map_mul, map_inv, h1, inv_mul_cancel]⟩
    have : c = 1 := x.injOn hc (P.one u) (by
      rw [← tr, e, map_mul, map_inv, h2, inv_mul_cancel, map_one])
    rw [this, map_one] at e
    exact inv_mul_eq_one.1 e.symm
  · obtain ⟨p, hp, e⟩ := f1 w w' hq.1
    obtain ⟨c, hc, e'⟩ := x.surjOn ⟨P.mul (P.inv (P.map (PuncturedLineFamily.up τ) hp)) hq.2.1, by
      rw [map_mul, map_inv, ← sq, e, hq.2.2, inv_mul_cancel]⟩
    refine ⟨_, P.mul hp (b.mapsTo hc).1, Prod.ext ?_ ?_⟩
    · change profinitePathMap (PuncturedLineFamily.pr τ) _ = _
      rw [map_mul, (b.mapsTo hc).2, mul_one, e]
    · change profinitePathMap (PuncturedLineFamily.up τ) _ = _
      rw [map_mul, tr, e', mul_inv_cancel_left]

end PadicSections.GrothendieckTeichmullerTheory.T
