import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem relator_succ_cusps {D : Type} [Group D] {g n : ℕ} (a b : Fin g → D) (c : Fin (n + 1) → D) :
    rel a b c = rel a b (fun i : Fin n => c i.castSucc) * c (Fin.last n) := by
  rw [rel, rel, List.ofFn_succ', List.prod_concat, mul_assoc]

theorem quotientRelation_QS_holds : FilledCuspLemma1 := by
  intro p _ g n P F _ _ _ _ _ _ A
  have c1 : A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  have hq : Topology.IsQuotientMap A.φ := A.φ.continuous_toFun.isClosedMap.isQuotientMap A.φ.continuous_toFun A.onto
  refine ⟨⟨fun i => A.φ (A.T.a i), fun i => A.φ (A.T.b i), fun i => A.φ.comp (A.T.c i.castSucc), fun U => ?_, ?_, fun D _ _ hD u v w h => ?_⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨e, he⟩ := A.T.pro (U.comap A.φ.toMonoidHom A.φ.continuous_toFun)
    exact ⟨e, (Subgroup.index_comap_of_surjective _ A.onto).symm.trans he⟩
  · have := congrArg A.φ.toMonoidHom A.T.one
    rw [map_one A.φ.toMonoidHom, relator_succ_cusps, map_mul A.φ.toMonoidHom, map_rel] at this
    exact (mul_one _).symm.trans (c1 ▸ this)
  · have H := A.T.univ D hD u v (Fin.snoc w 1) (by rw [relator_succ_cusps]; simpa using h)
    obtain ⟨t, h1, h2, h3, h4⟩ := H.exists
    have hk : A.φ.toMonoidHom.ker ≤ t.ker := fun x hx => closure_minimal (t := (t.ker : Set P))
      (Subgroup.normalClosure_le_normal (by rintro _ rfl; simpa using h4 (Fin.last n))) (h1.isClosed_fiber 1) (A.ker.le hx)
    let s := A.φ.toMonoidHom.liftOfSurjective A.onto ⟨t, hk⟩
    have e : ∀ x, s (A.φ x) = t x := fun x => A.φ.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
    refine ⟨s, ⟨fun O => hq.isOpen_preimage.1 ?_, fun i => (e _).trans (h2 i), fun i => (e _).trans (h3 i), fun i => (e _).trans (by simpa using h4 i.castSucc)⟩, ?_⟩
    · convert h1 O using 1
      ext x; simp [e]
    · rintro s' ⟨g1, g2, g3, g4⟩
      have := H.unique (y₁ := s'.comp A.φ.toMonoidHom) (y₂ := t) ⟨g1.comp_continuous A.φ.continuous_toFun, g2, g3, fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · change s' (A.φ _) = _
          rw [c1]; simp
        · rw [Fin.snoc_castSucc]; exact g4 i⟩ ⟨h1, h2, h3, h4⟩
      ext y
      obtain ⟨x, rfl⟩ := A.onto y
      rw [e, ← this]; rfl
end ProPGrothendieck.CuspidalExtension
