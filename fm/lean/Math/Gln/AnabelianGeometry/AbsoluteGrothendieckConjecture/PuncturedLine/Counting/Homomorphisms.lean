import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount
noncomputable section

theorem homomorphism_count : Cnt_Cut := by
  classical
  intro F _ _ _ _ _ _ m e he hq P _ _ a
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  let A := {t : F →* P // IsLocallyConstant t}
  let ev : A → Fin m → P := fun t i => t.1 (e i)
  have inj : Function.Injective ev := fun t t' h => by
    have h1 : (Subgroup.closure (Set.range e)).topologicalClosure ≤ t.1.eqLocus t'.1 :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩; exact congrFun h i)) (isClosed_eq t.2.continuous t'.2.continuous)
    rw [he] at h1
    exact Subtype.ext (MonoidHom.ext fun f => h1 trivial)
  let g0 : Fin m → ((Fin m → P) → P) := fun i b => b i
  let Q := Subgroup.closure (Set.range g0)
  let g : Fin m → Q := fun i => ⟨g0 i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    apply Subgroup.map_injective Q.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rfl
  obtain ⟨q, q1, q2⟩ := hq Q g hg
  let s : (Fin m → P) → A := fun b =>
    ⟨((Pi.evalMonoidHom (fun _ : Fin m → P => P) b).comp Q.subtype).comp q, q1.comp fun z : Q => z.1 b⟩
  have hs : Function.Injective s := fun b b' h => funext fun i => by
    obtain ⟨f, hf⟩ := q2 (g i)
    have h1 : (q f).1 b = (q f).1 b' := DFunLike.congr_fun (congrArg Subtype.val h) f
    rw [hf] at h1
    exact h1
  obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.1 (inj.comp hs)) a
  exact ⟨(s b).1, ⟨(s b).2, congrFun hb⟩, fun t ht =>
    congrArg Subtype.val (inj (a₁ := ⟨t, ht.1⟩) ((funext ht.2).trans hb.symm))⟩

theorem embedding_into_complex : Emb_Cut := by
  intro K _ _ hK
  let A := MvPolynomial ℝ K
  let L := AlgebraicClosure (FractionRing A)
  have h1 : Cardinal.mk A = Cardinal.continuum := by
    rw [MvPolynomial.cardinalMk_eq_max, Cardinal.mk_real, max_eq_right hK,
      max_eq_left Cardinal.aleph0_le_continuum]
  have h2 : Cardinal.mk (FractionRing A) = Cardinal.continuum :=
    (IsFractionRing.cardinalMk (FractionRing A) (R := A)).trans h1
  have h3 : Cardinal.mk L = Cardinal.continuum := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing A) L).trans (max_le h2.le Cardinal.aleph0_le_continuum))
    (h2.ge.trans (Cardinal.mk_le_of_injective (algebraMap (FractionRing A) L).injective))
  let j : K →+* L := (algebraMap (FractionRing A) L).comp ((algebraMap A (FractionRing A)).comp MvPolynomial.C)
  have : CharZero L := j.charZero_iff j.injective |>.1 inferInstance
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* L) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans h3.symm))
  exact ⟨e.symm.toRingHom.comp j⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount
