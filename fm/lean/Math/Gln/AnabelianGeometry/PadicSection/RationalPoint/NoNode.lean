import Gln.AnabelianGeometry.PadicSection.RationalPoint.Statements
import Gln.AnabelianGeometry.PadicSection.RationalPoint.NoNodeGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open NoNode

theorem noNodeStep : NoNodeStep := by
  intro p _ Γ g Δ E E' _ _ _ _ _ _ _ _ _ M π α β x f hp hg hπ hf hs hover hx hE
  obtain ⟨k, G, hG, -, hnodes, -⟩ := AbsoluteGrothendieck.MarkedGraphOfGroups.markedTreeAction_holds p hp Γ E' π g 1 α β x hπ
  let j : Δ ≃* M.π.toMonoidHom.ker := .ofBijective
    (M.j.toMonoidHom.codRestrict M.π.toMonoidHom.ker fun d => (M.ex _).2 ⟨d, rfl⟩)
    ⟨fun _ _ h => M.inj (congrArg Subtype.val h), fun e => ((M.ex e).1 e.2).imp fun _ => Subtype.ext⟩
  have hj : Continuous j.toEquiv := continuous_induced_rng.2 M.j.continuous
  let θ : Δ ≃ₜ* M.π.toMonoidHom.ker := ⟨j, hj, hj.continuous_symm_of_equiv_compact_to_t2⟩
  let φ : π.ker →* M.π.toMonoidHom.ker :=
    (f.comp π.ker.subtype).codRestrict _ fun y => (hover y).trans y.2
  have hφ : Continuous φ := continuous_induced_rng.2 (hf.comp continuous_subtype_val)
  have hφs : Function.Surjective φ := fun ⟨d, hd⟩ => by
    obtain ⟨e, rfl⟩ := hs d
    exact ⟨⟨e, (hover e).symm.trans hd⟩, rfl⟩
  have hZ (d : M.π.toMonoidHom.ker) (hd : d ≠ 1) : ∃ z, GeneratesCentraliser z d := by
    obtain ⟨z, hz⟩ := exists_generatesCentraliser M.S (by omega) (j.symm.map_ne_one_iff.2 hd)
    exact ⟨θ z, θ.apply_symm_apply d ▸ hz.map θ⟩
  have hedge (e : Fin k) : φ (G.y (.inl (e, true))) = 1 :=
    map_eq_one_of_finite_orbit f hs φ hφ (fun _ => rfl) hZ hE
      ((hnodes _ (hG.2.1.1 e).1 (hG.2.1.1 e).2).2 ⟨e, 1, by simp⟩)
  have hflag : ∀ b, φ (G.y b) = 1
    | .inl (e, true) => hedge e
    | .inl (e, false) => by
      simpa only [map_mul, map_inv, map_one, hedge, mul_one, conj_eq_one_iff] using
        congrArg φ (hG.1.2.1 e)
    | .inr i => by
      have h : φ (x i) = 1 := Subtype.ext (Subsingleton.elim 0 i ▸ hx)
      exact isConj_one_left.1 (h ▸ φ.map_isConj (hG.2.2.2.2.2.2 i))
  obtain rfl : k = 0 := edges_eq_zero M.S (φ := j.symm.toMonoidHom.comp φ)
    (θ.symm.continuous.comp hφ) (j.symm.surjective.comp hφs) hG
    fun b => j.symm.map_eq_one_iff.2 (hflag b)
  exact fun c hc hcusp horbit => ((hnodes c hc hcusp).1 horbit).elim (·.elim0)

end MainClauses.AnabelianReciprocity.PadicSection.Point
