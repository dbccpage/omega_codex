import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.FiniteQuotientMaps

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup Multiplicative
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeProP_of_markingSystem {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {g m : ℕ} {α β : Fin g → D}
    {z : Fin m → D} (hM : MarkSys p α β z) : IsFreeProP p (⊤ : Subgroup D) := by
  obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by have := hM.1; omega⟩
  exact ⟨_, GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α β z hM⟩

theorem vertex_groups_inject : Inj_Cut p := by
  intro hFl k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV hP hU hF v
  classical
  refine injective_of_characters_kill_ker hP hF (hV v).1 (freeProP_of_markingSystem p (hV v).2) (i v) (hU.1 v) fun χ hχ d hd => ?_
  obtain ⟨c, hc⟩ := exists_character_coeffs_on_cusps (hV v).2 d
  have hz := PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p
  have hlin := linearForm_eq_zero_of_kills_flows S hFl hS v c (fun μ l σ m1 m2 m3 m4 => by
    obtain ⟨φ, f1, f2, f3, f4, f5⟩ := exists_vertexHom_with_values_trivial_on_ker hV hU (fr_H_pgroup p)
      (fun w j => ⟨if j.val = 0 then -∑ j : Fin (S.nv w), l (S.ev w j).1 else 0, 0, 0⟩)
      (fun w _ => ⟨0, if w = v then 0 else 1, 0⟩) (fun f => ⟨μ f, 0, l f⟩) (fun e => ⟨0, σ e, 0⟩) (fun w => by
        simp only [rel, fr_H_comm]
        rw [fr_H_prod, heisenberg_prod_ofFn_middle_zero, m1]
        ext
        · simp
        · simp
        by_cases h : w = v ∨ S.gv w = 0
        · simp [m3 w h]
        · push Not at h
          rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero h.2⟩ (fun j _ hj => by
            rw [if_neg fun h' => hj (Fin.ext h')]
            simp) (by simp)]
          simp [h.1]) (fun e => by
        ext
        · simp [m2]
        · simp
        · simp only [fr_H_mul_c, fr_H_mul_u, fr_H_inv_c, fr_H_inv_u, fr_H_inv_v, fr_H_one_c]
          linear_combination m4 e) v
    have hv : (vCoordinateHom p).comp φ = 1 := locallyConstant_hom_ext_on_surface_generators (hV v).2 hz _ _ (f1.comp (vCoordinateHom p)) (IsLocallyConstant.const 1)
      (fun j => by rw [MonoidHom.comp_apply, f2]; rfl) (fun j => by rw [MonoidHom.comp_apply, f3, if_pos rfl]; rfl)
      fun j => by rw [MonoidHom.comp_apply, f4]; rfl
    have hv' : ∀ x, (φ x).v = 0 := fun x => DFunLike.congr_fun hv x
    let χ2 : D v →* Multiplicative (ZMod p) := MonoidHom.mk' (fun x => ofAdd (φ x).c) fun x x' => by
      rw [map_mul, fr_H_mul_c, hv', mul_zero, add_zero, ofAdd_add]
    have := hc χ2 (f1.comp fun u => ofAdd u.c) (fun j => congrArg (fun u : fr_H p => ofAdd u.c) (f2 j))
      fun j => congrArg (fun u : fr_H p => ofAdd u.c) (f3 j)
    have e1 : toAdd (χ2 d) = 0 := congrArg fr_H.c (f5 d hd)
    have e2 : ∀ j, toAdd (χ2 (y v (S.ev v j))) = l (S.ev v j).1 := fun j => congrArg fr_H.c (f4 j)
    simp only [e1, e2] at this
    exact this.symm)
  have hs : ∏ j, χ (y v (S.ev v j)) = 1 := by
    have := map_surfaceRelation_hom χ (α v) (β v) fun j => y v (S.ev v j)
    rw [(hV v).2.2.2.1, map_one, surfaceRelation_eq_prod_commGroup] at this
    exact this.symm
  obtain ⟨χ2, ⟨g1, g2, g3, g4⟩, -⟩ := (hV v).2.2.2.2 _ hz (fun _ => 1) (fun _ => 1) (fun j => χ (y v (S.ev v j)))
    (by rw [surfaceRelation_eq_prod_commGroup, hs])
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := exists_vertexHom_with_values_trivial_on_ker hV hU hz (Pi.mulSingle v fun j => χ (α v j))
    (Pi.mulSingle v fun j => χ (β v j)) (fun _ => 1) (fun _ => 1) (fun w => by simp [surfaceRelation_eq_prod_commGroup]) (fun e => by simp) v
  have e := locallyConstant_hom_ext_on_surface_generators (hV v).2 hz χ (φ * χ2) hχ (f1.mul g1) (fun j => by simp [f2, g2]) (fun j => by simp [f3, g3])
    fun j => by simp [f4, g4]
  have h1 := hc χ2 g1 g2 g3
  rw [hlin _ (by simp only [g4]; rw [← toAdd_prod, hs, toAdd_one])] at h1
  rw [e, MonoidHom.mul_apply, f5 d hd, one_mul]
  exact h1

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
