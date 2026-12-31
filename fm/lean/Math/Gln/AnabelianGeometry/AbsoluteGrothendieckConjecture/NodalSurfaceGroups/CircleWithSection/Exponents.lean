import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.OpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g k : ℕ}
  {a b : Fin g → (⊤ : Subgroup F)}

theorem sh_eq (hP : ProP p F) (hM : SurfSys p ⊤ g a b) {y w s : F} {u u' : ℤ_[p]} (hy : MaxCyc y) (hw : w ≠ 1)
    (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p y u' (s * w * s⁻¹)) : u' = u := by
  obtain ⟨t, ht⟩ := exists_padicPower_of_mem_cyc hP ((malnormal_main p F g a b hP hM).2.1 y s w hy hw (power_mem_aux h) (power_mem_aux h'))
  have k1 := padicPower_add₂ ht (padicPower_one_self ht)
  rw [add_comm] at k1
  have k2 := padicPower_conj s h
  rw [padicPower_unique k1 (padicPower_add₂ (padicPower_one_self ht) ht), mul_inv_cancel_right] at k2
  exact NodalSurfaceGroup.padicPow_exponent_unique hP hM hy.1 h' k2

theorem unit_eq_or_add_eq_zero_of_edge_power (hP : ProP p F) (hM : SurfSys p ⊤ g a b) {G : CuspidalGraphOfGroups F k 0} (hS : G.Str p (nl F)) (hC : G.Cls (nl F))
    (φ : F ≃* F) (hφ : Continuous φ) {u χ : ℤ_[p]ˣ} {I : CuspidalGraphOfGroups.Iso G G} (hN : G.NatBy p G φ u I) {c : F}
    (hc : MaxCyc c) {e : Fin k} (he : ConjCyc (G.c e) c) (h : IsPadicPower₄ p c χ (φ c)) :
    (u : ℤ_[p]) = χ ∨ (u : ℤ_[p]) + χ = 0 := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨v, hv⟩ := NodalSurfaceGroup.exists_unit_padicPow_of_procyclic_eq hP hM hc.1 ht.symm
  obtain ⟨w, hw⟩ := exists_padicPower hP (t * G.c e * t⁻¹) χ
  have k1 := padicPower_trans h (padicPower_map φ.toMonoidHom hφ hv)
  rw [mul_comm] at k1
  rw [padicPower_unique (padicPower_trans hv hw) k1] at hw
  have k2 := padicPower_conj t⁻¹ hw
  rw [show t⁻¹ * (t * G.c e * t⁻¹) * t⁻¹⁻¹ = G.c e by group] at k2
  obtain ⟨f, -, hf⟩ := hN
  obtain ⟨d, -, hd⟩ := hf (Sum.inl (e, true))
  obtain ⟨e1, ε, T, hε, k3⟩ : ∃ (e1 : Fin k) (ε : ℤ_[p]ˣ) (T : F), (ε = u ∨ ε = -u) ∧
      IsPadicPower₄ p (G.c e1) ε (T * φ (G.c e) * T⁻¹) := by
    generalize f (G.vx (Sum.inl (e, true))) * d = s at hd
    generalize I.τ (Sum.inl (e, true)) = x at hd
    rcases x with ⟨e1, _ | _⟩ | j
    · refine ⟨e1, -u, G.t e1 * s⁻¹, Or.inr rfl, ?_⟩
      have k4 := padicPower_conj (G.t e1) hd
      rw [eq_inv_of_mul_eq_one_left (hS.2.1 e1)] at k4
      have k5 := padicPower_neg₂ (padicPower_inv_inv k4)
      rw [inv_inv, inv_inv] at k5
      rw [show G.t e1 * s⁻¹ * φ (G.c e) * (G.t e1 * s⁻¹)⁻¹ = G.t e1 * (s⁻¹ * φ (G.c e) * s) * (G.t e1)⁻¹ by group]
      exact k5
    · exact ⟨e1, u, s⁻¹, Or.inl rfl, by rw [inv_inv]; exact hd⟩
    · exact j.elim0
  have k6 : t⁻¹ * φ.toMonoidHom (t * G.c e * t⁻¹) * t⁻¹⁻¹ =
      (t⁻¹ * φ t * T⁻¹) * (T * φ (G.c e) * T⁻¹) * (t⁻¹ * φ t * T⁻¹)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    group
  rw [k6] at k2
  obtain rfl : e1 = e := by
    by_contra hne
    exact hC.2 e1 e hne ⟨_, (cyc_eq_of_padicPower_unit k2).symm.trans (cyc_eq_of_padicPower_unit (padicPower_conj _ k3))⟩
  have k7 := sh_eq hP hM (hC.1 e1).1 (fun h0 => (hC.1 e1).1.1 (φ.injective (by
    rw [map_one, show φ (G.c e1) = T⁻¹ * (T * φ (G.c e1) * T⁻¹) * T by group, h0]; group))) k3 k2
  rcases hε with rfl | rfl
  · exact Or.inl k7.symm
  · exact Or.inr (by rw [k7, Units.val_neg, add_neg_cancel])

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem sh_uniq (hM : SurfSys p ⊤ g a b) {φ : F ≃* F} {u u' : ℤ_[p]} (h : ActsOnSecondHomologyBy p a b φ u)
    (h' : ActsOnSecondHomologyBy p a b φ u') : u = u' := by
  obtain ⟨l, l', hl, hl', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hM
  have := (h l l' hl hl').symm.trans (h' l l' hl hl')
  rwa [h1, mul_one, mul_one] at this

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem sh_comp {φ ψ : MulAut F} (hφ : Continuous φ) {u u' : ℤ_[p]} (h : ActsOnSecondHomologyBy p a b φ u)
    (h' : ActsOnSecondHomologyBy p a b ψ u') : ActsOnSecondHomologyBy p a b (φ * ψ : MulAut F) (u * u') := fun l l' hl hl' => by
  have k1 := h' _ _ (ActionOnDouble.phi_homComp p φ.toMonoidHom hφ hl) (ActionOnDouble.phi_homComp p φ.toMonoidHom hφ hl')
  have k2 := h l l' hl hl'
  exact k1.trans ((congrArg (u' * ·) k2).trans (by ring))

end
end AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
