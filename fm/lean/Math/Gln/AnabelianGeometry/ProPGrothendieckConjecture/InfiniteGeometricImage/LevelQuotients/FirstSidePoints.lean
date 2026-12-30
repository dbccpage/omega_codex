import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FrattiniCriterion

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative MulAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem a3_u1 {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I} (h : IsIntersectionPairingFamily (Y := Y) I) {k : MulAut Y.Q} {u w : ℤ_[p]ˣ} (a : HasMultiplier₂ k u) (c : HasMultiplier₂ k w) : u = w := by
  obtain ⟨O, cr, -⟩ := exists_Cr_subset_of_isOpen Y isOpen_univ trivial
  obtain ⟨g, y, L, s, b⟩ := exists_surface_generators_dual_basis Y cr.1
  have i : Fin g := ⟨0, zero_lt_two.trans_le s.1⟩
  obtain ⟨t, -, f⟩ := ((h O cr.1).1 _).1 (b.1 (.inl i)).1
  have := ((h O cr.1).2.2.1 _ u a (Ke_of_Cr cr a.1) t (y (.inl i))).symm.trans ((h O cr.1).2.2.1 _ w c (Ke_of_Cr cr a.1) _ _)
  exact Units.ext (mul_right_cancel₀ (by rw [f]; simp [show L (.inl i) (y (.inl i)) = _ from (b.1 (.inl i)).2.2 (.inl i)]) this)
theorem firstSide_point_isNode {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group E'] {κ : E →* MulAut M.Q} {κ' : E' →* MulAut M.Y.Q} {m : E →* E'}
    (cκ : Continuous fun z : E × M.Q => κ z.1 z.2) (cG : ∀ k ∈ κ'.range, Continuous k) (iG : In M.Y ≤ κ'.range) (gen : κ'.range ≤ (κ'.comp m).range ⊔ In M.Y) (ki : ∀ e z, κ' (m e) (M.i z) = M.i (κ e z))
    (fx : ∀ N : OpenNormalSubgroup M.Q, ∃ O ≤ N, ∀ᶠ e in nhds 1, ∀ f : M.Q → ℤ_[p], IsZeroExtendedHom O.toSubgroup f → f ∘ κ e = f) {y : M.Q} (y1 : y ≠ 1) : VirtuallySolubleAction.HoldsForPowersOnAllLayers p κ'.range (M.i y) := by
  refine ⟨fun z => y1 (by simpa [M.dbl.2.2.2.2.2.1] using congrArg M.r z), fun O n cr mO => ?_⟩
  have := v2_in (Y := M.Y)
  let P : Subgroup (MulAut M.Y.Q) := ⟨⟨⟨{k | k ∈ κ'.range ∧ ∀ l : M.Y.Q → ℤ_[p], IsZeroExtendedHom O l → l (k (M.i y ^ n)) = l (M.i y ^ n)}, fun {s t} u w => ⟨mul_mem u.1 w.1, fun l o =>
    (w.2 _ (isForm_comp_of_isOpenInvariant o (cG s u.1) (Ke_of_Cr cr (cG s u.1)))).trans (u.2 l o)⟩⟩, one_mem _, fun _ _ => rfl⟩, fun {s} u => ⟨inv_mem u.1, fun l o => by
      simpa using (u.2 _ (isForm_comp_of_isOpenInvariant o (cG _ (inv_mem u.1)) (Ke_of_Cr cr (cG _ (inv_mem u.1))))).symm⟩⟩
  have hV : ∀ᶠ e in nhds (1 : E), κ' (m e) ∈ P := by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (O.comap M.i : Set M.Q)) (cr.1.preimage M.dbl.2.2.1) (one_mem _)
    obtain ⟨O₂, le2, ev⟩ := fx N
    have := O₂.toSubgroup.quotient_finite_of_isOpen O₂.isOpen'
    filter_upwards [ev, isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * κ e y ∈ O₂) fun y _ => (O₂.isOpen.preimage (continuous_snd.inv.mul cκ)).mem_nhds (by simp)] with e he hc
    refine ⟨⟨m e, rfl⟩, fun l hl => ?_⟩
    rw [← map_pow, ki]
    have zO : M.i (y ^ n) ∈ O := by simpa using mO
    have kO : M.i (κ e (y ^ n)) ∈ O := ki e _ ▸ ((Ke_of_Cr cr (cG _ ⟨m e, rfl⟩)).2 _).2 zO
    obtain ⟨f, hf, ef⟩ := IR.exists_extension_of_additive_on_open (O := O₂.toSubgroup) O₂.isOpen' (fun x => l (M.i x)) ((hl.1.comp M.dbl.2.2.1).comp continuous_subtype_val) (fun a b => by simpa using hl.2.2 _ (hN (le2 a.2)) _ (hN (le2 b.2)))
    obtain ⟨k, k0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O₂.toSubgroup) Subgroup.index_ne_zero_of_finite (y ^ n)
    have w' : κ e ((y ^ n) ^ k) ∈ O₂.toSubgroup := by simpa using mul_mem w (hc ((y ^ n) ^ k) trivial)
    have t := congrFun (he f hf) ((y ^ n) ^ k)
    rw [Function.comp, ef ⟨_, w'⟩, ef ⟨_, w⟩] at t
    simp only [map_pow (κ e) (y ^ n), map_pow M.i _ k] at t
    rw [u_n hl kO, u_n hl zO] at t
    simpa [k0.ne'] using t
  have oV := Subgroup.isOpen_of_mem_nhds (P.comap (κ'.comp m)) hV
  have := (P.comap (κ'.comp m)).quotient_finite_of_isOpen oV
  refine ⟨P, fun _ u => u.1, Subgroup.relIndex_ne_zero_trans (K := (P.comap (κ'.comp m)).map (κ'.comp m) ⊔ In M.Y) (relIndex_ne_zero_of_coset_representatives (S := In M.Y) ?_ le_sup_right fun g w => ?_)
    (mt (Subgroup.relIndex_eq_zero_of_le_right gen) (relIndex_sup_inner_ne_zero (S := (κ'.comp m).range) (by rw [Subgroup.relIndex_self]; exact one_ne_zero) fun z => ?_)), fun k u => ⟨(Ke_of_Cr cr (cG k u.1)).2, fun l l' s t => by rw [u.2 l s, u.2 l' t]⟩⟩
  · rw [In, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    exact mt (fun z => Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le (show O ≤ P.comap MulAut.conj from fun y u => ⟨iG ⟨y, rfl⟩, fun l o => congrFun (form_comp_conj o u) _⟩))) (index_ne_zero_and_pow_index_mem cr).1
  · rw [sup_comm] at w
    obtain ⟨t, b, s, ⟨e, he, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 w
    exact ⟨t, b, by rw [inv_mul_cancel_left]; exact he⟩
  · rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap] at z
    have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map (κ'.comp m) _) z
    rw [Subgroup.relIndex_top_right] at this
    exact Subgroup.index_ne_zero_of_finite this
end ProPGrothendieck.SO.M
