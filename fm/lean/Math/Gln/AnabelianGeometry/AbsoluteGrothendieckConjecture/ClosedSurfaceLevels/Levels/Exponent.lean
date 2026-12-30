import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.OpenImage

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g k n : ℕ} {α β : Fin g → F} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem exists_generator_padicPow_of_map_eq (H : IsGoodRigidPresentation p α β x G) {κ : F ≃* F} (hκ : Continuous κ) {u : ℤ_[p]}
    (h : ∀ b : GraphFlag k n, ∃ (b' : GraphFlag k n) (f : F), b'.isLeft = b.isLeft ∧
      (G.D (G.vx b)).map κ.toMonoidHom = cj f (G.D (G.vx b')) ∧ IsPadicPower₄ p (G.y b') u (f⁻¹ * κ (G.y b) * f))
    {X V : Subgroup F} (hX : X ∈ conjCyclicGroups G.c) (hV : V ∈ conjVertexGroups G) (hl : X ≤ V) (a1 : X.map κ.toMonoidHom = X)
    (a2 : V.map κ.toMonoidHom = V) : ∃ c : F, X = Cyc c ∧ IsPadicPower₄ p c u (κ c) := by
  obtain ⟨c, o⟩ := exists_oriented_generator H (Or.inl hX) hV hl
  obtain ⟨z, hz, hzX⟩ := exists_maximal_procyclic_of_flag H (Or.inl hX)
  refine ⟨c, o.cyc, ?_⟩
  have hc := o.cyc
  obtain ⟨b, f, e1, e2, e3⟩ := id o
  obtain ⟨b', f', -, h1, h2⟩ := h b
  have h3 := padicPower_conj (κ f * f') h2
  rw [show κ f * f' * (f'⁻¹ * κ (G.y b) * f') * (κ f * f')⁻¹ = κ c by rw [e3, map_mul, map_mul, map_inv]; group] at h3
  have h4 : X ≤ Cyc (κ f * f' * G.y b' * (κ f * f')⁻¹) := by
    rw [← a1, hc, procyclic_map_of_continuous _ hκ]
    exact CuspGroups₂.grp_le_of_mem (power_mem_aux h3)
  have h5 : X = Cyc (κ f * f' * G.y b' * (κ f * f')⁻¹) := le_antisymm h4 (hzX ▸ hz.2 _ (hzX ▸ h4))
  rwa [oriented_generator_unique H (c' := c) ⟨b', κ f * f', by rw [← a2, e1, map_cj_mulEquiv, h1, cj_mul_left], h5.trans (Cyc_conj_eq_cj _ _), rfl⟩ o]
    at h3

theorem character_apply_eq_pow_toZModPow {m : ℕ} (t : F →* Multiplicative (ZMod (p ^ m))) (ht : IsLocallyConstant t) {κ : F ≃* F}
    (hκ : Continuous κ) {u : ℤ_[p]} {c d : F} (h : IsPadicPower₄ p c u (κ c)) (hd : d ∈ Cyc c) :
    t (κ d) = t d ^ (PadicInt.toZModPow m u).val := by
  refine procyclic_le_of_isClosed₄ (W := (t.comp κ.toMonoidHom).eqLocus ((powMonoidHom (PadicInt.toZModPow m u).val).comp t)) ?_ ?_ hd
  · have := ((ht.comp_continuous hκ).comp₂ ht fun a b => a = b ^ (PadicInt.toZModPow m u).val).isClosed_fiber True
    convert this using 1
    ext a
    exact (iff_true _ ▸ Iff.rfl : _ ↔ (_ ↔ True)).trans eq_iff_iff.symm
  · obtain ⟨uu, h1, h2, h3⟩ := h
    have h4 := ProfiniteSurfaceGroupLocal.SufficientConditions.mk_padicInt_hom_eq_pow_of_modEq p uu h1 t.ker (ht.isOpen_fiber 1) m _ u (by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow]
      have := pow_card_eq_one' (x := t (uu (Multiplicative.ofAdd 1)))
      rwa [show Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m from Nat.card_zmod _] at this) (Nat.ModEq.refl _)
    rw [h2, h3] at h4
    have h5 := congrArg (QuotientGroup.kerLift t) h4
    rwa [map_pow, QuotientGroup.kerLift_mk, QuotientGroup.kerLift_mk] at h5
end

variable (p) in
theorem level_exponent_of_levelTrees (h0 : QuotientGenusAndHomologyAction p) (hL : LevelTrees p) : FirstAuxiliaryStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H e u hu N _ hN C hC V hV hl he m ψ hψ c c' hc hc'
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨-, ⟨L, h⟩, hv, -⟩ := hL hp Γ E π g n α β x H N hN
  obtain ⟨-, e1, e2, -⟩ := hv L h
  rw [← e2] at hC
  rw [← e1] at hV
  obtain ⟨X, hX, rfl⟩ := mem_ed_iff_exists_pre.1 hC
  obtain ⟨W, hW, rfl⟩ := mem_vt_iff_exists_pre.1 hV
  have hs := h.2.1.2.1
  obtain ⟨κ, hκ⟩ := exists_mulEquiv_lift_conjNormal (e := e) h.1 h.2.1 h.2.1 ((mem_extNormaliser_iff_conj_eq π).1 he.1.1).symm
  obtain ⟨z, rfl, hz⟩ := exists_generator_padicPow_of_map_eq (isGoodRigidPresentation_of_level hp h) hκ.2.1 (flag_generator_image_padicPow h0 hp H h hκ hu) hX hW ((levelPreimage_le_iff L hs).1 hl)
    ((levelPreimage_inj L hs).1 ((hκ.pre _).trans ((mem_extNormaliser_iff_conj_eq π).1 he.1.2)))
    ((levelPreimage_inj L hs).1 ((hκ.pre _).trans ((mem_extNormaliser_iff_conj_eq π).1 he.2)))
  obtain ⟨t, ht⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lift L.q hs ψ fun d hd => (h.2.1.2.2 d).1 hd ψ.ker inferInstance (hψ.isOpen_fiber 1) (by
    have h1 := Subgroup.card_subgroup_dvd_card ψ.range
    rw [show Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m from Nat.card_zmod _, ← Subgroup.index_ker] at h1
    exact ((Nat.dvd_prime_pow Fact.out).1 h1).imp fun _ a => a.2)
  have hlc : IsLocallyConstant t := fun s =>
    (h.2.1.1.isClosedMap.isQuotientMap h.2.1.1 hs).isOpen_preimage.1 (by
      rw [← Set.preimage_comp, show t ∘ L.q = ψ from funext ht]
      exact hψ s)
  rw [← ht, ← ht, hκ.2.2 c c' hc']
  exact character_apply_eq_pow_toZModPow t hlc hκ.2.1 hz ((mem_pre' L c).1 hc)
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
