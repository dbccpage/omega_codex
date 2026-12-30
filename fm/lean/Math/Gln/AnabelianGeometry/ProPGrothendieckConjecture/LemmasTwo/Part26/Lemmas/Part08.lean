import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology Multiplicative AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
theorem ramifiedLayerSetting.fin {p l : ℕ} {D I : Subgroup P} {U : OpenNormalSubgroup P} (h : ramifiedLayerSetting p l D I U) {n m : ℕ} {a b : Fin n → P} {a' b' : Fin m → U.toSubgroup} (sP : IsProPSurfaceGroup l a b) (sU : IsProPSurfaceGroup l a' b') (nm : n < m) :
    ∃ z : U.toSubgroup, z.1 ∈ D ∧ Tendsto (fun k => z ^ l ^ k) atTop (𝓝 1) ∧ (∀ V : OpenNormalSubgroup P, ¬ p ∣ V.toSubgroup.index → z.1 ∈ V) ∧
      ∀ F : Set U.toSubgroup, F = {y | ∀ f : U.toSubgroup →* Multiplicative (ZMod l), Continuous f → f y = 1} → z ∈ F ∧ ∃ O, IsOpenNormalOfPrimePowerIndex l O ∧ z ∉ O ∧ ∀ y ∈ F, ∀ u, y * u * y⁻¹ * u⁻¹ ∈ O := by
  have := Fact.mk h.hl
  have := finite_heisenberg (l := l)
  obtain ⟨β, α, β', γ, cβ, cα, cβ', cγ, eβ, eγ, o, oγ⟩ := h.pair sP sU nm
  obtain ⟨φ, lc, pa, pb⟩ := exists_heisenberg_lift_of_surfaceCupForm_eq_zero sU cβ cα o
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.toOpenSubgroup.isClosed.isCompact
  have : Nonempty {V : OpenNormalSubgroup P // ¬ p ∣ V.toSubgroup.index} := ⟨⟨⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup P).Normal⟩, fun q => h.hp.one_lt.ne' (Nat.dvd_one.1 (Subgroup.index_top (G := P) ▸ q))⟩⟩
  have cl : ∀ V : {V : OpenNormalSubgroup P // ¬ p ∣ V.toSubgroup.index}, IsClosed {z : U.toSubgroup | z.1 ∈ D ∧ z.1 ∈ V.1.toSubgroup ∧ φ z ≠ 1} := fun V =>
    (h.cD.preimage continuous_subtype_val).inter ((V.1.toOpenSubgroup.isClosed.preimage continuous_subtype_val).inter (lc.isOpen_fiber 1).isClosed_compl)
  obtain ⟨z0, hz0⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun V : {V : OpenNormalSubgroup P // ¬ p ∣ V.toSubgroup.index} => {z : U.toSubgroup | z.1 ∈ D ∧ z.1 ∈ V.1.toSubgroup ∧ φ z ≠ 1})
    (fun V W => ⟨⟨⟨⟨V.1.toSubgroup ⊓ W.1.toSubgroup, V.1.isOpen.inter W.1.isOpen⟩, inferInstanceAs (V.1.toSubgroup ⊓ W.1.toSubgroup).Normal⟩, prime_not_dvd_index_inf h.hp _ _ V.2 W.2⟩,
      fun z hz => ⟨hz.1, hz.2.1.1, hz.2.2⟩, fun z hz => ⟨hz.1, hz.2.1.2, hz.2.2⟩⟩)
    (fun V => h.nz sP cβ' cγ eβ eγ oγ pa pb V.1 V.2) (fun V => (cl V).isCompact) cl
  have h0 := Set.mem_iInter.1 hz0
  have F0 : ∀ y, (∀ f : U.toSubgroup →* Multiplicative (ZMod l), Continuous f → f y = 1) → φ y = ⟨0, 0, (φ y).c⟩ := fun y hy =>
    kap_Heis.ext (ofAdd_eq_one.1 (show heisenbergFirstCoord₃.comp φ y = 1 by rw [pa]; exact hy β cβ)) (ofAdd_eq_one.1 (show heisenbergSecondCoord₂.comp φ y = 1 by rw [pb]; exact hy α cα)) rfl
  obtain ⟨z, zK, zt, zφ⟩ := exists_l_part_of_element h.hl z0
  have zD : z.1 ∈ D := zK (D.subgroupOf U.toSubgroup) (h.cD.preimage continuous_subtype_val) (h0 (Classical.arbitrary _)).1
  have zV : ∀ V : OpenNormalSubgroup P, ¬ p ∣ V.toSubgroup.index → z.1 ∈ V.toSubgroup := fun V i =>
    zK (V.toSubgroup.subgroupOf U.toSubgroup) (V.toOpenSubgroup.isClosed.preimage continuous_subtype_val) (h0 ⟨V, i⟩).2.1
  have e : φ z = φ z0 := zφ _ φ lc (by
    rw [F0 z0 fun f cf => h.kf (h0 (Classical.arbitrary _)).1 (fun V i => (h0 ⟨V, i⟩).2.1) cf, heisenberg_central_pow, CharP.cast_eq_zero, zero_mul]
    rfl)
  refine ⟨z, zD, zt, zV, fun F hF => ?_⟩
  subst hF
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 ((isPGroup_heisenberg (l := l)).to_subgroup φ.range)
  refine ⟨fun f cf => h.kf zD zV cf, φ.ker, ⟨lc.isOpen_fiber 1, inferInstance, k, by rw [Subgroup.index_ker, hk]⟩, fun q => (h0 (Classical.arbitrary _)).2.2 (e.symm.trans q), fun y hy u => ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, F0 y hy]
  exact heisenberg_central_commutator_eq_one _ _
end ProPGrothendieck.MotivicMarkedExtensions.T1
