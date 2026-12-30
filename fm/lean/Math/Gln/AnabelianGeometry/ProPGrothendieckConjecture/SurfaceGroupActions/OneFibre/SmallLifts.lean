import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.TwistedConstants

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {k Q F E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}
theorem eventually_nhds_one_lift_fixes (hs : IsOddProPSurfaceGroup p a b) (hi : Nonempty (k →+* PadicAlgCl p)) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (j : Q →* E) (π : E →* (k ≃ₐ[F] k)) (κ : E →* MulAut Q)
    (hjc : Continuous j) (hji : Function.Injective j) (hπc : Continuous π) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (z : T.KK) :
    ∀ᶠ e in 𝓝 (1 : E), ∀ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅ → τ z = z := by
  let N : OpenSubgroup Q := ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z⟩
  have hN : z ∈ fx k T.af N := (tower_mem_fixedField_iff T _ _).2 fun d hd => hd
  obtain ⟨N', hN'⟩ := allTowerLevelOne_holds p k Q a b hs hi T hT N
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (N ⊓ N').isClopen (N ⊓ N').one_mem
  have hz : z ∈ fx k T.af M.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d hd => (hM hd).1
  obtain ⟨s, hs⟩ := act_lev allTowerSecondProperty_holds T M ⟨z, hz⟩
  have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ x ∈ s, π e x = x := (eventually_all_finset s).2 fun x _ =>
    ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage hπc).mem_nhds (by simp)
  filter_upwards [h1, act_cen j κ hjc hji hκ M.toSubgroup M.isOpen] with e he hc φ hφ
  obtain ⟨θ, hθ, hθz⟩ := hs (π e).toRingEquiv he
  have h2 : ∀ d, κ e d ∈ M.toSubgroup ↔ d ∈ M.toSubgroup := fun d =>
    ⟨fun h => by simpa using M.toSubgroup.mul_mem h (hc d), fun h => by simpa using M.toSubgroup.mul_mem h (M.toSubgroup.inv_mem (hc d))⟩
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (fx k T.af M.toSubgroup).val.toRingHom φ fun w => by
    have : ∀ w, w ∈ Set.range (fx k T.af M.toSubgroup).val.toRingHom ↔ w ∈ fx k T.af M.toSubgroup := fun w => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
    rw [this, this, tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun h d hd => φ.injective (by rw [hφ.2.1, h _ ((h2 d).2 hd)]), fun h d hd => ?_⟩
    obtain ⟨d, rfl⟩ := (κ e).surjective d
    rw [← hφ.2.1, h _ ((h2 d).1 hd)]
  replace ht : ∀ y, (t y).1 = φ y.1 := ht
  have h3 := hN' M (fun d hd => (hM hd).2) (θ.trans t.symm) ⟨fun c => t.symm_apply_eq.2 (Subtype.ext (by
      rw [ht]; exact (congrArg Subtype.val (hθ.1 c)).trans (hφ.1 c).symm)), fun q y y' hy => φ.injective (by
      have e1 := (tower_mem_fixedField_iff T _ _).1 (θ y).2 _ (hc q)
      show φ (t.symm (θ y')).1 = φ (T.af q (t.symm (θ y)).1)
      rw [hφ.2.1, ← ht, ← ht, t.apply_symm_apply, t.apply_symm_apply, hθ.2 q y y' hy]
      conv_rhs => rw [← e1, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      rfl)⟩ ⟨z, hz⟩ hN
  have h4 : t ⟨z, hz⟩ = ⟨z, hz⟩ := (hθz.symm.trans (t.symm_apply_eq.1 h3)).symm
  exact (ht _).symm.trans (congrArg Subtype.val h4)
end
theorem openSubgroupExtension_holds : OpenSubgroupExtension := by
  intro p _ Y k _ _ _ F E _ _ _ _ _ _ _ _ j π κ hs _ hi jc ji pc ps _ hκ sp T C hT h
  have kc : ∀ e, Continuous (κ e) := fun e => by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    simp only [Function.comp_def, hκ]
    fun_prop
  have km : ∀ a b x, κ a (κ b x) = κ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have : CompactSpace (k ≃ₐ[F] k) := ps.compactSpace pc
  have om : IsOpenMap π := π.isOpenMap_of_sigmaCompact ps pc
  have ev : ∀ B : Finset T.KK, ∀ᶠ e in 𝓝 (1 : E), ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := fun B => by
    have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ x ∈ C, π e x = x := (eventually_all_finset C).2 fun x _ =>
      ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage pc).mem_nhds (by simp)
    filter_upwards [h1, (eventually_all_finset B).2 fun z _ => eventually_nhds_one_lift_fixes hs hi T hT j π κ jc ji pc hκ z] with e he hb
    obtain ⟨τ, o⟩ := h e he
    exact ⟨τ, o.1, o.2.1, fun z hz => hb z hz τ o⟩
  have core : ∀ e, ∃! θ : T.KK →+* T.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ (π e c)) ∧ ∀ v z, θ (T.af (κ e⁻¹ v) z) = T.af v (θ z) := fun e =>
    TowerLevels₃.existsUnique_equivariant_tower_hom hs hi sp T T hT (κ e⁻¹ : Y.Q →* Y.Q) (kc _) (by
      rw [MonoidHom.range_eq_top.2 (κ e⁻¹).surjective]; exact isOpen_univ) (π e) fun B B' => by
      have h1 : ∀ᶠ x in 𝓝 (1 : E), ∃ τ, T.LiesOverWithActionFixing (π (e⁻¹ * x * e)) τ (κ (e⁻¹ * x * e)) B :=
        ((by fun_prop : Continuous fun x => e⁻¹ * x * e).tendsto' 1 1 (by simp)).eventually (ev B)
      obtain ⟨c, hc⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (map_one π ▸ om.image_mem_nhds (h1.and (ev B')))
      refine ⟨c, fun s hs => ?_⟩
      obtain ⟨d, ⟨⟨τ, o⟩, τ', o'⟩, rfl⟩ := hc s hs
      refine ⟨τ, τ', _, _, by rwa [← map_inv, ← map_mul, ← map_mul], o', fun v => ?_⟩
      show κ e⁻¹ (κ d v) = κ (e⁻¹ * d * e) (κ e⁻¹ v)
      rw [km, km, mul_inv_cancel_right]
  intro e
  obtain ⟨θ, ⟨t1, t2⟩, -⟩ := core e
  obtain ⟨η, ⟨u1, u2⟩, -⟩ := core e⁻¹
  have t3 : ∀ d z, θ (T.af d z) = T.af (κ e d) (θ z) := fun d z => by
    rw [← t2, km]; simp
  have id1 : θ.comp η = RingHom.id _ := (core 1).unique
    ⟨fun c => by
      show θ (η _) = _
      rw [u1, t1, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel],
     fun v z => by
      show θ (η _) = T.af v (θ (η z))
      rw [← t2, ← u2, km]; simp⟩
    ⟨fun c => by simp, fun v z => by simp⟩
  exact ⟨RingEquiv.ofBijective θ ⟨θ.injective, fun y => ⟨η y, DFunLike.congr_fun id1 y⟩⟩, t1, t3, by simp⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
