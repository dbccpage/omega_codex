import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.OneParameterSubgroups

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.F Filter Topology
theorem gc_mono {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G s} {U : Subgroup Y.Q} {c} {T T' : ℂ_[p] → Prop} (h : GeneratorWeightsBelowDegree G s U c T) (k : ∀ z, T z → T' z) : GeneratorWeightsBelowDegree G s U c T' := h.imp fun _ o => ⟨fun z m => k z (o.1 z m), o.2⟩
theorem maximal_words_vanish_of (hu : InnerOrConstantMoments) (an : InnerLayerFiniteOrderMultiplier) (bq : LastStepWeightOnRay) (re : NonvanishingWordsWeightPairs) (mv : MaximalWordLengthWeights) (cq : OneRootConstantMoments) (k1 : K1) (pl : LastStepWeightPlanes) (gj : MovingWeightPlaneStatement) : MaximalWordsVanishOnRootDuals := by
  unfold K1 LastStepWeightPlanes MovingWeightPlaneStatement ForallInfiniteMultiplierWeights at *
  intro p _ Y G s q U a b c d e f g h φ κ o gc ev k0 k kn mx
  have F : ∀ {T}, ForallGroupMultiplierLayer T → T p Y G s q _ U := fun t => t p Y G s q U a b c d e f g h
  by_contra n
  have cm := (F hu).resolve_left fun z => o (F an z)
  have g2 := (F k1 φ κ o gc ev k0).1
  have z : κ ≠ 0 := fun z => by simp [z] at k0
  have B : ∀ β, IsLastStepWeight G s U β → β = 0 ∨ β = κ ∨ β = 2 * κ := fun β t => by
    obtain ⟨_, rfl, w | ⟨r, r0, w⟩⟩ := F bq _ β g2 t
    · exact .inl w
    obtain rfl := eq_add_of_sub_eq w
    obtain rfl | r0 := r0.eq_or_lt
    · simp
    obtain ⟨t, x, a, u, v⟩ := F pl φ _ o gc ev k0 r r0 t
    obtain rfl : r = 1 := by_contra fun y => F cq t _ r x a z r0 u (v y) cm
    exact .inr (.inr (by push_cast; ring))
  obtain ⟨γ, κ', L, u, v, w⟩ := F re _ _ k kn (gc 3) g2 mx n
  have y : ∀ i, γ i = κ := fun i => by
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u i
    obtain t | t | t := B _ u4 <;> rw [show κ' i = κ from u3] at t
    · rw [eq_neg_of_add_eq_zero_left t, map_neg, k0] at u2; norm_num at u2
    · exact (u1 (by simpa using t)).elim
    · linear_combination t
  replace w : _ = (k + 2) * κ := w.trans (by simp [y, show ∀ i, L i = κ from v]; ring)
  obtain ⟨t, x, a, u, -⟩ := F pl φ κ o gc ev k0 1 one_pos (by simpa [y, show κ' 0 = κ from (u 0).2.1] using (u 0).2.2)
  exact F gj φ κ o gc ev k0 k t x a kn w (F mv κ z k g2 mx w B) (by simpa [two_mul] using u) cm
theorem no_of (vu : LongWordsVanishAndFlags) (gn : LayerMatrixRepresentations) (kf : PositiveWeightsMaximalWordLength) (rc : MaximalWordsNonvanishingOnRoots) (re : NonvanishingWordsWeightPairs) (ug : MaximalWordsVanishOnRootDuals) : NoSolubleNormalData := by
  unfold MaximalWordsVanishOnRootDuals ForallInfiniteMultiplierWeights at ug
  intro p _ Y Z D u sw so mo
  obtain ⟨ju, fl, -⟩ := vu p Y Z D u sw so mo
  replace gn := gn p Y Z D u sw so mo
  obtain ⟨-, nm, -, ku, cu, sm, ⟨s, φ, po⟩, ht⟩ := sw
  have F : ∀ {T}, ForallGroupMultiplierLayer T → ∀ s U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup U → T p Y _ (Z.κ s) (u s) _ U := fun t s U c => t p Y _ _ _ U mo ju (by rintro _ ⟨e, m, rfl⟩; exact ⟨(sm e).1, (ku m : u e = 1) ▸ (sm e).2⟩) (sm s).1 (sm s).2
    (Subgroup.le_normalizer_map Z.κ ⟨s, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (fl s) c
  have g : ∀ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup U → ∀ c, GeneratorWeightsBelowDegree (D.map Z.κ) (Z.κ s) U c (1 ≤ φ ·) := fun U c i => by
    obtain ⟨n, μ, P, a, -, b⟩ := gn U c
    exact ((b s).2 i).elim fun j o => gc_mono o (po _ _ (a j).1)
  have t : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨k, mx⟩ := F kf s ⊤ t φ fun U c => g U c 2
  obtain ⟨k0, U, c, r⟩ := F rc s ⊤ t k mx
  obtain ⟨γ, κ, L, a1, a2, a3⟩ := F re s U c _ _ k k0 (g U c 3) (g U c 2) mx r
  obtain ⟨n, μ, P, a, b, d⟩ := gn U c
  obtain ⟨s', ψ, o, e, z, m, y⟩ := ht n μ P u s a (fun z => (a1 0).2.2.elim fun l h => h.2.2.1.elim fun t v => v.2 (b z t v.1 l h.1)) cu fun o => by
    have := congrArg φ a3
    rw [show lm p (zC p (u s)) = 0 from (exists_isPadicUnitLog_of_hasMultiplier (sm s).1 (sm s).2).elim fun c h => by rw [h.lm, h.fin o, map_zero], map_zero, map_add, map_sum, map_sum, Fin.sum_univ_two] at this
    linarith [(a1 0).1, (a1 1).1, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => zero_le_one.trans (a2 i)]
  exact r (F ug s' U c ψ z o (fun i => ((d s').2 i).elim fun j h => gc_mono h (e j)) ((d s').1 z m) y k k0 mx)
end ProPGrothendieck.SO.A.U
