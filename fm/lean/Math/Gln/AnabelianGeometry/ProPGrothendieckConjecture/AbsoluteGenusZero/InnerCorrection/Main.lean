import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.NormalisedCoordinate.DivisorCharacter

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c : Cusp₂ S} {κ α : CuspidalAut S}
  {k F : Type} [Field k] [Field F] [Algebra k F] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k} {M : IntermediateField k F} {h : Ge M →* P}
theorem tp_mp_map_cusps (H : AllLayersGenusZero S) (l : IsLayer₂ S O) (κ : CuspidalAut S) (s : ThreeDistinctCuspClasses O a b c) : ThreeDistinctCuspClasses (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) :=
  have x := ((H O l).2.2.2 κ).2
  ⟨mt (x _ _).1.1 s.1, mt (x _ _).1.1 s.2.1, mt (x _ _).1.1 s.2.2⟩
theorem ta_id_inv_mul (H : AllLayersGenusZero S) {g : k → k} (i : Function.Injective g) (x : TransportsAllCrossRatios u g α) (y : TransportsAllCrossRatios u g κ) : TransportsAllCrossRatios u id (α⁻¹ * κ) := fun O a b c d l s t => i (by
  have := x _ _ _ _ _ ((H O l).2.2.2 (α⁻¹ * κ)).1 (tp_mp_map_cusps H l _ s) (tp_mp_map_cusps H l _ t)
  rw [Tr, ← CuspidalAut.mp_mul, mul_inv_cancel_left] at this
  rw [← this, id, ← y O a b c d l s t]
  simp)
theorem tr_of_ta (H : AllLayersGenusZero S) (A : At u ζ) (g : RingAut k) (y : TransportsAllCrossRatios u g κ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) (d : Cusp₂ S) : Tr u g κ O a b c d := by
  have x := (H O l).2.2.2 κ
  by_cases i : SameCuspClass O d a
  · simp [Tr, cr, xr, (A.sep _ _ _ l).2 i, (A.sep _ _ _ x.1).2 ((x.2 _ _).1.2 i)]
  by_cases j : SameCuspClass O d b
  · simp [Tr, cr, xr, (A.sep _ _ _ l).2 j, (A.sep _ _ _ x.1).2 ((x.2 _ _).1.2 j)]
  exact y O a b c d l s ⟨s.1, i, j⟩
theorem transcendental_normalised_coordinate {w : Subgroup P → F} (t : Algebra.trdeg k M = 1) (f : IsLayerCoordinateSystem h u w ζ) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) : Transcendental k (wn u w O a b c) := by
  have m := (f.2 O l).1.1
  have q := fun x y => f.1.sep O x y l
  refine transcendental_of_trdeg_one_le_adjoin t ?_
  rwa [wn, adjoin_crossRatio_eq_adjoin (mt (q _ _).1 s.1) (mt (q _ _).1 s.2.1) (mt (q _ _).1 s.2.2) (transcendental_of_trdeg_one_le_adjoin t m)]
theorem og_and_xr_mul_of_eq_conj {γ : RingAut F} {g : k → k} (o : Og γ g) (x : ActsByCuspidalAut h γ α) (s₀ : Ge M) (e : (α⁻¹ * κ).1.1 = MulAut.conj (h s₀)) :
    Og (γ * s₀.1.toRingEquiv) g ∧ ActsByCuspidalAut h (γ * s₀.1.toRingEquiv) κ := by
  have f : ∀ z ∈ M, s₀.1 z = z := fun z m => s₀.1.commutes ⟨z, m⟩
  refine ⟨fun c => ?_, fun z => ?_, fun s s' v => ?_⟩
  · exact (congrArg γ (f _ (M.algebraMap_mem c))).trans (o c)
  · exact (x.1 (s₀.1 z)).trans ⟨fun m => s₀.1.injective (f _ m) ▸ m, fun m => (f z m).symm ▸ m⟩
  · have : κ.1.1 = α.1.1 * MulAut.conj (h s₀) := by rw [← e]; simp
    rw [this, x.2 (s₀ * s * s₀⁻¹) s' fun z => ?_]
    · simp
    · have := v (s₀.1.symm z)
      change s'.1 (γ (s₀.1 (s₀.1.symm z))) = _ at this
      rw [AlgEquiv.apply_symm_apply] at this
      exact this
end
theorem lf_of (ly : LayersGenusZero) (up : InnerOfCrossRatioPreserving) (ex : SubfieldMapExtension) (xa : FieldMapsMoveCrossRatios) (xe : CoordinateAutomorphismExtension) : LF := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka A F _ _ _ M C h w mc fm e g pa ta
  have H : AllLayersGenusZero X.S := ly p n P X.S
  have G := (H ⊤ .top).1
  obtain ⟨-, b, -⟩ := id G.2
  obtain ⟨a, ab, -⟩ := G.third b b
  obtain ⟨c, ca, cb⟩ := G.third a b
  have s : ThreeDistinctCuspClasses ⊤ a b c := ⟨ab, ca, cb⟩
  have s' := tp_mp_map_cusps H .top (κ e) s
  have r := tr_of_ta H A g ta .top s
  simp only [Tr] at r
  rw [CuspidalAut.mp_top] at s' r
  obtain ⟨γ, m, o⟩ := (ex _ F g).2 _ _ (transcendental_normalised_coordinate mc.1.2.1 fm .top s) (transcendental_normalised_coordinate mc.1.2.1 fm .top s')
  obtain ⟨α, x, y, za, zb, zc⟩ := xe p n P X.S F M C h p2 mc u w ζ γ g fm o _ _ _ _ _ _ s s' m (by
    rw [← Set.range_comp, ← (κ e).1.2.2.surjective.range_comp (cr u ⊤ _ _ _)]
    exact congrArg _ (funext fun d => (r d).symm))
  have t := ta_id_inv_mul H g.injective (xa p n P X.S F M C h p2 mc u w ζ γ g fm o α x).1 ta
  have z : ∀ d, SameCuspClass ⊤ (α.1.2.2 d) ((κ e).1.2.2 d) → SameCuspClass ⊤ ((α⁻¹ * κ e).1.2.2 d) d := fun d i => by
    rw [← (((H ⊤ .top).2.2.2 α).2 _ _).1, CuspidalAut.mp_top, show α.1.2.2 ((α⁻¹ * κ e).1.2.2 d) = (κ e).1.2.2 d by simp]
    exact i.symm
  have : CharZero Ω := ι.charZero
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have j : α.1.2.1 = (κ e).1.2.1 := by
    rw [y, (ka.1 e).2]
    exact cyclotomicCharacter_eq_of_ringHom_comm p ι (X.π e).toRingEquiv g pa
  obtain ⟨q, i⟩ := up p n P X.S _ u ζ _ A (by simp [j]) (H.kp .top A t CuspidalAut.mp_top s (z a za) (z b zb) (z c zc)) t
  obtain ⟨s₀, rfl⟩ := mc.2.2.1 q
  exact ⟨_, og_and_xr_mul_of_eq_conj o x s₀ i⟩
end ProPGrothendieck.AbsoluteGenusZero
