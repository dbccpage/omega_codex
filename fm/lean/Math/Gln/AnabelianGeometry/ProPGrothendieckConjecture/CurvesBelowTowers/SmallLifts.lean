import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallAutomorphisms

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK}

theorem mem_subfield_of_constants_of_tower (e : T.Ext ι U J) (S : Subfield U.KK) (h1 : ∀ c, algebraMap k' U.KK c ∈ S) (h2 : ∀ z, J z ∈ S) (y : U.KK) : y ∈ S := by
  have : adjoin k' (Set.range J) ≤ S.toIntermediateField h1 := adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact h2 z)
  exact this (e.gen ▸ mem_top)

theorem exists_finsets_fixing_finset_constantExtension (e : T.Ext ι U J) (B' : Finset U.KK) : ∃ (B : Finset T.KK) (c : Finset k'), ∀ τ : RingAut U.KK,
    (∀ z ∈ B, τ (J z) = J z) → (∀ x ∈ c, τ (algebraMap k' U.KK x) = algebraMap k' U.KK x) → ∀ y ∈ B', τ y = y := by
  classical
  have one : ∀ y : U.KK, ∃ (B : Finset T.KK) (c : Finset k'), ∀ τ : RingAut U.KK,
      (∀ z ∈ B, τ (J z) = J z) → (∀ x ∈ c, τ (algebraMap k' U.KK x) = algebraMap k' U.KK x) → τ y = y := by
    intro y
    have hy : y ∈ adjoin k' (Set.range J) := e.gen ▸ mem_top
    induction hy using adjoin_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact ⟨{z}, ∅, fun τ h _ => h z (by simp)⟩
    | algebraMap x => exact ⟨∅, {x}, fun τ _ h => h x (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨B, c, h⟩ := hx
      obtain ⟨B2, c2, h2⟩ := hy
      refine ⟨B ∪ B2, c ∪ c2, fun τ s t => ?_⟩
      rw [map_add, h τ (fun z hz => s z (by simp [hz])) (fun z hz => t z (by simp [hz])),
        h2 τ (fun z hz => s z (by simp [hz])) (fun z hz => t z (by simp [hz]))]
    | inv x _ hx =>
      obtain ⟨B, c, h⟩ := hx
      exact ⟨B, c, fun τ s t => by rw [map_inv₀, h τ s t]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨B, c, h⟩ := hx
      obtain ⟨B2, c2, h2⟩ := hy
      refine ⟨B ∪ B2, c ∪ c2, fun τ s t => ?_⟩
      rw [map_mul, h τ (fun z hz => s z (by simp [hz])) (fun z hz => t z (by simp [hz])),
        h2 τ (fun z hz => s z (by simp [hz])) (fun z hz => t z (by simp [hz]))]
  choose fB fc h using one
  exact ⟨B'.biUnion fB, B'.biUnion fc, fun τ s t y hy => h y τ (fun z hz => s z (Finset.mem_biUnion.2 ⟨y, hy, hz⟩))
    (fun z hz => t z (Finset.mem_biUnion.2 ⟨y, hy, hz⟩))⟩

theorem exists_lift_constantExtension_of_lift (hG : LinearDisjointnessGluing k k' Q) (e : T.Ext ι U J) (σ0 : k ≃+* k) (σ : k' ≃+* k') (hs : ∀ c, ι (σ0 c) = σ (ι c))
    {τ : RingAut T.KK} {κ : MulAut Q} {B : Finset T.KK} (h : T.LiesOverWithActionFixing σ0 τ κ B) :
    ∃ τ' : RingAut U.KK, U.LiesOverWithActionFixing σ τ' κ ∅ ∧ ∀ z, τ' (J z) = J (τ z) := by
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := (hG ι T T U U J J e e).1 (τ : T.KK →+* T.KK) σ0 σ h.1 hs
  have hsurj : Function.Surjective t := fun y => mem_subfield_of_constants_of_tower e t.fieldRange
    (fun c => ⟨algebraMap k' U.KK (σ.symm c), by rw [t2, σ.apply_symm_apply]⟩)
    (fun z => ⟨J (τ.symm z), by rw [t1]; simp⟩) y
  refine ⟨RingEquiv.ofBijective t ⟨t.injective, hsurj⟩, ⟨t2, fun d y => ?_, by simp⟩, t1⟩
  refine mem_subfield_of_constants_of_tower e ((t.comp (U.af d : U.KK →+* U.KK)).eqLocusField ((U.af (κ d) : U.KK →+* U.KK).comp t)) (fun c => ?_) (fun z => ?_) y
  · show t (U.af d _) = U.af (κ d) (t _)
    rw [U.lin.1, t2, U.lin.1]
  · show t (U.af d _) = U.af (κ d) (t _)
    rw [← e.eqv, t1, t1, ← e.eqv]
    exact congrArg J (h.2.1 d z)
end

theorem towerLift_over_pow {F k Q : Type} [Field F] [Field k] [CharZero k] [IsAlgClosed k] [Algebra F k] [Group Q] [TopologicalSpace Q]
    {U : BranchedGaloisCover k Q} {σ : k ≃ₐ[F] k} {τ : RingAut U.KK} {κ : MulAut Q} {B : Finset U.KK} (h : U.LiesOverWithActionFixing σ τ κ B) (n : ℕ) :
    U.LiesOverWithActionFixing (σ ^ n : k ≃ₐ[F] k) (τ ^ n) (κ ^ n) B := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [pow_succ']
    refine ⟨fun c => ?_, fun d z => ?_, fun z hz => ?_⟩
    · rw [RingAut.mul_apply, ih.1, h.1]; rfl
    · rw [RingAut.mul_apply, ih.2.1, h.2.1]; rfl
    · rw [RingAut.mul_apply, ih.2.2 z hz, h.2.2 z hz]

theorem smallLift_constantExtension_of (hGLU : CurvesBelowTowersStatements.AllLinearDisjointnessGluing) (hGA : CurvesBelowTowersStatements.AllTowerGaloisCorrespondence) (hTWI : CurvesBelowTowersStatements.AllSolutionsMoveAlongTwist) : CurvesBelowTowersStatements.AllStabilityUnderConstantExtension := by
  classical
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ hS ι T T' U U' J J' R hF e e'
  have hG := hGLU k (Qb p) Q
  refine ⟨fun h B1 B1' => ?_, fun h B1 => ?_⟩
  · obtain ⟨B, c, hB⟩ := exists_finsets_fixing_finset_constantExtension e B1
    obtain ⟨B', c', hB'⟩ := exists_finsets_fixing_finset_constantExtension e' B1'
    obtain ⟨c0, h0⟩ := h B B'
    obtain ⟨c1, h1⟩ := exists_finset_fixes_imp_fixes_intermediateField (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))
    refine ⟨c ∪ c' ∪ c0.image ι ∪ c1, fun σ hσ => ?_⟩
    obtain ⟨σ0, hs⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv fun x =>
      h1 σ (fun y hy => hσ y (by simp [hy])) _ (subset_adjoin _ _ ⟨x, rfl⟩)
    obtain ⟨τ, τ', κ, o, o', r⟩ := h0 σ0 fun x hx => ι.injective ((hs x).trans (hσ _ (by
      simp only [Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hx)))))
    obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift hG e σ0.toRingEquiv σ.toRingEquiv hs o
    obtain ⟨t', ot', ht'⟩ := exists_lift_constantExtension_of_lift hG e' σ0.toRingEquiv σ.toRingEquiv hs o'
    refine ⟨t, t', κ, ⟨ot.1, ot.2.1, hB t (fun z hz => by rw [ht, o.2.2 z hz]) fun x hx => ?_⟩,
      ⟨ot'.1, ot'.2.1, hB' t' (fun z hz => by rw [ht', o'.2.2 z hz]) fun x hx => ?_⟩, ?_⟩
    · rw [ot.1]; exact congrArg _ (hσ x (by simp [hx]))
    · rw [ot'.1]; exact congrArg _ (hσ x (by simp [hx]))
    · rw [CurvesBelowTowersStatements.chi_eq p ι σ0.toRingEquiv σ.toRingEquiv hs]; exact r
  · obtain ⟨B, c, hB⟩ := exists_finsets_fixing_finset_constantExtension e B1
    obtain ⟨B0, h0⟩ := smallLift_acts_on_form_by_unit_near_one hS.2.2 T
    obtain ⟨σ, s0, τ, κ, hH, hs, o, hn⟩ := h (B ∪ B0)
    obtain ⟨σ0, rfl⟩ := (hTWI k Q T s0 τ κ _ o).1
    obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift hG e σ0 σ.toRingEquiv hs o
    obtain ⟨N, hN, hc⟩ := exists_pow_algEquiv_fixes_finset c σ
    obtain ⟨u, hu⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS.2.2 κ
    have hu1 := h0 σ0 τ κ ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩ u hu
    have hcont := (hGA k Q T).2.2.1 _ _ _ _ o
    have o2 : U.LiesOverWithActionFixing σ t κ (B.image J) := ⟨ot.1, ot.2.1, fun y hy => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [ht, o.2.2 z (by simp [hz])]⟩
    have o3 := towerLift_over_pow o2 N
    refine ⟨σ ^ N, _, t ^ N, κ ^ N, pow_mem hH N, fun _ => rfl, ⟨o3.1, o3.2.1,
      hB _ (fun z hz => o3.2.2 _ (Finset.mem_image_of_mem _ hz)) fun x hx => by rw [o3.1, hc x hx]⟩, fun h1 => hn ?_⟩
    have := torsion_padicInt_eq_one_of_toZMod_eq_one_of_pow_eq_one hS.1 N hN u hu1 (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS.2.2 (h2Action_pow hcont hu N) h1)
    rwa [this] at hu
end ProPGrothendieck
