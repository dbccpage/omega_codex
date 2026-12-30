import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowersOverCountableConstants

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
theorem th_fac {A B C : Type} [Field A] [Field B] [Field C] (f : A →+* C) (J : B →+* C) (h : ∀ z, f z ∈ Set.range J) :
    ∃ f0 : A →+* B, ∀ z, J (f0 z) = f z := by
  choose u hu using h
  refine ⟨⟨⟨⟨u, ?_⟩, fun x y => ?_⟩, ?_, fun x y => ?_⟩, hu⟩ <;> apply J.injective <;> simp [hu]

theorem th_res {B C : Type} [Field B] [Field C] (τ : RingAut C) (J : B →+* C) (h : ∀ z, τ z ∈ Set.range J ↔ z ∈ Set.range J) :
    ∃ τ1 : RingAut B, ∀ z, J (τ1 z) = τ (J z) := by
  obtain ⟨f, hf⟩ := th_fac ((τ : C →+* C).comp J) J fun z => (h _).2 ⟨z, rfl⟩
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, fun y => ?_⟩, hf⟩
  obtain ⟨x, hx⟩ := (h (τ.symm (J y))).1 ⟨y, (τ.apply_symm_apply _).symm⟩
  refine ⟨x, J.injective ?_⟩
  rw [hf]
  change τ (J x) = J y
  rw [hx, RingEquiv.apply_symm_apply]

variable (p : ℕ) [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem th_ext {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK} (e : T.Ext ι U J) {X : Type} [Field X]
    (f f' : U.KK →+* X) (h1 : ∀ z, f (J z) = f' (J z)) (h2 : ∀ c, f (algebraMap k' _ c) = f' (algebraMap k' _ c)) (y : U.KK) :
    f y = f' y := by
  have hy : y ∈ adjoin k' (Set.range J) := e.gen ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => obtain ⟨z, rfl⟩ := hx; exact h1 z
  | algebraMap c => exact h2 c
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem th_up (hg : LinearDisjointnessGluing k k' Q) {ι : k →+* k'} {T T1 : BranchedGaloisCover k Q} {U U1 : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK} {J1 : T1.KK →+* U1.KK}
    (e : T.Ext ι U J) (e1 : T1.Ext ι U1 J1) (τ : T1.KK →+* T.KK) (σ : k' ≃+* k')
    (h1 : ∀ c, τ (algebraMap k _ c) = algebraMap k _ c) (h2 : ∀ c, ι c = σ (ι c)) (h3 : ∀ d z, τ (T1.af d z) = T.af d (τ z)) :
    ∃ τ' : U1.KK →+* U.KK, (∀ z, τ' (J1 z) = J (τ z)) ∧ (∀ c, τ' (algebraMap k' _ c) = algebraMap k' _ (σ c)) ∧
      ∀ d z, τ' (U1.af d z) = U.af d (τ' z) := by
  obtain ⟨τ', ⟨h4, h5⟩, -⟩ := (hg ι T T1 U U1 J J1 e e1).1 τ (RingEquiv.refl k) σ h1 h2
  refine ⟨τ', h4, h5, fun d z => ?_⟩
  refine th_ext e1 (τ'.comp (U1.af d : U1.KK →+* U1.KK)) ((U.af d : U.KK →+* U.KK).comp τ') (fun z => ?_) (fun c => ?_) z
  · change τ' (U1.af d (J1 z)) = U.af d (τ' (J1 z))
    rw [← e1.eqv, h4, h4, h3, e.eqv]
  · change τ' (U1.af d (algebraMap k' _ c)) = U.af d (τ' (algebraMap k' _ c))
    rw [U1.lin.1, h5, U.lin.1]

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem th_down (hg : LinearDisjointnessGluing k k' Q) {ι : k →+* k'} {T T' : BranchedGaloisCover k Q} {U U' : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK} {J' : T'.KK →+* U'.KK}
    (e : T.Ext ι U J) (e' : T'.Ext ι U' J') (h : ∃! θ, U'.Mor U θ) :
    ∃ θ : T'.KK →+* T.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ c) ∧ ∀ d z, θ (T'.af d z) = T.af d (θ z) := by
  obtain ⟨θ, hθ, hu⟩ := h
  obtain ⟨θ0, h0⟩ := th_fac ((θ : U'.KK →+* U.KK).comp J') J fun z => by
    refine (hg ι T T U U J J e e).2.1 _ fun σ τ ho hJ => ?_
    have hσ : ∀ c, ι c = σ (ι c) := fun c => (algebraMap k' U.KK).injective (by rw [← ho.1, ← e.cst, hJ])
    obtain ⟨τ', h1, h2, h3⟩ := th_up hg e' e' (RingHom.id _) σ (fun _ => rfl) hσ (fun _ _ => rfl)
    let φ : U'.KK →ₐ[k'] U.KK := ⟨(τ.symm : U.KK →+* U.KK).comp ((θ : U'.KK →+* U.KK).comp τ'), fun c => by
      change τ.symm (θ (τ' (algebraMap k' _ c))) = _
      rw [h2, θ.commutes, ← ho.1, RingEquiv.symm_apply_apply]⟩
    have hφ : ∀ y, τ (φ y) = θ (τ' y) := fun y => τ.apply_symm_apply _
    have : φ = θ := hu φ fun d y => τ.injective (by
      rw [hφ, h3, hθ, ho.2.1, hφ]; rfl)
    change τ (θ (J' z)) = θ (J' z)
    rw [← this, hφ, h1, this]; rfl
  have h0' : ∀ z, J (θ0 z) = θ (J' z) := h0
  refine ⟨θ0, fun c => J.injective ?_, fun d z => J.injective ?_⟩
  · rw [h0', e'.cst, θ.commutes, e.cst]
  · rw [h0', e'.eqv, hθ, e.eqv, h0']

theorem th_loc (Z : PadicConstantsStatements) (hu : allEquivariantEmbeddingUnique) (hs : IsOddProPSurfaceGroup p a b) {U U' : BranchedGaloisCover (Qb p) Q} (hf : U'.IsFreeOnPlacesWithGenus g) (h : U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (Tr p)) :
    ∃! θ, U'.Mor U θ := by
  classical
  obtain ⟨B0, h0⟩ := (Z.auxiliary_statement_holds₄ p Q a b hs U' _ ⟨U', AlgHom.id _ _, hf, fun _ _ => rfl, rfl⟩).2
  have hχ : U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (fun u κ => ActsOnSecondHomologyBy p a b κ u) := fun B B' => by
    obtain ⟨c, hc⟩ := h B (B' ∪ B0)
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, τ', κ, h1, ⟨h2, h3, h4⟩, -⟩ := hc σ hσ
    exact ⟨τ, τ', κ, h1, ⟨h2, h3, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩,
      (h0 σ τ' κ ⟨h2, h3, fun z hz => h4 z (Finset.mem_union_right _ hz)⟩).2⟩
  obtain ⟨K1, hK⟩ := Z.loc p Q a b hs U (tower_stable_self_of_stable p h) (mvd_of_st_actsOnSecondHomology p a b (Z.ine p) hs hχ)
  obtain ⟨B1, h1⟩ := (Z.auxiliary_statement_holds₄ p Q a b hs U K1 hK).2
  obtain ⟨U1, θ1, hf1, hm, rfl⟩ := hK
  have hst : U'.SmallAutomorphismsLiftToTowers p U1 ℚ_[p] (Tr p) := fun B' B => by
    obtain ⟨c, hc⟩ := h (B1 ∪ B.image θ1) B'
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, τ', κ, ⟨h2, h3, h4⟩, h5, -⟩ := hc σ hσ
    obtain ⟨τ1, h6⟩ := th_res τ (θ1 : U1.KK →+* U.KK)
      (h1 σ τ κ ⟨h2, h3, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩).1
    have h7 : ∀ z, θ1 (τ1 z) = τ (θ1 z) := h6
    have hi : Function.Injective θ1 := (θ1 : U1.KK →+* U.KK).injective
    refine ⟨τ', τ1, κ, h5, ⟨fun x => hi ?_, fun d z => hi ?_, fun z hz => hi ?_⟩, trivial⟩
    · rw [h7, θ1.commutes, θ1.commutes, h2]
    · rw [h7, hm, hm, h3, h7]
    · rw [h7, h4 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))]
  obtain ⟨θ, hθ, -⟩ := Z.iso p Q a b hs U' U1 hf hf1 hst
  have hm' : U'.Mor U (θ1.comp θ) := fun d z => by
    change θ1 (θ (U'.af d z)) = U.af d (θ1 (θ z))
    rw [hθ, hm]
  refine ⟨θ1.comp θ, hm', fun φ hφ => ?_⟩
  refine hu p (Qb p) Q a b Q hs ⟨RingHom.id _⟩ U' U ⊤ (Subgroup.subtype ⊤) φ _ hf isOpen_univ ?_ fun v z => ⟨hφ _ _, hm' _ _⟩
  rw [Subgroup.range_subtype]
  exact isOpen_univ

theorem th_of (F : InF) (Z : PadicConstantsStatements) (H : ConstantDescentStatements) (hu : allEquivariantEmbeddingUnique) : allCurveGroupTowerProperty := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ hs hK T T' hf h
  obtain ⟨k0, _, _, _, ι, ι0, T0, T0', U, U', J, J', I, I', e, e', f, f', hU⟩ := exists_countable_constants_descent_to_padic p a b F H hs hK h
  have hf0 := ((F.gluing₂ k0 k Q ι T0' T0' T' T' J' J' e' e').2.2.2.2 g).2 hf
  have hfU := ((F.gluing₂ k0 (Qb p) Q ι0 T0' T0' U' U' I' I' f' f').2.2.2.2 g).1 hf0
  obtain ⟨θ0, h1, h2⟩ := th_down (F.gluing₂ k0 (Qb p) Q) f f' (th_loc p a b Z hu hs hfU hU)
  obtain ⟨θ, -, h3, h4⟩ := th_up (F.gluing₂ k0 k Q) e e' θ0 (RingEquiv.refl k) h1 (fun _ => rfl) h2
  exact ⟨⟨θ, h3⟩, h4⟩
end ProPGrothendieck
