import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.Part02

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {σ : MulAut Y.Q}
theorem forms_proportional_of_free_quotient (w2 : W2) {K : Subgroup Y.Q} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [TotallyDisconnectedSpace F] {π : O →* F} (Q : AbsoluteGrothendieck.UniformWeights.Quo O K π) (KO : K ≤ O)
    (fr : AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup F)) (c : Continuous σ) (e : IsOpenInvariant σ O) (eK : ∀ y, σ y ∈ K ↔ y ∈ K) (pp : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ σ = f) {S : List ℂ_[p]} (s0 : 0 ∉ S)
    (h : ∀ O' ≤ O, K ≤ O' → IsOpenInvariant σ O' → ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O' f → (∀ y ∈ K, f y = 0) → ∃ m : ℕ, (fun l => S.foldr (fun β f => lg σ f - β • f) l)^[m] f = 0)
    {g g' : Y.Q → ℤ_[p]} (h1 : IsZeroExtendedHom O g) (h2 : IsZeroExtendedHom O g') (k1 : ∀ y ∈ K, g y = 0) (k2 : ∀ y ∈ K, g' y = 0) {y z} (m : y ∈ O) (m' : z ∈ O) : g y * g' z = g z * g' y := by
  classical
  obtain ⟨cπ, sπ, kπ⟩ := Q
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen e.1).isCompact
  have : CompactSpace F := ⟨sπ.range_eq ▸ isCompact_range cπ⟩
  have : MeasureValuedCocycles.Pf F := {}
  have hq := cπ.isClosedMap.isQuotientMap cπ sπ
  let τ : MulAut O := ⟨σ.toEquiv.subtypeEquiv fun y => (e.2 y).symm, fun y z => Subtype.ext (map_mul σ _ _)⟩
  have key : ∀ τ : MulAut O, (∀ y, π y = 1 → π (τ y) = 1) → ∃ f : F →* F, ∀ y, f (π y) = π (τ y) := fun τ w =>
    ⟨π.liftOfSurjective sπ ⟨π.comp τ.toMonoidHom, w⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨f1, e1⟩ := key τ fun y o => (kπ _).2 ((eK y).2 ((kπ y).1 o))
  obtain ⟨f2, e2⟩ := key τ⁻¹ fun y o => (kπ _).2 ((eK _).1 (by rw [show σ (τ⁻¹ y).1 = y from σ.apply_symm_apply _]; exact (kπ y).1 o))
  let s := f1.toMulEquiv f2 (MonoidHom.ext (sπ.forall.2 fun y => by simp [e1, e2])) (MonoidHom.ext (sπ.forall.2 fun y => by simp [e1, e2]))
  have es : ∀ y, s (π y) = π (τ y) := e1
  have cs : Continuous s := hq.continuous_iff.2 ((cπ.comp ((c.comp continuous_subtype_val).subtype_mk _)).congr fun y => (es y).symm)
  have op : ∀ N : Subgroup F, IsOpen (N : Set F) → IsOpen ((N.comap π).map O.subtype : Set Y.Q) := fun N o => e.1.isOpenMap_subtype_val _ (o.preimage cπ)
  have ds : ∀ g : Y.Q → ℤ_[p], IsZeroExtendedHom O g → (∀ y ∈ K, g y = 0) → ∃ l, IsZeroExtendedHom (⊤ : Subgroup F) l ∧ ∀ y, l (π y) = g y := fun g h k => by
    choose ι hι using hq.surjective
    have : ∀ y : O, g (ι (π y)).1 = g y := fun y => by
      rw [← mul_inv_cancel_left y (ι (π y)), Subgroup.coe_mul, h.2.2 _ y.2 _ (Subtype.property _), k _ ((kπ (y⁻¹ * ι (π y))).1 (by simp [hι])), add_zero]
    exact ⟨fun v => g (ι v).1, ⟨hq.continuous_iff.2 ((h.1.comp continuous_subtype_val).congr fun y => (this y).symm), fun _ o => (o trivial).elim,
      hq.surjective.forall.2 fun y _ => hq.surjective.forall.2 fun z _ => by simp only [← map_mul, this]; exact h.2.2 _ y.2 _ z.2⟩, this⟩
  obtain ⟨l, l1, l2⟩ := ds g h1 k1
  obtain ⟨l', l3, l4⟩ := ds g' h2 k2
  rw [← l2 ⟨y, m⟩, ← l2 ⟨z, m'⟩, ← l4 ⟨y, m⟩, ← l4 ⟨z, m'⟩]
  have pw : ∀ (n : ℕ) (y : O), (s ^ n) (π y) = π ⟨(σ ^ n) y.1, ((e.pow n).2 _).2 y.2⟩ := fun n => by
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [pow_succ, MulAut.mul_apply, es, ih]; rfl
  obtain ⟨P, P1, P0⟩ : ∃ P : (F → ℂ_[p]) → Y.Q → ℂ_[p], (∀ f (y : O), P f y.1 = f (π y)) ∧ ∀ f, ∀ y ∉ O, P f y = 0 :=
    ⟨fun f y => if h : y ∈ O then f (π ⟨y, h⟩) else 0, fun f y => dif_pos y.2, fun f y n => dif_neg n⟩
  have Pl : ∀ f, lg σ (P f) = P (lg s f) := fun f => funext fun y => by
    by_cases hy : y ∈ O
    · rw [P1 _ ⟨y, hy⟩]
      unfold lg
      refine congrArg (limUnder atTop) (funext fun n => ?_)
      have a1 : P f y = f (π ⟨y, hy⟩) := P1 f ⟨y, hy⟩
      have a2 : P f ((σ ^ p ^ n) y) = f ((s ^ p ^ n) (π ⟨y, hy⟩)) := (P1 f ⟨_, ((e.pow _).2 _).2 hy⟩).trans (congrArg f (pw (p ^ n) ⟨y, hy⟩).symm)
      rw [a1, a2]
    · rw [P0 _ y hy]
      unfold lg
      exact (tendsto_const_nhds.congr fun n => by rw [P0 f y hy, P0 f _ fun o => hy (((e.pow _).2 y).1 o), sub_zero, mul_zero]).limUnder_eq
  have Pf : ∀ (S : List ℂ_[p]) f, S.foldr (fun β f => lg σ f - β • f) (P f) = P (S.foldr (fun β f => lg s f - β • f) f) := fun S => by
    induction S with
    | nil => intro f; rfl
    | cons β S ih =>
      intro f
      rw [List.foldr_cons, List.foldr_cons, ih, Pl]
      refine funext fun y => ?_
      by_cases hy : y ∈ O
      · simp only [Pi.sub_apply, Pi.smul_apply, P1 _ ⟨y, hy⟩]
      · simp only [Pi.sub_apply, Pi.smul_apply, P0 _ y hy, smul_zero, sub_zero]
  have Pi' : ∀ (n : ℕ) f, (fun l => S.foldr (fun β f => lg σ f - β • f) l)^[n] (P f) = P ((fun l => S.foldr (fun β f => lg s f - β • f) l)^[n] f) := fun n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih => intro f; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Pf, ih]
  refine w2 p F s S Y.odd (fun N o _ => ?_) fr ⟨cs, fun f hf => funext (sπ.forall.2 fun y => ?_)⟩ s0 (fun N cr l hl => ?_) l l' l1 l3 _ _
  · obtain ⟨j, w⟩ := Y.pro ⟨_, op N o⟩
    rw [← N.index_comap_of_surjective sπ]
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype _).symm.trans w))).imp fun _ => And.right
  · obtain ⟨L, hL, eL⟩ := exists_extension_of_additive_on_open e.1 (fun y : O => f (π y)) (hf.1.comp cπ) fun y z => (congrArg f (map_mul π y z)).trans (hf.2.2 _ trivial _ trivial)
    rw [Function.comp, es, ← eL, ← eL]
    exact congrFun (pp L hL) y.1
  have kN := Ke_of_Cr cr cs
  obtain ⟨O', hO⟩ : ∃ O', O' = (N.comap π).map O.subtype := ⟨_, rfl⟩
  have mO : ∀ y : O, y.1 ∈ O' ↔ π y ∈ N := fun y => hO ▸ Subgroup.mem_map_iff_mem O.subtype_injective
  have le : O' ≤ O := hO ▸ Subgroup.map_subtype_le _
  have eO : IsOpenInvariant σ O' := ⟨hO ▸ op N cr.1, fun y => (em (y ∈ O)).elim (fun o => (mO (τ ⟨y, o⟩)).trans (by rw [← es, kN.2, ← mO])) fun o => iff_of_false (fun w => o ((e.2 y).1 (le w))) fun w => o (le w)⟩
  have KO' : K ≤ O' := fun y o => (mO ⟨y, KO o⟩).2 ((kπ ⟨y, KO o⟩).2 o ▸ one_mem N)
  have hP : IsZeroExtendedHom O' (P l) := by
    obtain ⟨L, hL, eL⟩ := exists_extension_of_additive_on_open eO.1 (fun y : O' => l (π ⟨y, le y.2⟩)) (hl.1.comp (cπ.comp (continuous_subtype_val.subtype_mk _))) fun y z =>
      (congrArg l (map_mul π ⟨y, le y.2⟩ ⟨z, le z.2⟩)).trans (hl.2.2 _ ((mO ⟨y, _⟩).1 y.2) _ ((mO ⟨z, _⟩).1 z.2))
    rwa [show P l = L from funext fun y => (em (y ∈ O')).elim (fun o => (P1 l ⟨y, le o⟩).trans (eL ⟨y, o⟩).symm) fun o => ((em (y ∈ O)).elim (fun u => (P1 l ⟨y, u⟩).trans (hl.2.1 _ fun w => o ((mO ⟨y, u⟩).2 w))) (P0 l y)).trans (hL.2.1 y o).symm]
  obtain ⟨n, hn⟩ := h O' le KO' eO (P l) hP fun y o => (P1 l ⟨y, KO o⟩).trans ((congrArg l ((kπ ⟨y, KO o⟩).2 o)).trans (by simpa using hl.2.2 1 (one_mem _) 1 (one_mem _)))
  exact ⟨n, funext (sπ.forall.2 fun y => (P1 _ y).symm.trans (congrFun ((Pi' n l).symm.trans hn) y.1))⟩
end ProPGrothendieck.SO.A.B
