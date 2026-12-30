import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem s3_pow_ne (k : ℕ) : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem s3_neZero (k : ℕ) : NeZero (p ^ k) := ⟨s3_pow_ne p k⟩

attribute [local instance] s3_neZero

section Down
variable {h n N : ℕ}

def levelProjection (hn : n ≤ N) : levelQuotientGroup₂ p h N →+ levelQuotientGroup₂ p h n where
  toFun q i := ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (q i)
  map_zero' := by ext i; simp
  map_add' q q' := by
    ext i
    exact map_add (ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))) (q i) (q' i)

theorem levelReduction_apply (hn : n ≤ N) (q : levelQuotientGroup₂ p h N) (i : Fin h) :
    levelProjection p hn q i = ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n)) (q i) := rfl

theorem levelReduction_surjective (hn : n ≤ N) : Function.Surjective (levelProjection p (h := h) hn) := fun q =>
  ⟨fun i => (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))) (q i)).choose,
    by
      ext i
      exact (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))) (q i)).choose_spec⟩

theorem levelReduction_bar {F : Type} (π : Fin h → F → ℤ_[p]) (hn : n ≤ N) (x : F) :
    levelProjection p hn (levelClass₂ p π N x) = levelClass₂ p π n x := by
  funext i
  show ZMod.cast (PadicInt.toZModPow N (π i x)) = PadicInt.toZModPow n (π i x)
  exact PadicInt.cast_toZModPow n N hn _

def groupRingPushforward (hn : n ≤ N) : levelGroupRing p h N →+* levelGroupRing p h n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (levelProjection p hn)

theorem s3_push_coeff (hn : n ≤ N) (t : levelGroupRing p h N) :
    (groupRingPushforward p hn t).coeff = Finsupp.mapDomain (levelProjection p hn) t.coeff := rfl

theorem s3_push_of (hn : n ≤ N) (q : levelQuotientGroup₂ p h N) :
    groupRingPushforward p hn (groupRingOf p q) = groupRingOf p (levelProjection p hn q) := by
  simp [groupRingPushforward, groupRingOf]

theorem s3_aug_push (hn : n ≤ N) (t : levelGroupRing p h N) :
    groupRingAug p (groupRingPushforward p hn t) = groupRingAug p t := by
  unfold groupRingAug
  rw [s3_push_coeff]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem s3_push_sig (hn : n ≤ N) (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n)
    (A' : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (hA : ∀ q, A (levelProjection p hn q) = levelProjection p hn (A' q))
    (t : levelGroupRing p h N) : groupRingPushforward p hn (groupRingTwist₂ p A' t) = groupRingTwist₂ p A (groupRingPushforward p hn t) := by
  apply AddMonoidAlgebra.coeff_injective
  rw [s3_push_coeff]
  simp only [groupRingTwist₂, AddMonoidAlgebra.coeff_ofCoeff, s3_push_coeff]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext q
  exact (hA q).symm

def groupRingPullback (hn : n ≤ N) : levelGroupRing p h n →+ levelGroupRing p h N where
  toFun s := AddMonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm (fun q => s.coeff (levelProjection p hn q)))
  map_zero' := by
    apply AddMonoidAlgebra.coeff_injective
    ext q
    simp
  map_add' s s' := by
    apply AddMonoidAlgebra.coeff_injective
    ext q
    simp [AddMonoidAlgebra.coeff_add]

theorem s3_pull_coeff (hn : n ≤ N) (s : levelGroupRing p h n) (q : levelQuotientGroup₂ p h N) :
    (groupRingPullback p hn s).coeff q = s.coeff (levelProjection p hn q) := by
  simp [groupRingPullback]

theorem s3_pull_inj (hn : n ≤ N) : Function.Injective (groupRingPullback p (h := h) hn) := by
  intro s s' hs
  apply AddMonoidAlgebra.coeff_injective
  ext q'
  obtain ⟨q, rfl⟩ := levelReduction_surjective p hn q'
  have := congrArg (fun t => t.coeff q) hs
  simpa [s3_pull_coeff] using this

theorem s3_pull_mul (hn : n ≤ N) (t : levelGroupRing p h N) (s : levelGroupRing p h n) :
    groupRingPullback p hn (groupRingPushforward p hn t * s) = t * groupRingPullback p hn s := by
  induction t using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_mul]
  | single m a =>
    apply AddMonoidAlgebra.coeff_injective
    ext q
    simp [s3_pull_coeff, groupRingPushforward, AddMonoidAlgebra.coeff_single_mul_apply, map_add, map_neg]

theorem levelCrossedHom_pull {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}
    {π : Fin h → F → ℤ_[p]} (hn : n ≤ N) {c : F → levelGroupRing p h n} (hc : isContinuousCrossedHom p V π n c) :
    isContinuousCrossedHom p V π N (fun x => groupRingPullback p hn (c x)) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · simpa [s3_pull_coeff] using hc.1 (levelProjection p hn q)
  · show groupRingPullback p hn (c (x * y)) = groupRingPullback p hn (c x) + _ * groupRingPullback p hn (c y)
    rw [hc.2 x hx y hy, map_add, ← levelReduction_bar p π hn x, ← s3_push_of, s3_pull_mul]

theorem s3_push_rho {F : Type} [Group F] {V : Subgroup F} (π : Fin h → F → ℤ_[p])
    {g : ℕ} (a b : Fin g → V) (hn : n ≤ N) (i : Fin (g + g)) :
    groupRingPushforward p hn (surfaceRelatorRow p π N a b i) = surfaceRelatorRow p π n a b i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [surfaceRelatorRow, surfaceRelatorRow, Fin.append_left, Fin.append_left]
    simp [map_sub, s3_push_of, levelReduction_bar]
  · rw [surfaceRelatorRow, surfaceRelatorRow, Fin.append_right, Fin.append_right]
    simp [map_sub, s3_push_of, levelReduction_bar]

theorem levelReduction_comm_of_bar {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}
    {π : Fin h → F → ℤ_[p]} (hc : isAbelianizationCoords p V h π) (T : F → F) (hn : n ≤ N)
    (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (A' : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N)
    (hA : ∀ y ∈ V, A (levelClass₂ p π n y) = levelClass₂ p π n (T y))
    (hA' : ∀ y ∈ V, A' (levelClass₂ p π N y) = levelClass₂ p π N (T y)) :
    ∀ q, A (levelProjection p hn q) = levelProjection p hn (A' q) := by
  intro q
  obtain ⟨y, hy, hyq⟩ := hc.2.1 (fun i => (ZMod.ringHom_surjective (PadicInt.toZModPow N) (q i)).choose)
  have hq : levelClass₂ p π N y = q := by
    funext i
    rw [levelClass₂, hyq i]
    exact (ZMod.ringHom_surjective (PadicInt.toZModPow N) (q i)).choose_spec
  rw [← hq, levelReduction_bar, hA y hy, hA' y hy, levelReduction_bar]

theorem s3_down {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
    {π : Fin h → F → ℤ_[p]} (hc : isAbelianizationCoords p V h π) {g : ℕ} (a b : Fin g → V) (T : F → F)
    (hTV : ∀ x ∈ V, T x ∈ V) {n N : ℕ} (hnN : n ≤ N)
    (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (A' : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N)
    (hA : ∀ y ∈ V, A (levelClass₂ p π n y) = levelClass₂ p π n (T y))
    (hA' : ∀ y ∈ V, A' (levelClass₂ p π N y) = levelClass₂ p π N (T y))
    (U' : Fin (g + g) → Fin (g + g) → levelGroupRing p h N)
    (hU' : ∀ c, isContinuousCrossedHom p V π N c → ∀ i,
      c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U' i) (crossedHomCoords p (surfaceGenerators a b) c))
    (y' : levelGroupRing p h N)
    (hy' : ∀ j, ∑ i, groupRingTwist₂ p A' (surfaceRelatorRow p π N a b i) * U' i j = y' * surfaceRelatorRow p π N a b j) :
    ∃ (U : Fin (g + g) → Fin (g + g) → levelGroupRing p h n) (y : levelGroupRing p h n),
      (∀ c, isContinuousCrossedHom p V π n c → ∀ i,
        c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c)) ∧
      (∀ j, ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π n a b i) * U i j = y * surfaceRelatorRow p π n a b j) ∧
      groupRingAug p y = groupRingAug p y' := by
  have _ := hTV
  refine ⟨fun i j => groupRingPushforward p hnN (U' i j), groupRingPushforward p hnN y', ?_, ?_,
    s3_aug_push p hnN y'⟩
  · intro c hcr i
    apply s3_pull_inj p hnN
    rw [hU' (fun x => groupRingPullback p hnN (c x)) (levelCrossedHom_pull p hnN hcr) i]
    simp only [groupRingDot₂, crossedHomCoords, map_sum, s3_pull_mul]
  · intro j
    have hcomp := levelReduction_comm_of_bar p hc T hnN A A' hA hA'
    have := congrArg (groupRingPushforward p hnN) (hy' j)
    simpa [map_sum, map_mul, s3_push_sig p hnN A A' hcomp, s3_push_rho] using this

end Down
end
end AbsoluteGrothendieck.SecondMomentModules.Mod
