import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.ApproximatePowers
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem isApproxPthPower_of_mem_tower_atEveryPrime {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) (ku : KummerTowerGroupAtEveryPrime) (hp : 2 ≤ p) {w} (hw : c.LiesOverEnd w) (F : IntermediateField ℚ_[p] X.Ω) (hF : F = adjoin ℚ_[p] (Set.range c.τ ∪ X.ConstantField₃)) :
    ∀ f ∈ F, isApproxPthPower₂ w p F.toSubfield f := by
  have pp := (Fact.out : p.Prime)
  have hc : ∀ a, X.c a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have ht : ∀ a, c.τ a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inl ⟨a, rfl⟩)
  have g1 : ∀ a, isApproxPthPower₂ w p F.toSubfield (X.c a) := fun a => by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a pp.pos
    exact ⟨⟨_, hw.1 _⟩, X.c b, hc b, by simp⟩
  have g2 : ∀ m a, isApproxPthPower₂ w p F.toSubfield (c.τ m + X.c a) := fun m a => by
    obtain ⟨c', h1, -, -, -, -, h2⟩ := (ku p X hp c).2.2.2 m
    obtain ⟨-, b, -, -, h⟩ : c'.LiesOverEnd w := h2 ▸ hw
    rw [h1, zero_add] at h
    have h0 : w (c.τ m) = ‖b‖₊ := by simpa using h 0
    have ha : w (c.τ m + X.c a) = max ‖b‖₊ ‖a‖₊ := by simpa using h (-a)
    obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a pp.pos
    refine ⟨by rw [ha]; exact (max_choice _ _).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩, c.τ (m + 1) + X.c α, add_mem (ht _) (hc _), ?_⟩
    have := frobenius_valuation_add_pow_sub_pow_sub_pow_le w p (c.τ (m + 1)) (X.c α)
    rw [sub_sub, w.map_sub_swap, c.rt, ← map_pow, (pow_left_mono p).map_max] at this
    simp only [← map_pow, c.rt] at this
    rwa [h0, hw.1, ← map_natCast X.c, hw.1, ← ha] at this
  have g3 : ∀ m (r : (Qb p)[X]), isApproxPthPower₂ w p F.toSubfield (aeval (c.τ m) r) := fun m r => by
    refine Submonoid.closure_induction (motive := fun r _ => isApproxPthPower₂ w p F.toSubfield (aeval (c.τ m) r)) ?_ ?_ ?_ (IsAlgClosed.splits r)
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · rw [aeval_C]; exact g1 a
      · rw [map_add, aeval_C, aeval_X]; exact g2 m a
    · simpa using g1 1
    · intro x y _ _ h k; rw [map_mul]; exact isApproxPthPower_mul₂ h k
  have mono : Monotone fun m => (Qb p)⟮c.τ m⟯ := monotone_nat_of_le_succ fun m =>
    adjoin_simple_le_iff.2 (c.rt m ▸ pow_mem (mem_adjoin_simple_self _ _) _)
  intro f hf
  rw [hF, ← mem_adjoin_Qb_iff_mem_adjoin_union_Cs] at hf
  obtain ⟨m, hm⟩ : ∃ m, f ∈ (Qb p)⟮c.τ m⟯ := by
    induction hf using adjoin_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨m, mem_adjoin_simple_self _ _⟩
    | algebraMap x => exact ⟨0, IntermediateField.algebraMap_mem _ _⟩
    | add x y _ _ h k => obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k; exact ⟨max m n, add_mem (mono (le_max_left _ _) h) (mono (le_max_right _ _) k)⟩
    | inv x _ h => exact h.imp fun _ => inv_mem
    | mul x y _ _ h k => obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k; exact ⟨max m n, mul_mem (mono (le_max_left _ _) h) (mono (le_max_right _ _) k)⟩
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hm
  rw [div_eq_mul_inv]; exact isApproxPthPower_mul₂ (g3 m r) (isApproxPthPower_inv (g3 m s))

theorem geometricTowerGroupStatement_of_kummerTowerGroup_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime → GAa → GeometricTowerGroupStatementAtEveryPrime := by
  intro ev ku _ _ gaa p _ X hp c w hw I S M hI hS hM
  have := charZero_ambientField (X := X)
  obtain ⟨F, hF⟩ : ∃ F, F = adjoin ℚ_[p] (Set.range c.τ ∪ X.ConstantField₃) := ⟨_, rfl⟩
  have hc : ∀ a, X.c a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have ht : c.τ 0 ∈ F := hF ▸ subset_adjoin _ _ (.inl ⟨0, rfl⟩)
  have hg : X.PointwiseFixingSubgroup F = c.GeometricTowerGroup := hF ▸ Fx_adjoin_eq _
  have le : c.GeometricTowerGroup ≤ c.G := (tower_Hg_le_H c).trans (tower_H_le_G c)
  have := finiteDimensional_adjoin_of_finite_atEveryPrime ev hp c.tr ht hS.1
  have := isGalois_adjoin_of_Fx_stable_atEveryPrime ev hp c.tr ht fun s hs => hS.2 s (le (hg ▸ hs))
  obtain ⟨n, a, b, hab, h⟩ := exists_inertia_separating_sum (p := p) (F := F) (N := adjoin F S) gaa (w.comap (adjoin F S).val.toRingHom)
    ((algebraMap F _).comp (X.c.codRestrict F hc)) (fun a => ⟨_, rfl⟩) hw.1 (fun f => by
      obtain ⟨h, y, hy, e⟩ := isApproxPthPower_of_mem_tower_atEveryPrime c ku hp hw F hF f f.2
      exact ⟨h, _, ⟨⟨y, hy⟩, rfl⟩, e⟩) hM
  have IF : ∀ s ∈ I, s ∈ X.PointwiseFixingSubgroup F := fun s hs => hg ▸ ((hI s).1 hs).1
  have := finiteIndex_Fx_subgroupOf_atEveryPrime ev hp c.tr (J := I) (fun s hs => le ((hI s).1 hs).1) hS.1
  have fx : ∀ s ∈ I, s ∈ X.PointwiseFixingSubgroup S ↔ ∀ y : adjoin F S, s y = y := fun s hs => by
    rw [mem_pointwiseFixer_iff]
    exact (mem_fixingSubgroup_adjoin_iff S ((galEquivFixingSubgroup F).symm ⟨s, IF s hs⟩)).symm
  have e := eq_sum_mul_trc_of_dual_pair (H := I) (N := X.PointwiseFixingSubgroup S) (x := (1 : X.Ω)) (a := fun i => (b i : X.Ω)) (b := fun i => (a i : X.Ω)) (fun s hs => by
    let t := ((galEquivFixingSubgroup F).symm ⟨s, IF s hs⟩).restrictNormal (adjoin F S)
    have e : ∀ y, (t y : X.Ω) = s y := fun y => AlgEquiv.restrictNormal_commutes _ _ y
    have e1 : s ∈ X.PointwiseFixingSubgroup S ↔ t = 1 := by
      rw [fx s hs, AlgEquiv.ext_iff]
      exact forall_congr' fun y => by rw [← e, Subtype.ext_iff]; rfl
    have e2 : ∑ i, (a i : X.Ω) * s • (b i : X.Ω) = (adjoin F S).val (∑ i, a i * t (b i)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; exact congrArg _ (e _).symm
    obtain ⟨u, v⟩ := h t fun y hy => by
      have := ((hI s).1 hs).2 y hy
      rw [← e] at this; exact this
    rw [e2, e1]
    exact ⟨fun m => by rw [u m, map_one], fun m => by rw [v m, map_zero]⟩) fun s _ => smul_one s
  simp only [mul_one] at e
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ w (a i * trc I (X.PointwiseFixingSubgroup S) (b i : X.Ω)) := by
    by_contra! hh
    have := w.map_sum_lt one_ne_zero (s := Finset.univ) fun i _ => hh i
    rw [← e, map_one] at this
    exact lt_irrefl _ this
  have fb : ∀ s ∈ I ⊓ X.PointwiseFixingSubgroup S, s • (b i : X.Ω) = b i := fun s hs => (fx s hs.1).1 hs.2 _
  generalize hy : trc I (X.PointwiseFixingSubgroup S) (b i : X.Ω) = y at hi
  have y0 : y ≠ 0 := by rintro rfl; simp at hi
  have fy : ∀ s ∈ I, s • y⁻¹ = y⁻¹ := fun s hs => by rw [smul_inv'', ← hy, smul_trc_eq_of_mem fb hs]
  refine ⟨y⁻¹ * b i, ⟨fun s hs => by rw [smul_mul', fy s hs.1, fb s hs], ?_⟩, ?_⟩
  · exact (trc_mul_left_of_fixed fy).trans (by rw [hy, inv_mul_cancel₀ y0])
  · rw [map_mul] at hi ⊢
    rw [map_inv₀]
    refine (mul_le_of_le_one_right zero_le (hab i).2).trans (le_trans ?_ (hab i).1)
    exact (inv_le_iff_one_le_mul₀ (w.pos_iff.2 y0)).2 hi

end ProPGrothendieck.SenTheoryCharts
