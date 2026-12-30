import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part04

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C Multiplicative QuotientGroup
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {x y : Y.Q} {O W : Subgroup Y.Q} {S T : Set Y.Q}
variable (I x y O S) in
def meM : ℚ_[p] := ∑ᶠ t ∈ (mk '' S : Set (Y.Q ⧸ O)), conjugateDensity I O x y t.out
variable (O S) in
def meS : Prop := IsOpenCharacteristicSubgroup O ∧ ∀ a b : Y.Q, (a : Y.Q ⧸ O) = b → a ∈ S → b ∈ S
theorem exists_char_level_saturates_clopen (c : IsClopen S) (o : IsOpen (W : Set Y.Q)) : ∃ N ≤ W, IsOpenCharacteristicSubgroup N ∧ ∀ O ≤ N, IsOpenCharacteristicSubgroup O → meS O S := by
  obtain ⟨V, v, e⟩ := IsTopologicalGroup.exist_mul_closure_nhds c
  obtain ⟨N, a, b⟩ := exists_Cr_subset_of_isOpen Y (isOpen_interior.inter o) ⟨mem_interior_iff_mem_nhds.2 v, W.one_mem⟩
  exact ⟨N, fun z m => (b m).2, a, fun O l d => ⟨d, fun s t k m => e ⟨s, m, _, interior_subset (b (l (QuotientGroup.eq.1 k))).1, by simp⟩⟩⟩
variable (h : IsIntersectionPairingFamily I) (cr : IsOpenCharacteristicSubgroup O)
include h cr
theorem conjugateDensity_out (g : Y.Q) : conjugateDensity I O x y (g : Y.Q ⧸ O).out = conjugateDensity I O x y g := by
  obtain ⟨o, e⟩ := mk_out_eq_mul O g
  simpa [e, mul_assoc] using conjugateDensity_invariant_of_hasMultiplier_one h cr x y g (q := 1) (k := 1) (by simpa using hasMultiplier_conj_one (Y := Y) 1) (by simp) rfl ((normal_of_Cr cr).conj_mem _ o.2 g)
theorem meM_image {φ : Y.Q → Y.Q} (e : ∀ a b, (φ a : Y.Q ⧸ O) = φ b ↔ (a : Y.Q ⧸ O) = b) (f : ∀ g, conjugateDensity I O x y (φ g) = conjugateDensity I O x y g) : meM I x y O (φ '' S) = meM I x y O S :=
  (finsum_mem_eq_of_bijOn (fun t => mk (φ t.out)) ⟨by rintro _ ⟨g, m, rfl⟩; exact ⟨_, ⟨g, m, rfl⟩, (e _ _).2 (out_eq' _).symm⟩, fun a _ b _ k => by simpa using (e _ _).1 k,
    by rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩; exact ⟨g, ⟨g, m, rfl⟩, (e _ _).2 (out_eq' _)⟩⟩ fun t _ => by rw [conjugateDensity_out h cr, f]).symm
theorem levelMass_rightCoset_mul_sq (o : IsOpen (W : Set Y.Q)) (le : O ≤ W) {g} {n : ℕ} (a : x ^ n ∈ W) (b : g * y ^ n * g⁻¹ ∈ W) : meM I x y O ((W : Set Y.Q) * {g}) * n ^ 2 = I W (x ^ n) (g * y ^ n * g⁻¹) := by
  have := normal_of_Cr cr
  have := @Fintype.ofFinite _ (AbsoluteGrothendieck.SurfaceGroupFreeCover.finite_quotient_subgroupOf_of_isOpen W O cr.1)
  rw [← conj_pow] at b ⊢
  rw [pairing_pow_eq_mul_sum_conjugateDensity h cr x y g o le a b, mul_comm, sq, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ, meM]
  refine congrArg _ (finsum_mem_eq_of_bijOn (fun q : W ⧸ O.subgroupOf W => (mk (q.out.1⁻¹ * g) : Y.Q ⧸ O)) ⟨fun q _ => Set.mem_image_of_mem _ (Set.mul_mem_mul (W.inv_mem q.out.2) (Set.mem_singleton g)), fun q _ r _ k => AbsoluteGrothendieck.SurfaceGroupFreeCover.on_q_eq (QuotientGroup.eq.1 (by simpa using k)), ?_⟩ fun q _ => (conjugateDensity_out h cr _).symm).symm
  rintro _ ⟨_, ⟨w, m, _, rfl, rfl⟩, rfl⟩
  exact ⟨mk ⟨w⁻¹, inv_mem m⟩, trivial, by simp [QuotientGroup.eq.2 (AbsoluteGrothendieck.SurfaceGroupFreeCover.on_out_mem (C := O) ⟨w⁻¹, inv_mem m⟩)]⟩
theorem levelMass_eq_of_le (le : O ≤ W) (s : meS W S) : meM I x y O S = meM I x y W S := by
  have := normal_of_Cr s.1
  have := O.quotient_finite_of_isOpen cr.1
  have := W.quotient_finite_of_isOpen s.1.1
  obtain ⟨i0, i1⟩ := index_ne_zero_and_pow_index_mem s.1
  have k : ∀ (t : Y.Q ⧸ W) (g : Y.Q), (g : Y.Q ⧸ O) ∈ mk '' ((W : Set Y.Q) * {t.out}) ↔ g = t := fun t g => ⟨by
    rintro ⟨_, ⟨w, m, _, rfl, rfl⟩, e⟩
    simp [← QuotientGroup.eq.2 (le (QuotientGroup.eq.1 e)), (eq_one_iff w).2 m], fun e => ⟨g, ⟨g * t.out⁻¹, (eq_one_iff _).1 (by simp [e]), _, rfl, by simp⟩, rfl⟩⟩
  rw [meM, show (mk '' S : Set (Y.Q ⧸ O)) = ⋃ t ∈ (mk '' S : Set (Y.Q ⧸ W)), mk '' ((W : Set Y.Q) * {t.out}) from Set.ext (mk_surjective.forall.2 fun g => by
    simp only [Set.mem_iUnion, k, exists_prop, exists_eq_right']; exact ⟨fun ⟨a, m, e⟩ => ⟨a, m, QuotientGroup.eq.2 (le (QuotientGroup.eq.1 e))⟩, fun ⟨a, m, e⟩ => ⟨g, s.2 a g e m, rfl⟩⟩),
    finsum_mem_biUnion (fun a _ b _ n => Set.disjoint_left.2 (mk_surjective.forall.2 fun g u v => n (((k _ _).1 u).symm.trans ((k _ _).1 v)))) (Set.toFinite _) fun _ _ => Set.toFinite _]
  exact finsum_mem_congr rfl fun t _ => eq_div_of_mul_eq (by positivity) ((levelMass_rightCoset_mul_sq h cr s.1.1 le (i1 x) ((normal_of_Cr s.1).conj_mem _ (i1 y) _)).trans (by rw [conj_pow]))
theorem conjugateDensity_zpow_mul_mul_zpow (i k : ℤ) (g) : conjugateDensity I O x y (x ^ i * g * y ^ k) = conjugateDensity I O x y g := by
  rw [← conjugateDensity_invariant_of_hasMultiplier_one h cr x y g (q := x ^ i) (k := 1) (by simpa using hasMultiplier_conj_one (Y := Y) 1) (by simp; group) rfl O.one_mem]
  exact congrArg (fun z => (I O _ (z ^ _) : ℚ_[p]) / _) (by simp; group)
theorem norm_levelMass_le_one (d : DoubleCosetsMeeting x y S = S) : ‖meM I x y O S‖ ≤ 1 := le_of_not_gt fun c => by
  have := normal_of_Cr cr
  have := @Fintype.ofFinite _ (O.quotient_finite_of_isOpen cr.1)
  let : MulAction (Multiplicative (ℤ × ℤ)) (Y.Q ⧸ O) := { smul a t := mk (x ^ a.toAdd.1) * t * mk (y ^ a.toAdd.2), one_smul t := show _ * _ = _ by simp
                                                          mul_smul a b t := show _ * _ = _ * (_ * _ * _) * _ by simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mk_zpow]; group }
  have m : ∀ (a : Multiplicative (ℤ × ℤ)), ∀ t ∈ (mk '' S : Set (Y.Q ⧸ O)), a • t ∈ mk '' S := by
    rintro a _ ⟨g, u, rfl⟩
    exact ⟨_, d.le ⟨_, ⟨_, Subgroup.le_topologicalClosure _ ⟨_, rfl⟩, g, u, rfl⟩, _, Subgroup.le_topologicalClosure _ ⟨_, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨t, -, e⟩ := exists_fiber_le_norm_index_stabilizer_mul (Γ := Multiplicative (ℤ × ℤ)) (fun _ : Y.Q ⧸ O => ()) (fun _ _ => rfl) ((mk '' S).indicator fun t => conjugateDensity I O x y t.out) (fun a => mk_surjective.forall.2 fun g =>
    if_congr ⟨fun u => inv_smul_smul a (mk g : Y.Q ⧸ O) ▸ m _ _ u, m a _⟩ ((conjugateDensity_out h cr (_ * g * _)).trans ((conjugateDensity_zpow_mul_mul_zpow h cr _ _ g).trans (conjugateDensity_out h cr g).symm)) rfl) () (one_pos.trans c) (by
      rw [show MulAction.stabilizer _ () = ⊤ from eq_top_iff.2 fun _ _ => rfl, meM, finsum_mem_def, finsum_eq_sum_of_fintype]; simp)
  obtain ⟨a, b⟩ := pow_relIndex_mem_and_eq_zpow_mul_of_central (MulAction.stabilizer _ t) (c := ofAdd ((1 : ℤ), (0 : ℤ))) (Subgroup.mem_center_iff.2 fun _ => mul_comm _ _)
  obtain ⟨i, τ, u, v⟩ := b _ (Subgroup.pow_index_mem _ (ofAdd (0, 1)))
  rw [← Subgroup.relIndex_mul_index (le_sup_right (a := .zpowers (ofAdd ((1 : ℤ), (0 : ℤ))))), norm_mul] at e
  refine (c.trans_le (e.trans (mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _)))).not_ge ?_
  rw [← norm_mul, Nat.cast_mul]
  rw [← inv_mul_eq_iff_eq_mul.2 v] at u
  refine v1_in h cr x y _ ((eq_one_iff _).1 (by simpa using show mk _ * t * mk _ = t from a)) ?_
  rw [conj_pow, ← mul_inv_cancel_left (x ^ i) (_ * _)]
  exact Subgroup.mul_mem_sup ⟨i, rfl⟩ ((eq_one_iff _).1 (by simpa [mul_assoc] using congrArg (· * t⁻¹) (show mk _ * t * mk _ = t from u)))
omit h cr
theorem intersectionMeasure_holds : IntersectionMeasureStatement := by
  intro p _ Y I x y h
  obtain ⟨μ, k⟩ : ∃ μ : Set Y.Q → ℚ_[p], ∀ O S, meS O S → μ S = meM I x y O S := ⟨fun S => meM I x y (Classical.epsilon (meS · S)) S, fun O S s => by
    have t := Classical.epsilon_spec (p := (meS · S)) ⟨O, s⟩
    obtain ⟨N, a, b⟩ := exists_Cr_subset_of_isOpen Y (t.1.1.inter s.1.1) ⟨one_mem _, one_mem _⟩
    exact (levelMass_eq_of_le h a (fun _ m => (b m).1) t).symm.trans (levelMass_eq_of_le h a (fun _ m => (b m).2) s)⟩
  have rx : ∀ S (φ : Y.Q ≃ Y.Q), IsClopen S → (∀ O, IsOpenCharacteristicSubgroup O → ∀ [O.Normal], (∀ a b, (φ a : Y.Q ⧸ O) = φ b ↔ (a : Y.Q ⧸ O) = b) ∧ ∀ g, conjugateDensity I O x y (φ g) = conjugateDensity I O x y g) → μ (φ '' S) = μ S := fun S φ c e => by
    obtain ⟨O, -, a, s⟩ := exists_char_level_saturates_clopen (W := ⊤) c isOpen_univ
    have := normal_of_Cr a
    rw [k O S (s O le_rfl a), k O (φ '' S) ⟨a, φ.surjective.forall₂.2 fun u v w m => ⟨v, (s O le_rfl a).2 u v (((e O a).1 u v).1 w) (φ.injective.mem_set_image.1 m), rfl⟩⟩, meM_image h a (e O a).1 (e O a).2]
  refine ⟨μ, fun S T a b d => ?_, fun W g n o a b => ?_, fun S c => ⟨(congrArg μ Set.singleton_mul).trans (rx S (.mulLeft x) c fun O a _ => ⟨by simp, fun g => by simpa using conjugateDensity_zpow_mul_mul_zpow h a 1 0 g⟩),
    (congrArg μ Set.mul_singleton).trans (rx S (.mulRight y) c fun O a _ => ⟨by simp, fun g => by simpa using conjugateDensity_zpow_mul_mul_zpow h a 0 1 g⟩), fun u v q => rx S u c fun O a _ => ⟨fun s t => ?_, fun g => ?_⟩, fun d => ?_⟩⟩
  · obtain ⟨N, -, n, s⟩ := exists_char_level_saturates_clopen (W := ⊤) a isOpen_univ
    obtain ⟨O, l, o, t⟩ := exists_char_level_saturates_clopen b n.1
    replace s := s O l o
    replace t := t O le_rfl o
    have := O.quotient_finite_of_isOpen o.1
    rw [k O S s, k O T t, k O (S ∪ T) ⟨o, fun u v w => Or.imp (s.2 u v w) (t.2 u v w)⟩, meM, Set.image_union]
    exact finsum_mem_union (Set.disjoint_left.2 fun _ ⟨u, m, e⟩ ⟨v, w, f⟩ => Set.disjoint_left.1 d (s.2 u v (e.trans f.symm) m) w) (Set.toFinite _) (Set.toFinite _)
  · obtain ⟨O, l, c, s⟩ := exists_char_level_saturates_clopen (S := (W : Set Y.Q) * {g}) (by rw [Set.mul_singleton, Set.image_mul_right]; exact IsClopen.preimage ⟨W.isClosed_of_isOpen o, o⟩ (continuous_mul_const _)) o
    rw [k O _ (s O le_rfl c), levelMass_rightCoset_mul_sq h c o l a b]
  · rw [QuotientGroup.eq, QuotientGroup.eq, ← (Ke_of_Cr a q.1.1).2 (s⁻¹ * t), map_mul, map_inv]; rfl
  · have e := (h O a.1).2.2.1 _ _ q.1 (Ke_of_Cr a q.1.1) (x ^ O.index) ((g * y * g⁻¹) ^ O.index)
    rw [map_pow, map_pow, map_mul, map_mul, map_inv, SurfaceGraphMultiplier.pairing_padicPow_both h a.1 q.2.1 (AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_conj (u g) q.2.2), ← mul_assoc, sq, Units.val_mul] at e
    exact congrArg (fun z : ℤ_[p] => (z : ℚ_[p]) / _) (mul_left_cancel₀ (v * v).ne_zero e)
  obtain ⟨O, -, a, s⟩ := exists_char_level_saturates_clopen (W := ⊤) c isOpen_univ
  exact k O S (s O le_rfl a) ▸ norm_levelMass_le_one h a d
end ProPGrothendieck.SO.FiniteOrbits₃
