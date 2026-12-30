import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LogarithmSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology LieAlgebra
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem a0_s3 (lG : LogarithmsOnPolynomialFunctions) : ForAllFrattiniTrivialCompactGroups fun p _ _ _ _ _ G => ∀ O' (θ η : G →₀ ℂ_[p]) e f, e = θ.mapDomain (↑) → f = η.mapDomain (↑) → IsOpenCharacteristicSubgroup O' →
    (∀ φ, IsZeroExtendedHom O' φ → br (br (lw e) (lw f)) (lw e) φ = 2 • lw e φ ∧ br (br (lw e) (lw f)) (lw f) φ = -(2 • lw f φ)) → S3 (HomologyTrivialStabilizer p G O') e f := by
  intro p _ Q _ _ _ _ _ _ g a b G0 p2 pp sf i0 c0 E _ _ _ _ κ cκ sm O' θ η e f he hf cr tr T t
  specialize lG p Q g a b G0 p2 pp sf i0 c0 E κ cκ sm
  have bs : ∀ U : Subgroup Q, IsOpen (U : Set Q) → a0B p U := fun U u => let ⟨_, _, _, v⟩ := IR.universalStatement_holds p Q g a b G0 p2 pp sf i0 c0 U u; homologyCoordinates_condition_of_proP pp v
  obtain ⟨S, s1, s3⟩ := a0_fin (bs O' cr.1)
  have q : ∀ T : Finset (Q → ℂ_[p]), (∀ φ ∈ T, IsPolynomialAlongLayer φ) → ∀ φ ∈ S ∪ T, IsPolynomialAlongLayer φ := fun T t φ m => (Finset.mem_union.1 m).elim (fun m => polynomial_of_homomorphism cr le_rfl (s1 φ m)) (t φ)
  have sp : ∀ (T : Finset _) (W : Submodule ℂ_[p] (Q → ℂ_[p])), (∀ φ ∈ S ∪ T, φ ∈ W) → ∀ φ, IsZeroExtendedHom O' φ → φ ∈ W := fun T W w φ m => Submodule.span_le.2 (fun φ m => w φ (Finset.mem_union_left _ m)) (s3 φ m)
  obtain ⟨W', σ', L', w', _, -, h', c', z⟩ := lG _ (q T t)
  have lw' := finsupp_sum_smul_log_eq_logCombination fun k φ => (h' k φ).2.1
  have k : ∀ X ∈ logarithmSpanLieSubalgebra c', (∀ φ (u : IsZeroExtendedHom O' φ), (X ⟨φ, sp _ _ w' φ u⟩).1 = 0) → ∃ a : κ.range →₀ ℂ_[p], (∀ k ∈ a.support, k.1 ∈ HomologyTrivialStabilizer p κ.range O') ∧ ∀ φ, (X φ).1 = lw (a.mapDomain (↑)) φ.1 := fun X u v => by
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u
    obtain ⟨b, b1, b2⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (z O' a cr.1 fun φ u => by simpa [Finsupp.sum, (h' _ _).2.1] using v φ u)
    exact ⟨b, fun k m => b1 m, fun φ => by rw [← b2]; exact lw' b φ⟩
  have n : ∀ θ : κ.range →₀ ℂ_[p], ∃ X ∈ logarithmSpanLieSubalgebra c', ∀ φ, (X φ).1 = lw (θ.mapDomain (↑)) φ.1 := fun θ => ⟨_, Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨θ, rfl⟩, lw' θ⟩
  obtain ⟨X, u, hX⟩ := n θ
  obtain ⟨Y, v, hY⟩ := n η
  rw [← he] at hX
  rw [← hf] at hY
  have b1 := lie_apply_coe_eq_bracket (lie_apply_coe_eq_bracket hX hY) hX
  have b2 := lie_apply_coe_eq_bracket (lie_apply_coe_eq_bracket hX hY) hY
  obtain ⟨a, a1, a2⟩ := k _ (sub_mem ((logarithmSpanLieSubalgebra c').lie_mem ((logarithmSpanLieSubalgebra c').lie_mem u v) u) (nsmul_mem u 2)) fun φ y => by
    rw [LinearMap.sub_apply, Submodule.coe_sub, b1, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hX, sub_eq_zero]
    exact (tr φ y).1
  obtain ⟨b, b3, b4⟩ := k _ (add_mem ((logarithmSpanLieSubalgebra c').lie_mem ((logarithmSpanLieSubalgebra c').lie_mem u v) v) (nsmul_mem v 2)) fun φ y => by
    rw [LinearMap.add_apply, Submodule.coe_add, b2, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hY, add_eq_zero_iff_eq_neg]
    exact (tr φ y).2
  refine ⟨_, _, mem_of_mem_support_mapDomain_union a b a1 b3, fun φ y => ?_⟩
  lift φ to W' using w' φ (Finset.mem_union_right _ y)
  rw [← a2, ← b4, ← b1, ← b2, ← hX, ← hY]
  generalize ⁅⁅X, Y⁆, X⁆ = Z
  generalize ⁅⁅X, Y⁆, Y⁆ = Z'
  exact ⟨(add_sub_cancel _ _).symm, (neg_add_cancel_comm_assoc _ _).symm⟩
theorem a0_end (ii : IndexIsInteger) (lf : LF) (lE : IndexInvariantUnderTwist) : ForAllGroupRingPairs fun p _ Q _ _ _ G e f O => ∀ O' (B : Set O) s (l' : Fin s → Q → ℂ_[p]) x (j : ℕ), IsOpenCharacteristicSubgroup O' → O' ≤ O → (∀ k ∈ G, ∀ y ∈ O, k y ∈ O) →
    (∀ ψ ∈ FiniteOrderCharacters₂ p O, (∀ b ∈ B, ψ b = 1) → IsUnipotentOnCocycles ⁅HomologyTrivialStabilizer p G O', HomologyTrivialStabilizer p G O'⁆ ψ) → (∀ i, IsZeroExtendedHom O (l' i) ∧ lw e (l' i) = 0 ∧ lw f (l' i) = 0) → (∀ y : O, y ∈ B ↔ ∀ i, l' i y = 0) → S3 (HomologyTrivialStabilizer p G O') e f → IsZeroExtendedHom O x →
    B ⊆ {y : O | x y = 0} → lw e x = 0 → br (lw e) (lw f) x = j • x → x ≠ 0 → j ≠ 0 → False := by
  intro p _ Q _ _ _ _ _ _ g a b G0 p2 pp sf i0 c0 E _ _ _ _ κ cκ sm e' f' O su o O' B s l' x j cr le st un hl' hB s3 ho d ex hx x0 j0
  have bs : ∀ U : Subgroup Q, IsOpen (U : Set Q) → a0B p U := fun U u => let ⟨_, _, _, v⟩ := IR.universalStatement_holds p Q g a b G0 p2 pp sf i0 c0 U u; homologyCoordinates_condition_of_proP pp v
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have J := fun {T} (t : ForAllTriangularTriples T) (D : Set O) ζ z x (d : B ⊆ D) (sa : ∀ y ∉ D, ∃ u : Q → ℂ_[p], IsZeroExtendedHom O u ∧ u y ≠ 0 ∧ ∀ b ∈ D, u b = 0) (z1 : ∀ b ∈ B, ζ b = 1) =>
    t p Q g a b G0 p2 pp sf i0 c0 E κ cκ sm e' f' O su o _ inf_le_left D ζ z x ⟨_, le_rfl, by simp, a0_no cr (by rintro _ ⟨g, rfl⟩; exact (sm g).1)⟩ s3 (fun y n => by
      obtain ⟨u, u1, u2, u3⟩ := sa y n
      obtain ⟨m, a, b, c⟩ := a0_int (bs O o) u1 {y} (by simpa)
      exact ⟨m, a, b y (by simp), fun b n => c b (u3 b n)⟩) fun ψ u v => by
      have w : ∀ b ∈ B, ψ b = 1 := fun b n => (v b (d n)).trans (z1 b n)
      refine ⟨fun k n y => ⟨⟨_, st k n.1 _ y.2⟩, rfl, ?_⟩, un ψ u w⟩
      rw [← mul_inv_cancel_left y ⟨_, _⟩, map_mul, w (y⁻¹ * _) ((hB _).2 fun i => ?_), mul_one]
      have := map_mul (multiplicativeHomOfAdditive (hl' i).1) y⁻¹ ⟨_, st k n.1 _ y.2⟩
      rw [map_inv, show multiplicativeHomOfAdditive (hl' i).1 ⟨_, _⟩ = multiplicativeHomOfAdditive (hl' i).1 y from a0_fix cr.1 le (hl' i).1 n y.2 (st k n.1 _ y.2), inv_mul_cancel] at this
      exact this
  have c1 : (1 : O →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p O := IsLocallyConstant.const 1
  have sa : ∀ y ∉ {y : O | x y = 0}, ∃ u : Q → ℂ_[p], IsZeroExtendedHom O u ∧ u y ≠ 0 ∧ ∀ b ∈ {y : O | x y = 0}, u b = 0 := fun y n => ⟨_, ho, n, fun _ => id⟩
  obtain ⟨n, hn⟩ := J ii _ 1 c1 _ d sa (fun _ _ => rfl) ho (fun _ => id) ex
  obtain ⟨T, t1, t2⟩ := J lf _ 1 c1 _ d sa (fun _ _ => rfl) ho (fun _ => id) ex j x0 hx
  obtain ⟨t, u, t', u', k1, k2, k3⟩ := a0_chr (bs O o) ho T t1
  obtain ⟨γ, g1, g2⟩ := a0_dec (fun i => (hl' i).1) u fun y z => (k3 y (d ((hB y).2 z))).1
  have I : ∀ F : Finset (Fin s), ∏ i ∈ F, γ i ∈ FiniteOrderCharacters₂ p O ∧ (∀ b ∈ B, (∏ i ∈ F, γ i) b = 1) ∧ ix e' f' (∏ i ∈ F, γ i) = n := fun F => by
    induction F using Finset.induction with
    | empty => exact ⟨c1, fun _ _ => rfl, hn⟩
    | insert i F z ih =>
      rw [Finset.prod_insert z, mul_comm]
      refine ⟨IsLocallyConstant.mul ih.1 (g1 i).1, fun b y => by rw [MonoidHom.mul_apply, ih.2.1 b y, (g1 i).2 b ((hB b).1 y i), mul_one], .trans (J lE B _ ih.1 (l' i) le_rfl (fun y n => ?_) ih.2.1 (hl' i).1
        (fun b y => (hB b).1 y i) (hl' i).2.1 (hl' i).2.2 _ (g1 i).1 (g1 i).2) ih.2.2⟩
      obtain ⟨i, z⟩ := not_forall.1 (mt (hB y).2 n)
      exact ⟨_, (hl' i).1, z, fun b y => (hB b).1 y i⟩
  have := t2 t u (fun y z => (k3 y z).1) k2 t' u' n n (fun y z => (k3 y z).2) (g2 ▸ (I _).2.2) (k1 ▸ hn)
  rw [if_pos k1] at this
  have : 0 < (j : ℤ) ^ 2 := by positivity
  omega
set_option maxHeartbeats 400000 in
theorem a0_of (lG : LogarithmsOnPolynomialFunctions) (s2 : S2) (sl : SL) (ii : IndexIsInteger) (lf : LF) (lE : IndexInvariantUnderTwist) : A0 := by
  intro p _ Q _ _ _ _ _ _ g a b G0 p2 pp sf i0 c0 E _ _ _ _ κ cκ sm O O' B r s ρ ρ' l l' o cr le st un hl hl' li li' hB ul
  have s4 := a0_s3 lG p Q g a b G0 p2 pp sf i0 c0 E κ cκ sm O'
  specialize lG p Q g a b G0 p2 pp sf i0 c0 E κ cκ sm
  have bs : ∀ U : Subgroup Q, IsOpen (U : Set Q) → a0B p U := fun U u => let ⟨_, _, _, v⟩ := IR.universalStatement_holds p Q g a b G0 p2 pp sf i0 c0 U u; homologyCoordinates_condition_of_proP pp v
  obtain ⟨S, s1, s3⟩ := a0_fin (bs O' cr.1)
  have q : ∀ T : Finset (Q → ℂ_[p]), (∀ φ ∈ T, IsPolynomialAlongLayer φ) → ∀ φ ∈ S ∪ T, IsPolynomialAlongLayer φ := fun T t φ m => (Finset.mem_union.1 m).elim (fun m => polynomial_of_homomorphism cr le_rfl (s1 φ m)) (t φ)
  have sp : ∀ (T : Finset _) (W : Submodule ℂ_[p] (Q → ℂ_[p])), (∀ φ ∈ S ∪ T, φ ∈ W) → ∀ φ, IsZeroExtendedHom O' φ → φ ∈ W := fun T W w φ m => Submodule.span_le.2 (fun φ m => w φ (Finset.mem_union_left _ m)) (s3 φ m)
  obtain ⟨W, σ, L, w, _, -, h, c, -⟩ := lG _ (q (Finset.univ.image l ∪ Finset.univ.image l') (by
    simp only [Finset.mem_union, Finset.mem_image]
    rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    exacts [polynomial_of_homomorphism cr le (hl i).1, polynomial_of_homomorphism cr le (hl' i).1]))
  have m : ∀ i, l i ∈ W := fun i => w _ (by simp)
  have m' : ∀ i, l' i ∈ W := fun i => w _ (by simp)
  obtain ⟨ct, μ, μ1, μ2, μ3⟩ := a0_rep c h ρ m (fun i => (hl i).2.2) li
  obtain ⟨-, μ', ν1, ν2, -⟩ := a0_rep c h ρ' m' (fun i => (hl' i).2) li'
  have := a0_fd (logarithmSpanLieSubalgebra c)
  choose A hA using a0_ad c h
  rcases a0_lie sl ul μ μ' A (fun k x => μ2 k _ _ (hA k x)) (fun k x => ν2 k _ _ (hA k x)) (fun T x u ⟨y, v⟩ => Submodule.span_induction (p := fun y v => ⁅μ ⟨y, v⟩, x⁆ ∈ T)
    (by rintro _ ⟨k, rfl⟩; simpa only [neg_lie, neg_mem_iff] using a0_df μ3 T x u k) (by erw [map_zero, zero_lie]; exact zero_mem _) (fun y z a b u v => by erw [map_add μ ⟨y, a⟩ ⟨z, b⟩, add_lie]; exact add_mem u v)
    (fun t y a u => by erw [map_smul μ t ⟨y, a⟩, smul_lie]; exact T.smul_mem t u) v) with ⟨n, d⟩ | ⟨e, f, e1, f1, e0, tr⟩
  · obtain ⟨K, k1, d, k2, k3⟩ := exists_finiteIndex_derived_trivial_of_lie_solvable μ μ3 κ.rangeRestrict κ.rangeRestrict_surjective (ct E _ fun i y => (hl i).1.1.comp (cκ.comp (continuous_id.prodMk continuous_const))) d
    refine ⟨K, k1, d, k2, fun k u => Set.forall_mem_range.2 fun i => ?_⟩
    obtain ⟨v, e⟩ := k3 k u
    simpa [e, Matrix.one_apply] using (hl i).2.2 ⟨k, v⟩
  exfalso
  have k : ∀ X : logarithmSpanLieSubalgebra c, ∃ θ : κ.range →₀ ℂ_[p], ∀ φ, (X.1 φ).1 = lw (θ.mapDomain (↑)) φ.1 := fun X => (Finsupp.mem_span_range_iff_exists_finsupp.1 X.2).imp fun θ u => by rw [← u]; exact finsupp_sum_smul_log_eq_logCombination (fun k φ => (h k φ).2.1) θ
  obtain ⟨θ, le'⟩ := k e
  obtain ⟨η, lf'⟩ := k f
  have tp : ∀ X Y : logarithmSpanLieSubalgebra c, -(μ ⁅X, Y⁆).transpose = -(μ X).transpose * -(μ Y).transpose - -(μ Y).transpose * -(μ X).transpose := fun X Y => by simp [Ring.lie_def]
  obtain ⟨v, j, v0, j0, v1, v2⟩ := a0_s2 s2 (tp e f) (by rw [← tp, tr.lie_h_e_nsmul]; simp [mul_two, two_mul]) (by rw [← tp, tr.lie_h_f_nsmul]; simp [mul_two, two_mul]) (by simpa using e0)
  let x : W := ∑ i, v i • ⟨l i, m i⟩
  have xe : x.1 = ∑ i, v i • l i := by simp [x]
  have ac : ∀ X : logarithmSpanLieSubalgebra c, (X.1 x).1 = ∑ i, (-(μ X).transpose).mulVec v i • l i := fun X => by
    simp only [x, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, μ1, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]; simp [mul_comm]
  have ho : IsZeroExtendedHom O x.1 := xe ▸ ⟨by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (hl i).1.1.const_smul _, fun y n => by simp [(hl _).1.2.1 y n], fun y n z u => by
    simp [(hl _).1.2.2 y n z u, mul_add, Finset.sum_add_distrib]⟩
  refine a0_end ii lf lE p Q g a b G0 p2 pp sf i0 c0 E κ cκ sm _ _ O (mem_of_mem_support_mapDomain_union θ η (fun k _ => k.2) fun k _ => k.2) o O' B s l' x j cr le st un (fun i => ⟨(hl' i).1, ?_, ?_⟩) hB (s4 θ η _ _ rfl rfl cr fun φ y => ?_) ho
    (fun y n => by simp [xe, (hl _).2.1 y n]) (by rw [← le', ac, v1]; simp) ?_ (fun z => v0 (funext (Fintype.linearIndependent_iff.1 li v (xe ▸ z)))) j0
  · exact (le' ⟨_, m' i⟩).symm.trans ((ν1 e i).trans (by simp [e1]))
  · exact (lf' ⟨_, m' i⟩).symm.trans ((ν1 f i).trans (by simp [f1]))
  · lift φ to W using sp _ _ w φ y
    have a : ⁅⁅e.1, f.1⁆, e.1⁆ = 2 • e.1 := congrArg Subtype.val tr.lie_h_e_nsmul
    have b : ⁅⁅e.1, f.1⁆, f.1⁆ = -(2 • f.1) := congrArg Subtype.val tr.lie_h_f_nsmul
    exact ⟨(lie_apply_coe_eq_bracket (lie_apply_coe_eq_bracket le' lf') le' φ).symm.trans (by rw [a, ← le']; rfl), (lie_apply_coe_eq_bracket (lie_apply_coe_eq_bracket le' lf') lf' φ).symm.trans (by rw [b, ← lf']; rfl)⟩
  rw [← lie_apply_coe_eq_bracket le' lf', ← LieSubalgebra.coe_bracket, ac, v2, xe, Finset.smul_sum]
  simp [mul_smul, Nat.cast_smul_eq_nsmul]
end ProPGrothendieck.VirtuallySolubleAction
