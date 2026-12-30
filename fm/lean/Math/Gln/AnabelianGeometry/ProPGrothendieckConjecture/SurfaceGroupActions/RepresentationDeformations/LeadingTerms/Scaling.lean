import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.GradingCommutator

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
attribute [local instance 100] LieRing.ofAssociativeRing
theorem eq_scalar_of_row_pair_sums {C n : Type} [Field C] [Fintype n] [DecidableEq n] {M : Matrix n n C} (h : ∀ v w, ∃ s, ∀ u, M u v + M u w = s * ((if u = v then 1 else 0) + if u = w then 1 else 0))
    [CharZero C] (o u v) : M u v = if u = v then M o o else 0 := by
  have a : ∀ u v, u ≠ v → M u v = 0 := fun u v n => let ⟨_, e⟩ := h v v; by simpa [n] using e u
  split_ifs with e
  · subst e
    obtain rfl | n := eq_or_ne u o
    · rfl
    obtain ⟨s, e⟩ := h u o
    have := e u
    have := e o
    simp_all [n.symm]
  exact a u v e
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
theorem exists_dual_basis_additive_functions (an : LogarithmConvergenceBounds) (hl : PadicCharacterCoordinates) : ∃ l : Y.I → Y.F, (∀ i, IsAnalyticFunction₂ (l i) ∧ (IsKilledByAugmentationPower ⊤ 2 (l i) ∧ l i 1 = 0) ∧ (∀ x y, l i (x * y) = l i x + l i y) ∧ (∀ k, l i (Y.z k) = if k = i then 1 else 0) ∧
    ∀ q, l i q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∀ f : Y.F, IsKilledByAugmentationPower ⊤ 2 f ∧ f 1 = 0 → f = ∑ i, f (Y.z i) • l i := by
  obtain ⟨l, a, -, -, b, -⟩ := hl p Y.Q Y.g Y.a Y.b Y.pro Y.sf
  have c : ∀ i k, algebraMap ℚ_[p] ℂ_[p] (l i (Y.z k)).toAdd = if k = i then 1 else 0 := fun i k => by
    rw [show (l i (Y.z k)).toAdd = _ from (a i).2 k]; by_cases e : k = i <;> simp [e, eq_comm (a := i)]
  refine ⟨fun i q => algebraMap ℚ_[p] ℂ_[p] (l i q).toAdd, fun i => ?_, fun f ⟨u, v⟩ => funext fun q => ?_⟩
  · obtain ⟨u, v⟩ := (b fun q => algebraMap ℚ_[p] ℂ_[p] (l i q).toAdd).2 fun q => by
      simp only [show ∀ k, algebraMap ℚ_[p] ℂ_[p] (l i (Sum.elim Y.a Y.b k)).toAdd = _ from c i]
      simp [Algebra.smul_def, -Fintype.sum_sum_type]
    have w : IsKilledByAugmentationPower ⊤ 2 fun q => algebraMap ℚ_[p] ℂ_[p] (l i q).toAdd := ⟨u.1, fun l e _ => u.2 l e⟩
    exact ⟨mem_evS_of_polynomialOnSubgroup an isOpen_univ w, ⟨w, v⟩, by simp, c i, fun q => ⟨_, rfl⟩⟩
  · rw [(b f).1 ⟨⟨u.1, fun l e => u.2 l e fun _ _ => trivial⟩, v⟩ q, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
theorem nonScalarLeadingTerm_of_noProjectiveDeformation (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (gr : WordGrading) (k0 : K0) (hl : PadicCharacterCoordinates) (na : NoProjectiveDeformation) : NonScalarLeadingTerm := by
  classical
  intro p _ Y
  by_contra! ns
  obtain ⟨o, o', ne⟩ := (Fin.nontrivial_iff_two_le.2 Y.sf.1).exists_pair_ne
  let i0 : indexAwayFrom o := ⟨.inl o', ne.symm⟩
  obtain ⟨k1, -, k2, k3, k4, k5, -, -, k6⟩ := k0 p Y
  replace k1 := fun f h a b => (k1 f h 0 a b).2.2.1
  obtain ⟨e, gr⟩ := gr p Y
  obtain ⟨g1, g2, g3, -⟩ := gr (eu e) fun _ => rfl
  choose L l1 l2 using fun w => exists_linear_isBoundedBiderivation₂ an (k2 w)
  obtain ⟨E, e1, e2⟩ := exists_linear_isBoundedBiderivation₂ an (k3 e)
  replace l2 := fun w => l2 w k1
  replace e2 := e2 k1
  obtain ⟨l, h1, h2⟩ := exists_dual_basis_additive_functions (Y := Y) an hl
  have pa : ∀ {c} {f : Y.F}, IsKilledByAugmentationPower ⊤ c f → IsAnalyticFunction₂ f := mem_evS_of_polynomialOnSubgroup an isOpen_univ
  have hh : ∀ w f, IsKilledByAugmentationPower ⊤ 2 f ∧ f 1 = 0 → IsKilledByAugmentationPower ⊤ 2 (L w f) ∧ L w f 1 = 0 := fun w f u => ⟨(l2 w).2.2.2.1 ⊤ 2 f isOpen_univ u.1, ((l2 w).2.2.1 f (pa u.1)).2.1⟩
  have he : ∀ f, IsKilledByAugmentationPower ⊤ 2 f ∧ f 1 = 0 → E f = f := fun f u => (e1 f (pa u.1)).1.symm.trans (g1 f u.1 u.2)
  have bE : ∀ w f, IsAnalyticFunction₂ f → ev w (eu e f) - eu e (ev w f) = L w (E f) - E (L w f) := fun w f a => by rw [(e1 f a).1, (l1 w f a).1, (l1 w _ (e1 f a).2).1, (e1 _ (l1 w f a).2).1]
  choose σ hσ using fun w i k => ((l2 w).2.2.1 _ (h1 k).1).2.2.2 (h1 k).2.2.2.2 (Y.z i)
  have inj := (algebraMap ℚ_[p] ℂ_[p]).injective
  obtain ⟨ch, -, ⟨h, m⟩, -⟩ := exists_character_cocycle_family rp o (.inl o) (by simp)
  choose! c z using fun v n => show ∃ c, nbG c ∧ (∀ x y, c (x * y) = c x + ch x * c y) ∧ ∀ k, c (Y.z k) = if k = v then 1 else 0 by
    obtain ⟨ch', c, ⟨h', m'⟩, z⟩ := exists_character_cocycle_family rp o v n
    exact ⟨c, (show ch' = ch from MonoidHom.ext (mk_ind Y.pro Y.sf (ch'.eqLocusM ch) (mk_cl (fun I => continuous_of_ac (m'.mem I)) fun I => continuous_of_ac (m.mem I)) fun k => (h' k).trans (h k).symm)) ▸ z⟩
  have z' : ∀ v : indexAwayFrom o, isCocycleIn ch (nbS Y) (c v) := fun v => ⟨(z _ (indexAwayFrom_ne_inr_and_ne_inl v).1).1.mem, (z _ (indexAwayFrom_ne_inr_and_ne_inl v).1).2.1⟩
  have c0 : ∀ v : indexAwayFrom o, (fun q => coeff 0 (c v q)) = l v := fun v => by
    rw [h2 _ ⟨pl_coeff_of_cocycle h m.mem (z' v) 0, by simp [show c v 1 = 0 by simpa using (z' v).2 1 1]⟩]
    simp [(z _ (indexAwayFrom_ne_inr_and_ne_inl v).1).2.2, apply_ite constantCoeff, -Fintype.sum_sum_type]
  obtain ⟨t, f, hf⟩ := exists_fibre_at_rootOfUnity h m z k1
  obtain ⟨Λ, a1, a2, cm⟩ := grading_commutator_matrix_derivative h m z (h1 _).1 (h1 _).2.2.1 (h1 _).2.2.2.1 e2 (he _ (h1 _).2.1)
  obtain ⟨A, hA⟩ : ∃ A : GeometricWordSpace Y → Matrix (indexAwayFrom o) (indexAwayFrom o) ℂ_[p]⟦X⟧, ∀ w u v, A w u v = mkL (L w) (c v) (Y.z u) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (indexAwayFrom o) (indexAwayFrom o) ℂ_[p]⟦X⟧, ∀ u v, B u v = mkL E (c v) (Y.z u) := ⟨_, fun _ _ => rfl⟩
  replace cm : ∀ w, L w (l (.inl o)) = 0 → ∀ k u v, coeff k (Λ * derivative (R := ℂ_[p]) (A w u v) + (A w * B) u v - (B * A w) u v) =
      (ev w (eu e fun q => coeff k (c v q)) - eu e (ev w fun q => coeff k (c v q))) (Y.z u) := fun w y k u v => by
    rw [cm _ (l2 w) y _ _ (hA w) hB, bE _ _ (mem_iff_coeff_isAnalyticFunction.1 (z' v).1 k), map_sub]; rfl
  have ac : ∀ w k u v, coeff k (A w u v) = ev w (fun q => coeff k (c v q)) (Y.z u) := fun w k u v => by rw [hA, coeff_mkL, (l1 w _ (mem_iff_coeff_isAnalyticFunction.1 (z' v).1 k)).1]
  have b1 : B.map constantCoeff = 1 := Matrix.ext fun u v => by
    rw [map_apply, hB, ← coeff_zero_eq_constantCoeff_apply, coeff_mkL, c0, he _ (h1 _).2.1, (h1 _).2.2.2.1, one_apply]; simp only [Subtype.ext_iff]
  have sc : ∀ w, (∀ k, L w (l k) = 0) → A w = scalar _ (A w i0 i0) := fun w y => sub_eq_zero.1 (Matrix.ext fun u v => ext fun K => by
    obtain ⟨x, x1, x2⟩ := g2 w (K + 2)
    have x3 : ∀ k n, n ≠ 0 → L (x n) (l k) = 0 := fun k n n0 => by
      have := (x1 _ (polynomialOnSubgroup_mono (h1 k).2.1.1 le_rfl le_add_self)).2 n
      rw [bE _ _ (h1 k).1, he _ (h1 k).2.1, he _ (hh _ _ (h1 k).2.1), sub_self, (l1 _ _ (h1 k).1).1] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by simpa using n0)
    replace x3 : ∀ k n, L (x n) (l k) = 0 := fun k n => (eq_or_ne n 0).elim (fun n0 => by
      have := (x1 _ (polynomialOnSubgroup_mono (h1 k).2.1.1 le_rfl le_add_self)).1
      simp only [(l1 _ _ (h1 k).1).1] at this
      rw [n0, ← Finset.sum_eq_single 0 (fun n _ => x3 k n) fun y => (y (Finset.mem_univ _)).elim, ← this, y]) (x3 k n)
    have x4 := fun n : Fin (K + 2) => coeff_of_matrix_differential_equation a1 a2 b1 i0 n K (A := A (x n)) (fun k y u v => by
      rw [cm _ (x3 _ n), (x1 _ (polynomialOnSubgroup_mono (pl_coeff_of_cocycle h m.mem (z' v) k) le_rfl (by omega))).2, ac]; rfl) (fun y u v => by
        obtain ⟨δ, d1, d2⟩ := x2 n (by omega)
        have := eq_scalar_of_row_pair_sums (M := fun u v => coeff n (A (x n) u v)) (fun v w => by
          obtain n0 | n0 := n.1.eq_zero_or_pos
          · exact ⟨0, fun u => by simp only [n0, hA, coeff_mkL, c0, x3]; simp⟩
          obtain ⟨r, s, q⟩ := Submodule.mem_span_pair.1 (ns n n0 δ d2 (Pi.single (.inl o) 1) (fun k => (if k = v then 1 else 0) + if k = w then 1 else 0) (by
            simp [mu, Pi.single_apply, (indexAwayFrom_ne_inr_and_ne_inl _).1.symm]))
          refine ⟨s, fun u => ?_⟩
          have := (ev_coeff_cocycle_eq_lift h m.mem (c := c v + c w) ⟨add_mem (z' v).1 (z' w).1, fun a b => by simp only [Pi.add_apply, (z' _).2]; ring⟩ (fun k => by
            simp [(z _ (indexAwayFrom_ne_inr_and_ne_inl _).1).2.2, apply_ite C]) d1 d2.2 u).trans (congrFun q u).symm
          rw [(l1 _ _ (mem_iff_coeff_isAnalyticFunction.1 (add_mem (z' v).1 (z' w).1) _)).1, ← coeff_mkL, map_add, Pi.add_apply, map_add, ← hA, ← hA] at this
          simpa [(indexAwayFrom_ne_inr_and_ne_inl u).2, Subtype.ext_iff] using this) i0 u v
        rw [Matrix.sub_apply, map_sub, this, scalar_apply, diagonal_apply, apply_ite (coeff _), map_zero, sub_self]) K le_rfl u v
    have x5 : ∀ u v, coeff K (A w u v) = ∑ n, coeff K (A (x n) u v) := fun u v => by simp only [ac, (x1 _ (pl_coeff_of_cocycle h m.mem (z' v) K)).1, Finset.sum_apply]
    simp only [Matrix.sub_apply, map_sub, scalar_apply, diagonal_apply, apply_ite (coeff K), map_zero, sub_eq_zero, Matrix.zero_apply] at x4 ⊢
    rw [x5, x5, Finset.sum_congr rfl fun n _ => x4 n]
    split_ifs <;> simp)
  have s0 : ∀ w k, (∀ i, σ w i k = 0) → L w (l k) = 0 := fun w k y => by rw [h2 _ (hh w _ (h1 k).2.1)]; simp [← hσ, y]
  have sm : ∀ w w' i k, L w (L w' (l k)) (Y.z i) = algebraMap _ _ ((of (σ w) * of (σ w')) i k) := fun w w' i k => by
    rw [h2 _ (hh w' _ (h1 k).2.1)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, of_apply, map_mul, hσ, mul_comm]
  refine na p Y.g o (GeometricWordSpace Y) (fun w => of (σ w)) A (fun w => of fun u v => L w (f v) (Y.z u)) B Λ t Y.sf.1 (fun M y => ?_) (fun w w' r => ⟨⟨w + r • w', ?_⟩, ?_⟩) (fun w y => ?_) a1 a2 b1
    fun w y => ⟨?_, fun u v => ⟨by rw [hA, coeff_mkL, c0, of_apply, hσ], hA w u v ▸ ((hf v).2 _ (l2 w)).1 _⟩⟩
  · obtain ⟨⟨w, s⟩, -⟩ := g3 M y
    refine ⟨w, Matrix.ext fun i k => inj ?_⟩
    have := s _ (h1 k).2.1.1 i
    rw [(l1 _ _ (h1 k).1).1, ← Finsupp.linearCombination_apply] at this
    rw [of_apply, hσ, this]
    simp [(h1 k).2.2.2.1, (h1 k).2.1.2, MonoidAlgebra.one_def, Algebra.smul_def (M _ _) (1 : ℂ_[p]), -Fintype.sum_sum_type]
  · have : ∀ g, IsAnalyticFunction₂ g → L (w + r • w') g = L w g + r • L w' g := fun g a => by rw [← (l1 _ _ a).1, ← (l1 _ _ a).1, ← (l1 _ _ a).1, k6]
    exact ⟨Matrix.ext fun i k => inj (by simp [hσ, this _ (h1 k).1, Algebra.smul_def r (_ : ℂ_[p])]), Matrix.ext fun u v => congrFun (this _ (hf v).1) _⟩
  · obtain ⟨x, y⟩ := k4 w w'
    replace y : ∀ g, IsAnalyticFunction₂ g → L x g = L w (L w' g) - L w' (L w g) := fun g a => by
      rw [← (l1 _ _ a).1, y g a, (l1 w _ a).1, (l1 w' _ a).1, (l1 _ _ (l1 _ _ a).2).1, (l1 _ _ (l1 _ _ a).2).1]
    exact ⟨x, Matrix.ext fun i k => inj (by rw [of_apply, hσ, y _ (h1 k).1, Pi.sub_apply, sm, sm, ← map_sub]; rfl), Matrix.ext fun u v => by
      rw [of_apply, y _ (hf v).1, Pi.sub_apply, ((hf v).2 _ (l2 _)).2 _ (l2 _), ((hf v).2 _ (l2 _)).2 _ (l2 _)]; rfl⟩
  · refine ⟨L w (f i0) (Y.z i0), Matrix.ext fun u v => (((hf v).2 _ (l2 w)).1 _).2.unique ?_⟩
    rw [← hA, sc w fun k => s0 w k fun i => congrFun₂ y i k, scalar_apply, scalar_apply, diagonal_apply, diagonal_apply]
    split_ifs
    exacts [hA w _ _ ▸ (((hf i0).2 _ (l2 w)).1 _).2, by simp]
  obtain ⟨x, y'⟩ := k5 w e
  refine ⟨_, .trans (Matrix.ext fun u v => ext fun k => ?_) (sc x fun k => by
    rw [← (l1 _ _ (h1 k).1).1, y' _ (h1 k).1, bE _ _ (h1 k).1, he _ (h1 k).2.1, he _ (hh _ _ (h1 k).2.1), sub_self])⟩
  rw [ac, y' _ (mem_iff_coeff_isAnalyticFunction.1 (z' v).1 k), ← cm w (s0 w _ fun i => by_contra fun n => (y i _ n).2 rfl), Ring.lie_def, Matrix.sub_apply, Matrix.sub_apply, map_apply, sub_sub_eq_add_sub]
end ProPGrothendieck.SurfaceGroupOuterActions.A
