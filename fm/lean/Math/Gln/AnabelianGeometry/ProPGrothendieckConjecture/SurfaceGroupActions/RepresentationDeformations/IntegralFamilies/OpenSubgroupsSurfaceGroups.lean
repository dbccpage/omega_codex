import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Assembly

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem isProPSurfaceGroup_of_isOpen_subgroup (Y : Fr p) (V : Subgroup Y.Q) (o : IsOpen (V : Set Y.Q)) : ProP p V ∧ ∃ (n : ℕ) (a b : Fin n → V), IsProPSurfaceGroup p a b := by
  have h : OpenImageReduction.IsProSigmaWithOddPrime p {p} Y.Q := ⟨Y.odd, rfl, fun U _ u v => let ⟨_, e⟩ := Y.pro U.toSubgroup U.isOpen U.isNormal'
    (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))⟩
  have := OpenImageReduction.compactSpace_open_subgroup o
  refine ⟨fun N a b => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (have := N.quotient_finite_of_isOpen a; Subgroup.index_ne_zero_of_finite)
    ((OpenImageReduction.sf p _ _ h V o).1.2.2 ⟨⟨N, a⟩, b⟩ _)⟩, ?_⟩
  obtain ⟨n, a, b, s, -⟩ := OpenImageReduction.sc p {p} ℚ ℚ Y.Q Y.Q (.id _) 1 ⟨h, continuous_id, fun _ _ => id, Subgroup.ext fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩ _ Y.a Y.b V ⟨Y.sf.1, Y.sf.2.1, fun G _ _ c =>
    Y.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩ o
  exact ⟨n, a, b, ProSigmaSurfaceGroups.sf_of_sfS h.2.1 s⟩
theorem dl_map_coe_subgroup {Q A : Type} [Group Q] [AddGroup A] (V : Subgroup Q) (f : Q → A) (l : List V) : (∀ y : V, IteratedDifference₂ (l.map (↑)) f y = IteratedDifference₂ l (fun v => f v) y) ∧
    ((∀ x ∉ V, f x = 0) → ∀ x ∉ V, IteratedDifference₂ (l.map (↑)) f x = 0) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, id⟩
  | cons a l h => exact ⟨fun y => congrArg₂ (· - ·) (h.1 (a * y)) (h.1 y), fun u x n =>
      sub_eq_zero.2 ((h.2 u _ fun m => n ((V.mul_mem_cancel_left a.2).1 m)).trans (h.2 u x n).symm)⟩
theorem finsupp_sum_mul_leibniz_of_mem_span {V C : Type} [Field C] (l : V →₀ C) (o : V) {S : Set (V → C)} (h : ∀ f k, f ∈ S → k ∈ S → (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    {f k} (a : f ∈ Submodule.span C S) (b : k ∈ Submodule.span C S) : (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y := by
  refine Submodule.span_induction₂ (p := fun f k _ _ => (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    h (by simp) (by simp) (fun _ _ _ _ _ _ x y => ?_) (fun _ _ _ _ _ _ x y => ?_) (fun r _ _ _ _ x => ?_) (fun r _ _ _ _ x => ?_) a b
  · simp only [Pi.add_apply, add_mul, mul_add, Finsupp.sum_add]; linear_combination x + y
  · simp only [Pi.add_apply, mul_add, Finsupp.sum_add, x, y]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
theorem operator_eq_sum_left_right_differences₂ (uc : UniversalKoszulDataExists) (s1 : S1) (s3 : S3) (ca : JetsSpannedByCoefficients) : ForAllGroupsWithGenerators fun p _ V _ _ _ _ => ∀ (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (c : ℕ), IsInnerOnFamilies T →
    (∀ m f h, IsPolynomialOfDegreeLt m f → IsPolynomialOfDegreeLt m h → T (f * h) = T f * h + f * T h) → ∃ l W : V →₀ ℂ_[p], (W.sum fun _ x => x) = 0 ∧ (∀ f k, IsPolynomialInHoms f → IsPolynomialInHoms k → IsPolynomialOfDegreeLt c f → IsPolynomialOfDegreeLt c k →
      (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k 1 + f 1 * l.sum fun y x => x * k y) ∧ ∀ f, IsPolynomialOfDegreeLt c f → (IsPolynomialInHoms f → T f = 0) ∧
      ((∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) → ∀ v, T f v = (l.sum fun y x => x * (f (y * v) - f y)) + W.sum fun y x => x * (f (v * y) - f y)) := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf T c iv pl
  obtain ⟨ch, d, u⟩ := uc p V g a b hP sf
  obtain ⟨z, s, w, h⟩ := s1 p V g a b hP sf ch d T u iv
  replace z : ∀ I v, T (ch · I) v = 0 := fun I v => congrFun₂ z v I
  obtain ⟨l, hl⟩ := (ca p V g a b hP sf ch d (c + c) u).1 s
  choose L hL using fun i => (ca p V g a b hP sf ch d c u).1 (w i)
  have sp := (ca p V g a b hP sf ch d c u).2.2
  have ad := s3 p V g a b hP sf ch d T s _ u iv (funext fun v => funext (z · v)) (fun i j I J v => by
    have k := (ca p V g a b hP sf ch d (I.degree + J.degree + 1) u).2.1
    exact (congrFun (pl _ _ _ ((k I (by omega)).2 i j) (k J (by omega)).1) v).trans (by simp [z])) h _ l hl
  obtain ⟨W, hW⟩ : ∃ W : V →₀ ℂ_[p], ∀ F : V → PS p (Fin g ⊕ Fin g), Finsupp.linearCombination ℂ_[p] F W =
      ∑ i, Finsupp.linearCombination ℂ_[p] (fun y => F (y * Sum.elim a b i) - F y) (L i) := ⟨∑ i, ((L i).mapDomain (· * Sum.elim a b i) - L i), fun F => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Finsupp.linearCombination_mapDomain]
    simp [Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub]⟩
  have lc : ∀ (l : V →₀ ℂ_[p]) (r : PS p _), Finsupp.linearCombination ℂ_[p] (fun y => ch y * r) l = Finsupp.linearCombination ℂ_[p] ch l * r := fun l r => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  refine ⟨l, W, ?_, fun f k f1 k1 f2 k2 => finsupp_sum_mul_leibniz_of_mem_span l 1 ?_ ((sp _ f2).1 f1) ((sp _ k2).1 k1), fun f m => ⟨fun q => ?_, fun q v => ?_⟩⟩
  · have := congrArg (coeff 0) (hW fun _ => 1)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  · rintro _ _ ⟨I, x, rfl⟩ ⟨J, y, rfl⟩
    simp only [ad I J (by omega), hl I (by omega), hl J (by omega), map_one]
  · exact (Submodule.span_le (p := LinearMap.ker T)).2 (by rintro _ ⟨I, -, rfl⟩; exact funext (z I)) ((sp _ m).1 q)
  have := Submodule.span_induction (p := fun f _ => T f v = (l.sum fun y x => x * (f (y * v) - f y)) + W.sum fun y x => x * (f (v * y) - f y)) ?_ (by simp)
    (fun _ _ _ _ x y => ?_) (fun r _ _ x => ?_) ((sp _ m).2 q)
  · rw [show (fun v => f v - f 1) = f - f 1 • (ch · 0) from funext fun v => by simp [((u.2.1 0).2 v).2], map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, z] at this
    simpa [ ((u.2.1 0).2 _).2] using this
  · rintro _ ⟨i, j, I, x, rfl⟩
    have c1 := (u.2.2 i j).1
    have w1 := hW fun y => d i j (v * y) - d i j y
    rw [Finset.sum_congr rfl fun k _ => (congrArg (Finsupp.linearCombination ℂ_[p] · (L k)) (funext fun y => by simp only [c1]; ring)).trans
      (lc (L k) ((ch v - 1) * d i j (Sum.elim a b k)))] at w1
    simp only [(u.2.2 i j).2.2, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at w1
    refine (congrArg (coeff I) (h i j v)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply l ch J).trans (hl J (by omega))).symm) _).trans ((congrFun (lc l _) I).symm.trans ((linearCombination_series_apply _ _ _).trans ?_))
      exact Finsupp.sum_congr fun y _ => congrArg _ (congrFun (show _ = d i j (y * v) - d i j y by rw [c1]; ring) I)
    · refine .trans ?_ ((congrArg (coeff I) w1).symm.trans (linearCombination_series_apply _ _ _))
      rw [mul_sub, mul_left_comm, mul_left_comm _ (w j)]
      rw [map_sub, map_sub]
      exact congrArg₂ (· - ·) (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply _ ch J).trans (hL i J (by omega))).symm) _) (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply _ ch J).trans (hL j J (by omega))).symm) _)
  · simp only [map_add, Pi.add_apply, add_sub_add_comm, mul_add, Finsupp.sum_add, x, y]; ring
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
theorem metabelianQuotients_of_inducedOperatorExists (an : LogarithmConvergenceBounds) (op : InducedOperatorExists) (ni : InducedOperatorSecondStatement) (ind : OperatorInductionFromOpenSubgroup) (uc : UniversalKoszulDataExists) (s1 : S1) (s3 : S3) (ca : JetsSpannedByCoefficients) : InducedOperatorMultiplication := by
  classical
  intro p _ Y ν T0 nt cm o0 V c o
  obtain ⟨T', o', pl, -⟩ := op p Y 0 ν nt
  obtain ⟨hP, g, a, b, sf⟩ := isProPSurfaceGroup_of_isOpen_subgroup Y V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨E, hE⟩ : ∃ E : (V → ℂ_[p]) →ₗ[ℂ_[p]] Y.F, ∀ f q, E f q = if h : q ∈ V then f ⟨q, h⟩ else 0 :=
    ⟨⟨⟨fun f q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun _ _ => funext fun q => by by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => funext fun q => by
      by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ f v, T f v = T' (E f) v := ⟨LinearMap.funLeft _ _ Subtype.val ∘ₗ T' ∘ₗ E, fun _ _ => rfl⟩
  have iv : IsInnerOnFamilies T := by
    convert ind p Y T' V o fun σ n _ _ _ _ ρ f i => ni p Y σ n ρ f ν T' nt cm o' i
    exact (hT _ _).trans (congrArg (T' · _) (funext (hE _)))
  have e1 : ∀ f (v : V), E f v = f v := fun f v => by simp [hE]
  have p1 : ∀ m f, IsKilledByAugmentationPower V m f → IsPolynomialOfDegreeLt m fun v : V => f v := fun m f h => ⟨h.1.comp continuous_subtype_val, fun l e => funext fun y =>
    ((dl_map_coe_subgroup V f l).1 y).symm.trans (congrFun (h.2 _ (by simpa using e) (by simp +contextual)) _)⟩
  have p2 : ∀ m f, IsPolynomialOfDegreeLt m f → IsKilledByAugmentationPower V m (E f) := fun m f h => ⟨continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ ContinuousOn.union_of_isOpen
      (continuousOn_iff_continuous_domRestrict.2 (h.1.congr fun v => (e1 f v).symm)) (continuousOn_const.congr fun x n => (hE f x).trans (dif_neg n)) o
      (V.isClosed_of_isOpen o).isOpen_compl), fun l e u => funext fun y => by
    lift l to List V using u
    by_cases n : y ∈ V
    · exact ((dl_map_coe_subgroup V _ l).1 ⟨y, n⟩).trans (by simp only [e1]; exact congrFun (h.2 l (by simpa using e)) _)
    · exact (dl_map_coe_subgroup V _ l).2 (fun x n => (hE f x).trans (dif_neg n)) y n⟩
  have t0 : ∀ f, IsKilledByAugmentationPower V c f → (∀ x ∉ V, f x = 0) → ∀ v : V, T0 f v = T (fun v => f v) v := fun f m n v => by
    obtain ⟨k, r, φ, c, -, e, -⟩ := ((an p Y).2 V c o).2.2
    obtain ⟨x, rfl⟩ := e _ m
    rw [hT, o0 _ r φ c, ← o' _ r φ c]
    exact congrArg (T' · _) (funext fun q => by rw [hE]; split_ifs with y; exacts [rfl, n q y])
  obtain ⟨l, W, a1, a2, a3⟩ := operator_eq_sum_left_right_differences₂ uc s1 s3 ca p V g a b hP sf T c iv fun m f h u v => funext fun y => by
    rw [hT, show E _ = E f * E h from funext fun q => by by_cases n : q ∈ V <;> simp [hE, n], (pl V _ _ _ o (p2 _ _ u) (p2 _ _ v)).2.1]
    simp [← hT, e1]
  exact ⟨l, W, a1, fun f k f1 k1 f2 k2 => a2 _ _ f1 k1 (p1 _ _ f2) (p1 _ _ k2), fun f m n => ⟨fun q v y => (t0 f m n ⟨v, y⟩).trans (congrFun ((a3 _ (p1 _ _ m)).1 q) _),
    fun q v y => (t0 f m n ⟨v, y⟩).trans ((a3 _ (p1 _ _ m)).2 (fun y => q y y.2) _)⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.M
