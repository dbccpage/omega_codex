import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem norm_absNorm_goodPlace_eq_one {n : ℕ} (w : PlaceOutsideLevel D n) : ‖((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (ArtinGaloisProofs.F8E_7a.not_dvd w.1 w.2))

theorem isUnit_absNorm_goodPlace (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel D n) : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
  have hc : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : c.O) := by
    obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := hO B c
    exact (hu _).2 (by rw [SubringClass.coe_natCast]; exact norm_absNorm_goodPlace_eq_one w)
  simpa using (hc.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))

theorem map_unitZpow_absNorm (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel D n) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (e : ℤ) :
    f (ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) e) = ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p) ^ e := by
  obtain ⟨u, hu⟩ := isUnit_absNorm_goodPlace (c := c) hO w
  rw [ringZPow, ← map_natCast f, ← hu]
  split_ifs with he
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg he]
  · rw [Ring.inverse_unit, map_pow, map_units_inv, inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
      Int.toNat_of_nonneg (by omega), neg_neg]

theorem coeff_heckePolynomial_eq_ite_mem (n : ℕ) (w : PlaceOutsideLevel D n) (k : ℕ) : (LevelHeckePolynomial D c n w).coeff k = if k ∈ Finset.range (D.N + 1) then
    (-1) ^ k * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ)) *
      T D c n w k else 0 := by
  rw [LevelHeckePolynomial, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']

theorem map_coeff_heckePolynomial_of_satake (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel D n) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (a : Multiset ℂ) (hca : a.card = D.N)
    (hf : ∀ i, 0 < i → i ≤ D.N →
      f (T D c n w i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i)) * a.esymm i)) (k : ℕ) :
    f ((LevelHeckePolynomial D c n w).coeff k) = (hp B a).coeff k := by
  have hs0 : B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ≠ 0 := by
    rw [_root_.map_ne_zero, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have hs2 : ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p) = B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w.1 from Nat.cast_nonneg _)]
    simp [RamanujanSelberg.q]
  rw [ArtinGaloisProofs.F8E_7a.hp_eq, ArtinGaloisProofs.F8E_7a.coeff_eulerPolynomial_eq_esymm, ← RingEquiv.coe_toRingHom, ArtinGaloisProofs.F8E_7a.esymm_map, RingEquiv.coe_toRingHom,
    coeff_heckePolynomial_eq_ite_mem]
  rcases Nat.lt_or_ge k (D.N + 1) with hk | hk
  · rw [if_pos (Finset.mem_range.2 hk), map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc]
    congr 1
    rw [map_unitZpow_absNorm hO, hs2]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [T, Multiset.esymm]
    · rw [hf k hk0 (by omega), map_mul, map_pow, ← mul_assoc, show D.N = 2 * B.b + 1 from B.hp,
        ArtinGaloisProofs.F8E_7a.coef_id hs0 (Nat.le_of_lt_succ (B.hp ▸ hk : k < 2 * B.b + 1 + 1)), one_mul]
  · rw [if_neg (by simp; omega), map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
    simp

theorem sum_monomial_coeff {R : Type} [CommRing R] (s : Finset ℕ) (g : ℕ → R) (k : ℕ) :
    (∑ i ∈ s, monomial i (g i)).coeff k = if k ∈ s then g k else 0 := by
  simp [finsetSum_coeff, coeff_monomial]

theorem coeff_levelwiseHeckePolynomial (w : ℕ → RamanujanSelberg.Pl D.K) (k : ℕ) : ((LimitHeckePolynomial₂ D c w).coeff k) =
    if k ∈ Finset.range (D.N + 1) then (show bT D c from fun n => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then
      (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff k else if k = 0 then 1 else 0) else 0 := by
  exact sum_monomial_coeff (R := bT D c) _ _ k

theorem tendsto_coeff_Hn_coeff_HW {w : ℕ → RamanujanSelberg.Pl D.K} (hw : Off D w) {y : bT D c →+* Ql B.p} {f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hl : IsLim y f) (k : ℕ) :
    Tendsto (fun n => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then f n ((LevelHeckePolynomial D c n ⟨w n, h⟩).coeff k) else 0) NatHyperfilter₂
      (𝓝 (y ((LimitHeckePolynomial₂ D c w).coeff k))) := by
  refine (hl _).congr' ?_
  filter_upwards [hw] with n hn
  rw [dif_pos hn, coeff_levelwiseHeckePolynomial]
  by_cases hk : k ∈ Finset.range (D.N + 1)
  · rw [if_pos hk]
    show f n (dite _ _ _) = _
    rw [dif_pos hn]
  · rw [if_neg hk, coeff_heckePolynomial_eq_ite_mem, if_neg hk]
    rfl

theorem ht_lim (hO : CoefficientRingProperties) {χ : Arith D} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (h : LimOf χ y Fs)
    {w : ℕ → RamanujanSelberg.Pl D.K} (hw : Off D w) :
    ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter₂, SatAt (w n) (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp B (a n)) ((LimitHeckePolynomial₂ D c w).map y) := by
  obtain ⟨f, hf, hl⟩ := h
  let a : ℕ → Multiset ℂ := fun n => if h : ∃ a, HasSatakeParameters₂ (w n) (Fs n) a then h.choose else 0
  have ha : ∀ᶠ n in NatHyperfilter₂, HasSatakeParameters₂ (w n) (Fs n) (a n) := by
    filter_upwards [hw, hf] with n hn hn'
    have h := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hn'.1 ⟨w n, hn⟩
    simp only [a, dif_pos h]
    exact h.choose_spec
  refine ⟨a, ha, fun k => ?_⟩
  rw [coeff_map]
  refine (tendsto_coeff_Hn_coeff_HW hw hl k).congr' ?_
  filter_upwards [hw, hf, ha] with n hn hn' han
  rw [dif_pos hn]
  have hs := han
  obtain ⟨ψ, -, -, hsat⟩ := hs
  exact map_coeff_heckePolynomial_of_satake hO ⟨w n, hn⟩ (f n) (a n) hsat.1 (fun i h0 h1 => hn'.2.2 ⟨w n, hn⟩ i (a n) h0 h1 han) k

theorem limit_levelwiseAlgebraMap (hS : WeightRingProperties) {χ : Arith D} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (hμ : IsOfFinOrder χ.μ)
    (h : LimOf χ y Fs) {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hg : EvSr χ g) {s : bS D c} {x : WeightDiamondIwasawaAlgebra D c} (hx : IsLimS D c s x) :
    y (levelwiseAlgebraMap D c s) = g x := by
  obtain ⟨f, hf, hl⟩ := h
  refine tendsto_nhds_unique (hl _) ((tendsto_weightRingEvaluation hμ hg hx).congr' ?_)
  filter_upwards [hf] with n hn
  exact (((((hS B D c).2.2.1 χ).2 n hn.1.2.1).2) g _ hg hn.2.1 _).symm

theorem proj_zero_mem {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G] (U : OpenSubgroup G)
    (x : ArtinSoluble.Iwasawa O G) (I : Ideal (MonoidAlgebra O (G ⧸ U.toSubgroup))) (hx : x = 0) :
    ArtinSoluble.Iwasawa.proj U (x - 0) ∈ I := by
  subst hx
  simp

theorem levelLift_zero (n : ℕ) : liftLevelToIwasawa D c (0 : LevelWeightDiamondAlgebra D c n) = 0 := by
  unfold liftLevelToIwasawa
  refine Finset.sum_eq_zero fun e _ => ?_
  have h : MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from (0 : LevelWeightDiamondAlgebra D c n)) e = 0 := rfl
  rw [h, map_zero, zero_mul]

set_option maxHeartbeats 800000 in
theorem zero_ae (Z : Cmp D c) (t : bT D c) (ht : ∀ᶠ n in NatHyperfilter₂, t.at n = 0) : Z.π t = 0 := by
  let s : bS D c := fun n => if t n = 0 then 0 else 1
  have hs : IsLimS D c s 0 := by
    intro U k
    filter_upwards [ht] with n hn
    have h0 : s n = 0 := if_pos hn
    exact proj_zero_mem U _ _ ((congrArg (liftLevelToIwasawa D c) h0).trans (levelLift_zero n))
  have e : t = levelwiseAlgebraMap D c s * t := funext fun n => by
    show t n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n) * t n
    by_cases h : t n = 0
    · rw [h, mul_zero]
    · rw [show s n = 1 from if_neg h, map_one, one_mul]
  rw [e, map_mul, Z.compat s 0 hs, map_zero, zero_mul]

theorem mk_ind {n : ℕ} (P : AbstractLevelHeckeAlgebra D c n → Prop) (hs : ∀ s, P (algebraMap (LevelWeightDiamondAlgebra D c n) _ s))
    (ha : ∀ a b, P a → P b → P (a + b)) (hm : ∀ a g, P a → P (a * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X g))) (z : AbstractLevelHeckeAlgebra D c n) : P z := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction Q using MvPolynomial.induction_on with
  | C a => exact hs a
  | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
  | mul_X p g hp => rw [map_mul]; exact hm _ g hp

theorem inl_T {n : ℕ} (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    T D c n w (j.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
  rw [T, dif_pos ⟨Nat.succ_pos _, j.2⟩]
  rfl

theorem inl_inr {n : ℕ} (w : PlaceOutsideLevel D n) :
    AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
  show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * Ideal.Quotient.mk (heckeRelationIdeal D c n) _ = Ideal.Quotient.mk (heckeRelationIdeal D c n) 1
  rw [← map_mul, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨w, rfl⟩

theorem off_const {n : ℕ} (w : PlaceOutsideLevel D n) : ∀ᶠ m in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) w.1 := by
  refine Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite.2 (Set.Finite.subset
    (s := {m | m ≠ 0 ∧ ∃ i, PlaceLiesAbove w.1 (D.q i m)} ∪ {0}) ?_ ?_))
  · refine Set.Finite.union ?_ (Set.finite_singleton 0)
    have hu : ∀ v v' : RamanujanSelberg.Pl D.F, PlaceLiesAbove w.1 v → PlaceLiesAbove w.1 v' → v = v' := fun v v' => ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D
    rcases Set.eq_empty_or_nonempty {m | m ≠ 0 ∧ ∃ i, PlaceLiesAbove w.1 (D.q i m)} with he | ⟨m0, -, i0, h0⟩
    · rw [he]; exact Set.finite_empty
    · refine (Set.finite_singleton m0).subset ?_
      rintro m ⟨-, i, hi⟩
      exact congrArg Prod.snd (D.hq (a₁ := (i, m)) (a₂ := (i0, m0)) (hu _ _ hi h0))
  · intro m hm
    simp only [Set.mem_setOf_eq, not_not] at hm
    obtain ⟨v, hv | hv, h⟩ := hm
    · exact absurd ⟨v, Or.inl hv, h⟩ w.2
    · by_cases h0 : m = 0
      · exact Or.inr h0
      · simp only [Datum.AuxiliaryPlaceSet₂, h0, if_false] at hv
        obtain ⟨i, rfl⟩ := hv
        exact Or.inl ⟨h0, i, h⟩

theorem coefficients_contain_values_of_old_point (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (hμ : IsOfFinOrder χ.μ)
    (hold : IsOld χ φ) (hlev : ∀ n, χ.Lev n) (h : LimOf χ y fun _ => φ) (hy : ∀ t, y t ∈ Oof B c.Ep) :
    ContainsEigenvalues c χ φ := by
  obtain ⟨-, ⟨l, lsurj, hls⟩, hev, -⟩ := hS B D c
  obtain ⟨g, hg, -⟩ := (hev χ).1
  have hsc : ∀ a, g a ∈ Oof B c.Ep := fun a => by
    obtain ⟨s, rfl⟩ := lsurj a
    rw [← limit_levelwiseAlgebraMap hS hμ h hg ((hls s _).2 rfl)]; exact hy _
  refine ⟨fun n f hf t => ?_, fun w => ?_⟩
  swap
  · have := hg.2.1 (w, 1)
    rw [map_one, Units.val_one, mul_one] at this
    rw [← this]; exact hsc _
  obtain ⟨f', hf', hl⟩ := h
  induction t using mk_ind with
  | hs s => rw [show f (algebraMap _ _ s) = _ from ((hev χ).2 n (hlev n)).2 g _ hg hf.1 s]; exact hsc _
  | ha a b ha hb => rw [map_add]; exact add_mem ha hb
  | hm a x ha =>
    rw [map_mul]
    refine mul_mem ha ?_
    obtain ⟨w, hw⟩ : ∃ w : PlaceOutsideLevel D n, (∃ j, x = Sum.inl (w, j)) ∨ x = Sum.inr w := by
      rcases x with ⟨w, j⟩ | w
      · exact ⟨w, Or.inl ⟨j, rfl⟩⟩
      · exact ⟨w, Or.inr rfl⟩
    obtain ⟨a0, ha0⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hold.1 ⟨w.1, fun ⟨v, hv, h⟩ => w.2 ⟨v, Or.inl (by simpa [Datum.AuxiliaryPlaceSet₂] using hv), h⟩⟩
    let val : (Fin D.N ⊕ Unit) → Ql B.p := fun j => f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (j.elim (fun i => Sum.inl (w, i)) fun _ => Sum.inr w)))
    have key : ∀ j, val j ∈ Oof B c.Ep := fun j => by
      let t : bT D c := fun m => if hm : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) w.1 then
        AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (j.elim (fun i => Sum.inl (⟨w.1, hm⟩, i)) fun _ => Sum.inr ⟨w.1, hm⟩)) else 0
      have hev' : ∀ᶠ m in NatHyperfilter₂, f' m (t m) = val j := by
        filter_upwards [hf', off_const w] with m hm hmw
        have hi : ∀ i : Fin D.N, f' m (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (⟨w.1, hmw⟩, i)))) =
            f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i)))) := fun i => by
          rw [← inl_T, ← inl_T, hm.2.2 ⟨w.1, hmw⟩ _ a0 (Nat.succ_pos _) i.2 ha0, hf.2 w _ a0 (Nat.succ_pos _) i.2 ha0]
        show f' m (dite _ _ _) = _
        rw [dif_pos hmw]
        rcases j with i | -
        · exact hi i
        · have e1 := congrArg (f' m) (inl_inr (c := c) (⟨w.1, hmw⟩ : PlaceOutsideLevel D m))
          have e2 := congrArg f (inl_inr (c := c) w)
          rw [map_mul, map_one] at e1 e2
          rw [hi] at e1
          exact (left_inv_eq_right_inv (by rw [mul_comm]; exact e2) e1).symm
      rw [← tendsto_nhds_unique (hl t) (Tendsto.congr' (hev'.mono fun m hm => hm.symm) tendsto_const_nhds)]
      exact hy t
    rcases hw with ⟨j, rfl⟩ | rfl
    · exact key (Sum.inl j)
    · exact key (Sum.inr ())

end ArtinGaloisProofs.AnchorFamilyExistence
