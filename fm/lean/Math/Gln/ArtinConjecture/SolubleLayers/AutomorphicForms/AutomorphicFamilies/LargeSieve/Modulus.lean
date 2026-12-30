import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Defs
noncomputable section
open NumberField MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace Pointwise
namespace ArtinSoluble.X.Fr.LargeSieve₂.Modulus
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {T : Finset (RamanujanSelberg.Pl k)} {l l' : RamanujanSelberg.Pl k → Fin r → ℤ} {t t' : RamanujanSelberg.G k r} {v : RamanujanSelberg.Pl k}

theorem tri (u : AdelicUpperUnipotent k r) : u.1.val.BlockTriangular id ∧ ∀ i, u.1.val i i = 1 := ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq.le u.2

variable (k r) in
theorem exists_chart : ∃ U : (Fin r → Fin r → RamanujanSelberg.Ad k) → AdelicUpperUnipotent k r, Continuous U ∧ ∀ x u, U x = u ↔ ∀ i j, i < j → u.1.val i j = x i j := by
  let M (x : Fin r → Fin r → RamanujanSelberg.Ad k) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) := .of fun i j => if i < j then x i j else if i = j then 1 else 0
  have b (x) : (M x).BlockTriangular id := fun i j (h : j < i) => by simp [M, h.not_gt, h.ne']
  have o (x i) : M x i i = 1 := by simp [M]
  have d (x) : (M x).det = 1 := by simp [Matrix.det_of_upperTriangular (b x), o]
  have c : Continuous M := continuous_matrix fun i j => .if_const _ (continuous_apply_apply i j) continuous_const
  refine ⟨fun x => ⟨⟨M x, (M x).adjugate, by simp [Matrix.mul_adjugate, d], by simp [Matrix.adjugate_mul, d]⟩, Subgroup.subset_closure ⟨b x, o x⟩⟩,
    .subtype_mk (Units.continuous_iff.2 ⟨c, c.matrix_adjugate⟩) _, fun x u => ⟨?_, fun h => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩⟩
  · rintro rfl i j h; exact if_pos h
  · obtain a | rfl | a := lt_trichotomy i j
    exacts [(if_pos a).trans (h i j a).symm, (o x i).trans ((tri u).2 i).symm, (b x a).trans ((tri u).1 a).symm]

def val (v : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →* WithZero (Multiplicative ℤ) :=
  ⟨⟨fun x => Valued.v (x.2 v), map_one Valued.v⟩, fun x y => map_mul Valued.v (x.2 v) (y.2 v)⟩

theorem val_tor (h : IsTor T l t) (i) : val v (t.val i i) = WithZero.exp (-l v i) := h.val v i

theorem tor_mul (h : IsTor T l t) (g : RamanujanSelberg.G k r) (i j) : (t * g).val i j = t.val i i * g.val i j := by
  conv_lhs => rw [Units.val_mul, ← h.diag.diagonal_diag, Matrix.diagonal_mul]
  rfl

theorem entry (h : IsTor T l t) (h' : IsTor T l' t') (g : RamanujanSelberg.G k r) (i j) : g.val i j * t'.val j j = t.val i i * (t⁻¹ * g * t').val i j := by
  conv_rhs => rw [← tor_mul h, mul_assoc, mul_inv_cancel_left, Units.val_mul, ← h'.diag.diagonal_diag, Matrix.mul_diagonal]
  rfl

theorem val_le (h : IsTor T l t) (h' : IsTor T l' t') {g} (m : cpt v (t⁻¹ * g * t') ∈ RamanujanSelberg.KO v r) (i j) :
    val v (g.val i j) ≤ WithZero.exp (l' v j - l v i) := by
  rw [← neg_sub_neg, WithZero.exp_sub, le_div_iff₀ WithZero.exp_pos, ← val_tor h, ← val_tor h', ← map_mul, entry h h', map_mul]
  refine mul_le_of_le_one_right' (show Valued.v ((cpt v (t⁻¹ * g * t')).val i j) ≤ 1 from ?_)
  obtain ⟨y, e⟩ := m
  rw [← e]; exact (y.val i j).2

theorem le_of_mem (h : IsTor T l t) (h' : IsTor T l' t') (u : AdelicUpperUnipotent k r) (m : cpt v (t⁻¹ * u.1 * t') ∈ RamanujanSelberg.KO v r) : l v ≤ l' v := fun i => by
  have := val_le h h' m i i
  rwa [(tri u).2, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp, sub_nonneg] at this

theorem eq_one (x w : AdelicUpperUnipotent k r) (h : ∀ i j, i < j → w.1.val i j = (x * w).1.val i j - x.1.val i j → w.1.val i j = 0) : w = 1 := by
  refine Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => show (w.1.val - 1) i j = 0 from ?_)))
  induction i using WellFoundedGT.induction with | _ i ih
  obtain a | rfl | a := lt_trichotomy i j
  · have : (x.1.val * (w.1.val - 1)) i j = x.1.val i i * (w.1.val - 1) i j := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_eq_single i fun m n => n.lt_or_gt.elim (fun n => by rw [(tri x).1 n, zero_mul]) fun n => by rw [ih m n, mul_zero]
    have e : (w.1.val - 1) i j = w.1.val i j := by simp [a.ne]
    rw [(tri x).2, one_mul, e, mul_sub_one] at this
    exact e.trans (h i j a this.symm)
  · simp [(tri w).2]
  · simp [(tri w).1 a, a.ne']

def exponentDifferenceIdeal (T : Finset (RamanujanSelberg.Pl k)) (l : RamanujanSelberg.Pl k → Fin r → ℤ) (i j : Fin r) : Ideal (𝓞 k) := ∏ v ∈ T, v.asIdeal ^ (l v i - l v j).toNat

theorem q_pos (v : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q v := SymplecticTransfer.residueCard_pos₃ v

theorem card_eq (anti : ∀ v, Antitone (l v)) : (Nat.card (∀ i j, 𝓞 k ⧸ exponentDifferenceIdeal T l i j) : ℝ) = ‖∏ v ∈ T, dl v (-1 / 2) (l v)‖ ^ 2 := by
  have (i j : Fin r) : (Nat.card (𝓞 k ⧸ exponentDifferenceIdeal T l i j) : ℝ) = ∏ v ∈ T, RamanujanSelberg.q v ^ (l v i - l v j).toNat := by
    change (Ideal.absNorm (exponentDifferenceIdeal T l i j) : ℝ) = _; simp [exponentDifferenceIdeal, RamanujanSelberg.q]
  simp only [Nat.card_pi, Nat.cast_prod, this, Finset.prod_comm (t := T), norm_prod, ← Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [dl, Complex.norm_of_nonneg (Real.rpow_nonneg (q_pos v).le _), ← Real.rpow_mul_natCast (q_pos v).le, ← Real.rpow_natCast]
  have e (i j) : ((l v i - l v j).toNat : ℤ) = (if i < j then l v i else 0) - if i < j then l v j else 0 := by
    have := @anti v i j; have := @anti v j i; omega
  have : ((∑ i, ∑ j, (l v i - l v j).toNat : ℕ) : ℤ) = ∑ i : Fin r, (r - 1 - 2 * i.val) * l v i := by
    simp only [Nat.cast_sum, e, Finset.sum_sub_distrib]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul, ← sub_mul]
    congr 1; omega
  rw [← Int.cast_natCast, this]
  congr 1; push_cast; ring

theorem card_pos : 0 < Nat.card (∀ i j, 𝓞 k ⧸ exponentDifferenceIdeal T l i j) := by
  have (i j : Fin r) := (exponentDifferenceIdeal T l i j).finiteQuotientOfFreeOfNeBot (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot)
  exact Nat.card_pos

def fin (a : 𝓞 k) : RamanujanSelberg.Ad k := (1, (algebraMap k (RamanujanSelberg.Ad k) a).2)

theorem val_fin (a : 𝓞 k) : val v (fin a) = v.intValuation a :=
  (v.valuedAdicCompletion_eq_valuation' (a : k)).trans (v.valuation_of_algebraMap a)

theorem val_sub (a b : 𝓞 k) : val v (fin a - fin b) = v.intValuation (a - b) :=
  (congrArg (val v) (map_sub (algebraMap k (RamanujanSelberg.Ad k)) (a : k) (b : k)).symm).trans (val_fin (v := v) (a - b))

variable (k) in
theorem exists_box : ∃ E : Set (RamanujanSelberg.Ad k), IsCompact E ∧ ∀ x : RamanujanSelberg.Ad k, x.1 = 1 → (∀ v, val v x ≤ 1) → x ∈ E := by
  let j (y : ∀ v : RamanujanSelberg.Pl k, v.adicCompletionIntegers k) : RamanujanSelberg.Ad k :=
    (1, RestrictedProduct.structureMap (fun v : RamanujanSelberg.Pl k => v.adicCompletion k) (fun v => v.adicCompletionIntegers k) .cofinite y)
  have c : Continuous j := continuous_const.prodMk RestrictedProduct.isEmbedding_structureMap.continuous
  exact ⟨_, isCompact_range c, fun x a b => ⟨fun v => ⟨x.2 v, b v⟩, Prod.ext a.symm rfl⟩⟩

theorem pack (Z : Fix k r) {Ω : Set (RamanujanSelberg.G k r)} (hΩ : IsCompact Ω) : ∃ C ≠ ⊤, ∀ T l (t : RamanujanSelberg.G k r), IsTor T l t → (∀ v, Antitone (l v)) →
    ∀ A : Set (AdelicUpperUnipotent k r), IsOpen A → (∀ u ∈ A, t⁻¹ * u.1 * t ∈ Ω ∧ ∀ v ∈ T, cpt v (t⁻¹ * u.1 * t) ∈ RamanujanSelberg.KO v r) →
      Nat.card (∀ i j, 𝓞 k ⧸ exponentDifferenceIdeal T l i j) * Z.μU A ≤ C := by
  have := Z.hU.1
  have := Z.hU.2
  have : SMulInvariantMeasure (AdelicUpperUnipotent k r) (AdelicUpperUnipotent k r) Z.μU := ⟨fun a s _ => measure_preimage_mul Z.μU a s⟩
  obtain ⟨U, cU, hU⟩ := exists_chart k r
  obtain ⟨E, cE, hE⟩ := exists_box k
  have cB := isCompact_pi_infinite fun _ : Fin r => isCompact_pi_infinite fun _ : Fin r => cE
  have cv : Continuous fun g : RamanujanSelberg.G k r => g.val := Units.continuous_val
  have cΩ := hΩ.image (f := fun g i j => g.val i j) cv
  refine ⟨_, ((cB.image cU).mul ((cB.mul cΩ).image cU)).measure_ne_top (μ := Z.μU), fun T l t ht anti A oA hA => ?_⟩
  have := Nat.finite_of_card_ne_zero (card_pos (T := T) (l := l)).ne'
  let x (c : ∀ i j, 𝓞 k ⧸ exponentDifferenceIdeal T l i j) := U fun i j => fin (c i j).out
  have hx (c) : ∀ i j, i < j → (x c).1.val i j = fin (c i j).out := (hU _ _).1 rfl
  refine le_of_eq_of_le ?_ (measure_mono (s := ⋃ c, x c • A) (Set.iUnion_subset fun c => ?_))
  · rw [measure_iUnion _ fun c => (oA.smul _).measurableSet]
    · simp only [measure_smul, ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    refine fun c d ne => Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e : x d * b = x c * a⟩
    replace e : x c * (a * b⁻¹) = x d := by rw [← mul_assoc, ← e, mul_inv_cancel_right]
    have m (v) (hv : v ∈ T) : cpt v (t⁻¹ * (a * b⁻¹).1 * t) ∈ RamanujanSelberg.KO v r := by
      simpa [mul_assoc] using mul_mem ((hA a ha).2 v hv) (inv_mem ((hA b hb).2 v hv))
    generalize a * b⁻¹ = w at e m
    have key (i j) (h : i < j → w.1.val i j = (x d).1.val i j - (x c).1.val i j) : d i j = c i j := by
      rw [← Ideal.Quotient.mk_out (c i j), ← Ideal.Quotient.mk_out (d i j), Ideal.Quotient.eq, ← Ideal.dvd_span_singleton]
      refine Finset.prod_dvd_of_coprime (fun v _ v' _ n => (v.isCoprime_of_ne v' n).pow) fun v hv => ?_
      obtain lt | le := lt_or_ge i j
      · rw [← v.intValuation_le_pow_iff_dvd, ← val_sub, ← hx _ _ _ lt, ← hx _ _ _ lt, ← h lt, Int.toNat_sub_of_le (anti v lt.le), neg_sub]
        exact val_le ht ht (m v hv) i j
      · rw [Int.toNat_eq_zero.2 (sub_nonpos.2 (anti v le)), pow_zero]; exact one_dvd _
    obtain rfl := eq_one (x c) w fun i j lt h => by
      rw [e] at h; rw [h, hx _ _ _ lt, hx _ _ _ lt, key i j fun _ => h, sub_self]
    exact ne.symm (funext₂ fun i j => key i j fun lt => by rw [← e, mul_one, sub_self]; exact Matrix.one_apply_ne lt.ne)
  rintro _ ⟨a, ha, rfl⟩
  have inv (j) : t.val j j * t⁻¹.val j j = 1 := by rw [← tor_mul ht, mul_inv_cancel]; exact Matrix.one_apply_eq j
  refine Set.mul_mem_mul ⟨fun i j => fin (c i j).out, fun i j => hE _ rfl fun v => (val_fin _).trans_le (v.intValuation_le_one _), rfl⟩
    ⟨_, Set.mul_mem_mul (a := fun i j => t.val i i * t⁻¹.val (max i j) (max i j)) (fun i j => hE _ ?_ fun v => ?_) ⟨_, (hA a ha).1, rfl⟩, (hU _ _).2 fun i j lt => ?_⟩
  · exact (congrArg (· * (t⁻¹.val (max i j) (max i j)).1) ((ht.arch i).trans (ht.arch (max i j)).symm)).trans (congrArg Prod.fst (inv _))
  · rw [← map_one (val v), ← inv (max i j)]
    simp only [map_mul, val_tor ht]
    exact mul_le_mul' (WithZero.exp_le_exp.2 (neg_le_neg (anti v (le_max_left i j)))) le_rfl
  · simp only [Pi.mul_apply, max_eq_right lt.le]
    rw [mul_right_comm, ← entry ht ht, mul_assoc, inv, mul_one]

theorem norm_le (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {h : RamanujanSelberg.G k r → ℂ} (hh : IsTest Sg h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (a : Fin n → ℂ) (l : Fin n → RamanujanSelberg.Pl k → Fin r → ℤ) (t : Fin n → RamanujanSelberg.G k r) (f : RamanujanSelberg.G k r → ℂ),
      Disjoint T Sg → Function.Injective l → (∀ i v, Antitone (l i v)) → (∀ i, IsTor T (l i) (t i)) →
      (∀ x, f x = ∑ i, a i * (∏ v ∈ T, dl v (-1 / 2) (l i v)) * h ((t i)⁻¹ * x)) →
      ‖∫ g, (∫ u, f (u.1⁻¹ * g) * Z.χ u.1 ∂Z.μU) * star (f g) ∂Z.μ‖ ≤ C * ∑ i, ‖a i‖ ^ 2 := by
  obtain ⟨C, top, hC⟩ := pack Z (IsCompact.mul hh.supp (IsCompact.inv hh.supp))
  obtain ⟨M, hM⟩ := hh.supp.exists_bound_of_continuous hh.cont
  have M0 := (norm_nonneg _).trans (hM 1)
  refine ⟨M * C.toReal * ∫ g, ‖h g‖ ∂Z.μ, by positivity, fun T n a l t f dj inj anti ht hf => ?_⟩
  have int (i) (_ : i ∈ Finset.univ) := (((hh.cont.integrable_of_hasCompactSupport (μ := Z.μ) hh.supp).norm.comp_mul_left (t i)⁻¹).const_mul
    (M * C.toReal)).mul_const (‖a i‖ ^ 2)
  refine (norm_integral_le_of_norm_le (integrable_finset_sum _ int) (.of_forall fun g => ?_)).trans_eq ?_; swap
  · simp only [integral_finset_sum _ int, integral_mul_const, integral_const_mul, integral_mul_left_eq_self (μ := Z.μ) (‖h ·‖), Finset.mul_sum]
  rw [norm_mul, norm_star, ← norm_mul, hf g, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  by_cases z : h ((t i)⁻¹ * g) = 0
  · simp only [z, mul_zero, norm_zero, zero_mul, le_refl]
  have m (j) (u : AdelicUpperUnipotent k r) (y : h ((t j)⁻¹ * (u.1⁻¹ * g)) ≠ 0) (v) (hv : v ∈ T) : cpt v ((t i)⁻¹ * u.1 * t j) ∈ RamanujanSelberg.KO v r := by
    have := (hh.unit v (Finset.disjoint_left.1 dj hv)).2
    simpa [mul_assoc] using mul_mem (this _ z) (inv_mem (this _ y))
  have one (u : AdelicUpperUnipotent k r) := (hf (u.1⁻¹ * g)).trans <| Fintype.sum_eq_single i fun j ne => mul_eq_zero_of_right _ <| by
    refine by_contra fun y => ne (inj (funext fun v => ?_))
    by_cases hv : v ∈ T
    · exact (le_of_mem (ht i) (ht j) u (m j u y v hv)).antisymm' (le_of_mem (ht j) (ht i) u⁻¹ (by simpa [mul_assoc] using inv_mem (m j u y v hv)))
    · rw [(ht i).off v hv, (ht j).off v hv]
  let A := {u : AdelicUpperUnipotent k r | h ((t i)⁻¹ * (u.1⁻¹ * g)) ≠ 0}
  have le := hC T _ _ (ht i) (anti i) A (hh.cont.comp (continuous_const.mul (continuous_subtype_val.inv.mul continuous_const))).isOpen_support
    fun u y => ⟨⟨_, subset_tsupport _ z, _, Set.inv_mem_inv.2 (subset_tsupport h y), by simp [mul_assoc]⟩, m i u y⟩
  have lt := ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top top le) (Nat.cast_ne_zero.2 card_pos.ne')
  replace le := ENNReal.toReal_mono top le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, card_eq (anti i)] at le
  generalize ∏ v ∈ T, dl v (-1 / 2) (l i v) = d at one le ⊢
  have : ‖∫ u, f (u.1⁻¹ * g) * Z.χ u.1 ∂Z.μU‖ ≤ ‖a i * d‖ * M * (Z.μU A).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun u y => by rw [one, not_not.1 y, mul_zero, zero_mul]]
    refine norm_setIntegral_le_of_norm_le_const lt fun u _ => ?_
    rw [norm_mul, A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace.norm_χ, mul_one, one, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  grw [norm_mul, this, ← le]
  simp only [norm_mul]
  exact le_of_eq (by ring)

end ArtinSoluble.X.Fr.LargeSieve₂.Modulus
