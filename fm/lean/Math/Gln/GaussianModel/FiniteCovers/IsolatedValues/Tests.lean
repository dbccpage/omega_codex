import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkedCombs
import Gln.GaussianModel.FiniteCovers.Probes.Zeros

noncomputable section
namespace FiniteCoverTheory.Isolation.Comb
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Probes Set Real MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (c : Comb) {Q R ξ : ℝ} {E : Finset Nat.Primes}

abbrev w : ℕ := 2 * c.b + 2

instance : Nonempty (Fin c.J) := not_isEmpty_iff.1 fun _ => by have := c.total; simp at this; have := c.two_le; omega

theorem w_le : (c.w : ℝ) ≤ 3 * c.b := by have := c.two_le; exact_mod_cast (by omega : 2 * c.b + 2 ≤ 3 * c.b)

theorem pow_mul_tol_le {i j : ℕ} (l : i + j ≤ 8) : c.b ^ i * toleranceBound c.b ≤ ((c.b : ℝ) ^ j)⁻¹ := by
  have b := c.b_pos
  rw [toleranceBound, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀' (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast b) l

def IsNegligiblePrimeSet (E : Finset Nat.Primes) (ξ : ℝ) : Prop := (∀ i, c.h i * ∑ q ∈ E, log q / q ≤ (c.b : ℝ)⁻¹) ∨ E.card ≤ 2 * exp (ξ / 2)

structure IsBoundedMarkedComb (m : Fin c.J → Mark P) (t : c.Thresholds) (Q R h ξ : ℝ) : Prop where
  bounded : c.Bounded Q
  thin : ∃ s : Finset (Fin c.J), (∀ i, m i ≠ c.free → i ∈ s) ∧ h * s.card ≤ toleranceBound c.b
  mem : h ∈ Ioc 0 1
  mass : Q⁻¹ ≤ h * c.ℓ
  probe : P.IsTestProfile (strip h ξ c.ℓ) ξ (toleranceBound c.b)
  one_le : 1 ≤ R
  cost : NearBoundedHeightSubbundle R (Q⁻¹ ^ 10) ((c.marking m t).poly c.w)

variable {c} {m : Fin c.J → Mark P} {t : c.Thresholds} {i : Fin c.J}

theorem IsNegligiblePrimeSet.exists_le (f : c.IsNegligiblePrimeSet E ξ) (B : c.Bounded Q) (l : 24 * log Q ≤ ξ) :
    ∃ H ∈ Icc 0 Q, (∀ i, c.h i ≤ H) ∧ H * ∑ q ∈ E with ξ - 2 * log Q ≤ log q.1, log q / q ≤ (c.b : ℝ)⁻¹ := by
  obtain ⟨i, h⟩ := Finite.exists_max c.h
  have p := B.pos
  refine ⟨c.h i, ⟨(c.h_pos i).le, (B.h i).2⟩, h, ?_⟩
  rcases f with f | f
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity) (c.h_pos i).le).trans (f i)
  have a : ∀ q ∈ E.filter fun q => ξ - 2 * log Q ≤ log q.1, log q.1 / q.1 ≤ 4 * exp (-(3 / 4) * (ξ - 2 * log Q)) := fun q k => by
    have q0 : (0 : ℝ) < q.1 := by exact_mod_cast q.2.pos
    rw [div_le_iff₀ q0]
    calc _ ≤ 4 * exp (log q.1 / 4) := by linarith [add_one_le_exp (log q.1 / 4)]
      _ ≤ 4 * exp (-(3 / 4) * (ξ - 2 * log Q) + log q.1) := by gcongr; linarith [(Finset.mem_filter.1 k).2]
      _ = _ := by rw [exp_add, exp_log q0, mul_assoc]
  calc _ ≤ Q * (2 * exp (ξ / 2) * (4 * exp (-(3 / 4) * (ξ - 2 * log Q)))) := by
        refine mul_le_mul (B.h i).2 ((Finset.sum_le_card_nsmul _ _ _ a).trans ?_) (by positivity) p.le
        rw [nsmul_eq_mul]; gcongr; exact le_trans (by exact_mod_cast Finset.card_filter_le ..) f
    _ = 8 * Q * exp (ξ / 2 + -(3 / 4) * (ξ - 2 * log Q)) := by rw [exp_add]; ring
    _ ≤ Q ^ 2 * Q * exp (-log (Q ^ 4)) := by
        gcongr
        · nlinarith [B.large]
        · rw [log_pow]; push_cast; linarith [B.one_le_log]
    _ = Q⁻¹ := by rw [exp_neg, exp_log (by positivity)]; field_simp
    _ ≤ _ := inv_anti₀ c.b_pos (by linarith [B.b, c.b_pos])

theorem nearBdl_poly {C : ℕ} (p : 0 < Q) (h : ∀ j, m j ≠ c.free → (m j).IsStepwiseBoundedMark C Q ∧ Bounds Q c.w (c.h j) (c.ξ j) c.ℓ) :
    NearBoundedHeightSubbundle (c.J * Q ^ C) (c.J * Q⁻¹) ((c.marking m t).poly c.w) := by
  rw [poly_eq le_rfl]
  refine (NearBoundedHeightSubbundle.finsetInf (R := Q ^ C) (ε := Q⁻¹) fun j _ => ?_).mono (by simp) (by simp)
  by_cases e : m j = c.free
  · simp only [e, free_apply, (c.fibred_tooth P j (w := c.w) (by simp)).cellwise_const, top_sup_eq]
    exact .of_isBundle_of_height_le (Class.top _) (Degrees.ht_top.trans_le (by positivity)) (by positivity)
  · exact (h j e).1.step (h j e).2 _

theorem lean_const (e : m i = c.free) {x : Mark P} {a : ℝ} (h : x.y = fun _ => Flag.const a) : c.lean c.w (c.marking m t) i x = 0 := by
  have F := c.fibred_tooth P i (w := c.w) (by simp)
  rw [lean, h, F.cellFlag_const, Flag.map_const, bar, const_comp, pair_const_right, mean_const, F.rk_jets_top (c.mass_tooth_pos i),
    (c.free_tooth e le_rfl).mean_on (c.mass_tooth_pos i)]
  ring

theorem abs_lean_sub_le {x : Mark P} (h : ∀ z, IsNormal (x.y z)) (n : ∀ z, ‖x.y z‖ ≤ 1) (hb : 100 ≤ c.b) :
    |c.lean c.w (c.marking m t) i x - pair ((c.marking m t).on c.w (c.tooth i)) (cellFlag (P.K c.w) (c.tooth i) x.y)| ≤ 2 / c.b := by
  have F := c.fibred_tooth P i (w := c.w) (by simp)
  have k : CellIn P.IsSubspaceOfW fun z => bar c.b (x.y z) := ⟨x.stepwise.comp _, fun z => Flag.In.comp (x.inW z) (isLat_class _) _⟩
  have e : cellFlag (P.K c.w) (c.tooth i) (fun z => bar c.b (x.y z)) = bar c.b (cellFlag (P.K c.w) (c.tooth i) x.y) := F.cellFlag_comp x.cellIn _
  have p := (tolerance_pos₂ (b := c.b) (by omega)).le
  rw [lean, ← e, F.mean_cellFlag k]
  simp only [(h _).mean_bar, meanOver_const (c.mass_tooth_pos i), mul_zero, sub_zero, Flag.pair_comm ((c.marking m t).on _ _)]
  refine (abs_pair_sub_le ..).trans ((mul_le_mul (F.d2_cellFlag_le k x.cellIn p (.of_forall fun z _ => (h z).d2_bar_le (n z) hb))
    (Marking.norm_on_le ..) (by simp) p).trans ?_)
  rw [marking_ψ, mass_profile]
  linear_combination 2 * c.pow_mul_tol_le (i := 1) (j := 1) (by simp)

theorem passed (rate : HasRate P.D P.θ) : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃m : Fin c.J → Mark P⦄ ⦃t Q R h ξ E⦄ ⦃τ : Z → L.SubspaceFlag⦄, c.IsBoundedMarkedComb m t Q R h ξ →
    R * Q ^ C ≤ exp ξ → c.IsNegligiblePrimeSet E ξ → CellIn P.IsSubspaceOfW τ → (∀ z, (τ z).mean = 0) → (∀ z, ‖τ z‖ ≤ 1) →
    P.TruncatedHeightBoundPrice c.w (strip h ξ c.ℓ) (c.b ^ 2) (1 / c.b ^ 2 + 2 * c.b ^ 2 * c.ℓ) (cellFlag (P.K c.w) (strip h ξ c.ℓ) τ) →
    (∀ q ∈ P.good, q ∉ E → ∀ θ, IsConj (P.cls q) θ → ∀ z j, m j ≠ c.free → Z.pos z ∈ c.interval j → Z.pos (z * θ) ∈ Ioo ξ (ξ + c.ℓ) →
      ∀ x, -(τ (z * θ)).meanOn ((m j).y z x) ≤ 150 / c.b ^ 4) →
    -(C / c.b) ≤ pair ((c.marking m t).on c.w (strip h ξ c.ℓ)) (cellFlag (P.K c.w) (strip h ξ c.ℓ) τ) := by
  obtain ⟨C, H⟩ := P.zeros rate
  refine ⟨462 * C + 24, fun c m t Q R h ξ E τ T far few cell mean norm price silent => ?_⟩
  have B := T.bounded
  have p := B.pos
  have b := c.b_pos
  have one : 1 ≤ Q := by linarith [B.large]
  have pw {n} (l : n ≤ 462 * C + 24) : R * Q ^ n ≤ exp ξ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one l) (by linarith [T.one_le])).trans far
  have high : 24 * log Q ≤ ξ := by
    simpa using log_le_log (by positivity) ((le_mul_of_one_le_left (by positivity) T.one_le).trans (pw (n := 24) (by omega)))
  obtain ⟨h₁, mem, le, light⟩ := few.exists_le B high
  obtain ⟨s, f, thin⟩ := T.thin
  have ms : mass (strip h ξ c.ℓ : Z → ℝ) = h * c.ℓ := by rw [FiniteCoverTheory.Cells.mass_strip (by linarith [c.ℓ_pos])]; ring
  have pos {z : Z} (k : strip h ξ c.ℓ z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + c.ℓ) := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' _) k
  have pr : (c.marking m t).Probed c.w (strip h ξ c.ℓ) ξ (toleranceBound c.b) Q R :=
    { free := B.free T.probe.profile (fun z k => by linarith [(pos k).1, B.one_le_log])
        (by rw [ms]; push_cast; nlinarith [T.mem.2, c.ℓ_le_half, c.ℓ_pos])
      probe := T.probe, width := by simpa [mass_profile] using B.b, le_mass := ms ▸ T.mass, one_le := T.one_le, cost := T.cost }
  refine le_trans ?_ (H (δ := 150 / c.b ^ 4) (B := 1) (E.filter fun q => ξ - 2 * log Q ≤ log q.1) pr
    (B.combed_on s f le_rfl T.mem.1.le thin (fun u => (variation_strip T.mem.1.le _ _ u).trans ?_) le mem) (pw (by omega)) (by positivity) cell price
    (by positivity) zero_le_one fun q g θ conj => .of_forall fun z k marked => ?_)
  · have a := c.pow_mul_tol_le (i := 2) (j := 2) (by simp)
    have a' : ((c.b : ℝ) ^ 4)⁻¹ ≤ ((c.b : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast b) (by simp))
    have l := mul_le_mul_of_nonneg_left c.ℓ_le (sq_nonneg (c.b : ℝ))
    have := c.ℓ_pos
    have := tolerance_pos₂ (b := c.b) (by exact_mod_cast b)
    rw [neg_le_neg_iff, one_mul]
    calc _ ≤ C * (3 * c.b) * (154 / c.b ^ 2) + 24 * (c.b : ℝ)⁻¹ :=
          add_le_add (mul_le_mul (by gcongr; exact c.w_le) (by linear_combination 150 * a' + 3 * a + 2 * l) (by positivity) (by positivity))
            (light.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
      _ = _ := by push_cast; field_simp; ring
  · rw [← mul_assoc]; gcongr; linarith [T.mem.2, B.large]
  · obtain ⟨j, i, n⟩ := exists_of_marked marked
    rw [mean, zero_sub]
    split_ifs with e
    · exact (neg_le_abs _).trans ((abs_meanOn_le ..).trans ((mul_le_of_le_one_left (sqrt_nonneg _) (norm _)).trans (by simpa using rk_le_one _)))
    refine silent q g (fun a => e (Finset.mem_filter.2 ⟨a, ?_⟩)) θ conj z j n i (pos k) _ |>.trans_eq' (by rw [marking_N i])
    obtain ⟨y, rfl⟩ := isConj_iff.1 conj
    have := (pos k).1
    simp only [Z.pos_mul, Z.pos_inv, P.pos_cls] at this
    linarith [(abs_le.1 (B.abs_pos_le marked.1)).2]

end FiniteCoverTheory.Isolation.Comb
