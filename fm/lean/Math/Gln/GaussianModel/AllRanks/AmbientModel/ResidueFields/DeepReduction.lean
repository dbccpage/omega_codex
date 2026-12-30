import Gln.GaussianModel.AllRanks.AmbientModel.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.GeneralPlace

noncomputable section
namespace Grand.Residue
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Lin.Sub Filter Topology MeasureTheory
open RankTwoForms (testAt ValuedLimit PlaceLaw placesOf lossAt)
open Maass.Reduction.ValuationRanks.Valuations (ord)

theorem exists_typical {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {l : Filter ℕ} {P : α → Prop} {g : ℕ → α → ℝ} {b b' : ℝ}
    (p : ∀ᵐ x ∂μ, P x) (z : ∀ m x, 0 ≤ g m x) (i : ∀ m, Integrable (g m) μ) (le : ∀ᶠ m in l, ∫ x, g m x ∂μ ≤ b) (lt : b < b') :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (v : I → ℕ → α), (∀ j m, P (v j m)) ∧ (∀ j, ∀ᶠ m in l, g m (v j m) ≤ b') ∧
      ∀ {h : ℕ → α → ℝ} {Q : α → Prop} {c : ℝ}, (∀ m x, 0 ≤ h m x) → (∀ m, Integrable (h m) μ) → (∀ᶠ m in l, ∫ x, h m x ∂μ ≤ c) → (∀ᵐ x ∂μ, Q x) →
        ∀ᶠ j in 𝒰, ∃ C, ∀ᶠ m in l, h m (v j m) ≤ C ∧ Q (v j m) := by
  let I := {x : (ℕ → α → ℝ) × Set α // 0 ≤ x.1 ∧ (∀ m, Integrable (x.1 m) μ) ∧ (∃ c, ∀ᶠ m in l, ∫ a, x.1 m a ∂μ ≤ c) ∧ μ x.2 = 0}
  have : Nonempty I := ⟨(0, ∅), le_rfl, by simp, ⟨0, by simp⟩, by simp⟩
  have : IsDirectedOrder I := ⟨fun ⟨x, z, i, ⟨c, h⟩, n⟩ ⟨x', z', i', ⟨c', h'⟩, n'⟩ =>
    ⟨⟨(x.1 + x'.1, x.2 ∪ x'.2), add_nonneg z z', fun m => (i m).add (i' m),
      ⟨c + c', (h.and h').mono fun m h => (integral_add (i m) (i' m)).trans_le (add_le_add h.1 h.2)⟩, measure_union_null n n'⟩,
      ⟨le_add_of_nonneg_right z', Set.subset_union_left⟩, le_add_of_nonneg_left z, Set.subset_union_right⟩⟩
  have (j : I) : ∃ v : ℕ → α, (∀ m, v m ∉ j.1.2 ∧ P (v m)) ∧ ∃ C, ∀ᶠ m in l, g m (v m) ≤ b' ∧ j.1.1 m (v m) ≤ C := by
    obtain ⟨⟨h, N⟩, z', i', ⟨c, k⟩, n⟩ := j
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) c
    choose v a e using fun m => exists_notMem_null_le_integral ((i m).add ((i' m).mul_const δ)) (measure_union_null n (ae_iff.1 p))
    refine ⟨v, by simpa using a, b' / δ, ?_⟩
    filter_upwards [le, k] with m le k
    replace e := (e m).trans_eq ((integral_add (i m) ((i' m).mul_const δ)).trans (congrArg _ (integral_mul_const ..)))
    have o : 0 ≤ h m (v m) * δ := mul_nonneg (z' m _) d.le
    grw [k] at e; rw [le_div_iff₀ d]; dsimp at e ⊢; constructor <;> linarith [z m (v m)]
  choose v a C k using this
  refine ⟨I, .of atTop, v, fun j m => (a j m).2, fun j => (k j).mono fun _ h => h.1, fun {h Q c} z i le q => Ultrafilter.of_le _ ?_⟩
  filter_upwards [eventually_ge_atTop (α := I) ⟨(h, {x | ¬Q x}), z, i, ⟨c, le⟩, q⟩] with j l
  exact ⟨C j, (k j).mono fun m h => ⟨(l.1 m _).trans h.2, by_contra fun n => (a j m).1 (l.2 n)⟩⟩

variable {τ : Scale} {L : Lin} [World L] {ι : Type} [Finite ι] {𝒱 : Ultrafilter ℕ} {θ : ℝ}

def countAt (V : L.Div) (θ : ℝ) (X Y : L.Sub ι) (v : L.Place) : ℝ := rk X + rk Y - testAt V v θ (.fst + .snd : Mat (ι ⊕ ι) ι) (X.prod Y)

theorem countAt_nonneg (V θ) (X Y : L.Sub ι) (v) : 0 ≤ countAt V θ X Y v := sub_nonneg.2 ((RankTwoForms.testAt_le_rk ..).trans (rk_prod X Y).le)

theorem integrable_countAt (V θ) (X Y : L.Sub ι) (μ : Measure L.Place) [IsFiniteMeasure μ] : Integrable (countAt V θ X Y) μ :=
  (integrable_const _).sub (RankTwoForms.integrable_testAt ..)

theorem integral_countAt {V : L.Div} (o : PosDiv V) (p : 0 < θ) (X Y : L.Sub ι) : ∫ v, countAt V θ X Y v ∂placesOf V = rk (red (θ • V) X ⊓ red _ Y) := by
  have := (PlaceLaw.of o).isProbability
  have e := rk_map_red (o.smul p) (.fst + .snd) (X.prod Y)
  rw [map_smul, smul_eq_mul, ← (PlaceLaw.of o).integral_testAt p, Lax.map_prod, ← Lin.Sub.sup_eq_map] at e
  unfold countAt
  rw [integral_sub (integrable_const _) (RankTwoForms.integrable_testAt ..), ← e]
  simpa [sub_eq_iff_eq_add'] using (rk_sup_add_inf (red (θ • V) X) (red _ Y)).symm

section
variable {v : ℕ → L.Place}

theorem exists_tendsto_count {V} (A : ValuedLimit 𝒱 (fun _ => L) fun m => testAt V (v m)) (p : 0 < θ) (X Y : ℕ → L.Sub ι) :
    ∃ c, rk (A.lim X ⊓ A.lim Y) ≤ c ∧ Tendsto (fun m => countAt V θ (X m) (Y m) (v m)) 𝒱 (𝓝 c) := by
  have t := A.tendsto_test_lim (.fst + .snd) (fun m => (X m).prod (Y m)) p
  refine ⟨_, ?_, ((A.tendsto_rk X).add (A.tendsto_rk Y)).sub t⟩
  have := A.le_rk_map_iff.2 fun ε e => ⟨θ, p, (t.add_const ε).eventually_const_le (lt_add_of_pos_right _ e)⟩
  rw [show (A.lim fun m => (X m).prod (Y m)).map (.fst + .snd) = A.lim X ⊔ A.lim Y by simp [Lin.Sub.sup_eq_map]] at this
  linarith [rk_sup_add_inf (A.lim X) (A.lim Y)]

variable {𝓦 : Wide τ ℚ L} {w : Spot ℚ} (A : ValuedLimit 𝒱 (fun _ => L) fun m => testAt (𝓦.div w) (v m)) (o : ∀ m, 0 < ord (𝓦.div w) (v m))
  {f : ℕ → L.Map Unit Unit}
include o

theorem rk_domain {C} (h : ∀ᶠ m in 𝒱, Adic.HasSize 𝓦 w (f m) C) : 1 ≤ rk ((A.lim fun m => (f m).graph).map .fst) := A.le_rk_map_iff.2 fun ε e => by
  obtain ⟨θ, l, s⟩ := ((eventually_gt_atTop |C|).and (((tendsto_const_nhds (x := |C|)).div_atTop tendsto_id).eventually_le_const e)).exists
  have p := (abs_nonneg C).trans_lt l
  refine ⟨θ, p, h.mono fun m h => ?_⟩
  have : 0 ≤ 1 - |C| / θ := sub_nonneg.2 ((div_le_one p).2 l.le)
  grw [← RankTwoForms.mul_rkAt_le_testAt _ _ _ _ (abs_nonneg C) l, mul_comm _ |C|, ← (h.rkAt (RankTwoForms.hasOrder_ord (𝓦.div_nonneg w) (o m)) (o m) (abs_nonneg C)).1 (le_abs_self C), ← s]
  simp

theorem rk_range (h : ∀ C, ∀ᶠ m in 𝒱, Adic.HasSize 𝓦 w (f m) C) : rk ((A.lim fun m => (f m).graph).map .snd) ≤ 0 :=
  A.rk_map_le_iff.2 fun θ p ε e => (h (-(θ + 1))).mono fun m h => by
    grw [RankTwoForms.testAt_le_rkAt _ _ _ _ p.le, mul_comm, (h.rkAt (RankTwoForms.hasOrder_ord (𝓦.div_nonneg w) (o m)) (o m) p.le).2 (by simp)]; linarith

end

theorem exists_point [HasCopies L] (W : AllFields τ L) (p : Nat.Primes) {J : Type} [Fintype J] {ι : J → Type} [∀ j, Finite (ι j)] {a : J → ℝ}
    {X Y : ∀ j, ℕ → L.Sub (ι j)} {b b' : ℝ} (z : ∀ j, 0 ≤ a j) (pos : 0 < θ) (l : b < b')
    (h : ∀ᶠ m in atTop, ∑ j, a j * rk (red (θ • W.splitting.div p) (X j m) ⊓ red _ (Y j m)) ≤ b) :
    ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : IsRich k) (x : Point (FieldUltrapower (hyperfilter ℕ) L) k), IsDeep W.rat (some (Theta.ratPrimes p).1) x ∧
      (∀ {ι : Type} [Finite ι] {X Y : ℕ → L.Sub ι}, (∀ θ > (0 : ℝ), Tendsto (fun m => exc (red (θ • W.splitting.div p) (X m)) (red _ (Y m))) atTop (𝓝 0)) →
        x (ulim _ X) ≤ x (ulim _ Y)) ∧ ∑ j, a j * rk (x (ulim _ (X j)) ⊓ x (ulim _ (Y j))) ≤ b' := by
  set V := W.splitting.div p
  have o : PosDiv V := ⟨W.splitting.div_nonneg p, (W.splitting.divisorDegree_div p).symm ▸ one_pos⟩
  have law := PlaceLaw.of o
  have := law.isProbability
  have int (m j) := (integrable_countAt V θ (X j m) (Y j m) (placesOf V)).const_mul (a j)
  obtain ⟨I, 𝒰, v, reg, good, typ⟩ := exists_typical (l := hyperfilter ℕ) (g := fun m v => ∑ j, a j * countAt V θ (X j m) (Y j m) v) law.ae_ord_pos
    (fun _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (z j) (countAt_nonneg ..)) (fun m => integrable_finsetSum _ fun j _ => int m j)
    ((h.filter_mono Nat.hyperfilter_le_atTop).mono fun m h => by simpa only [integral_finsetSum _ fun j _ => int m j, integral_const_mul, integral_countAt o pos]) l
  have A (j) : ValuedLimit (hyperfilter ℕ) (fun _ => L) fun m => testAt V (v j m) := Nonempty.some <| by
    simpa only [mul_one] using (RankTwoForms.ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (V := fun _ => V)
      (fun _ => Reduction.ValuationRanks.Valuations.numbers p W.rat) (v j) (θ := fun _ => 1) (.of_forall fun m => ⟨reg j m, one_pos⟩)).nonempty
  let _ (j) := (A j).tensor
  let _ (j) := (A j).valued
  have lim {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : HasLim fun j => (A j).lim X := HasLim.point (X := fun _ => ulim _ X) fun j => (A j).point
  obtain ⟨x, q⟩ : ∃ x : Point (FieldUltrapower (hyperfilter ℕ) L) (FieldUltraproduct 𝒰 fun j => (A j).K), ∀ {ι : Type} [Finite ι] (X : ℕ → L.Sub ι),
    x (ulim _ X) = ulim 𝒰 fun j => (A j).lim X := ⟨.ulim 𝒰 fun j => (A j).point, fun _ => rfl⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, x, ⟨fun f X => ?_, fun {f C} h => ?_, fun {f} h => ?_⟩, fun {_ _ X Y} h => ?_, ?_⟩
  · refine Degrees.dense.induction (P := fun X : L.Sub _ => rk (X.map f) ≤ rk ((x (udiag _ L X)).map f))
      (fun X (b : Bdl X) => ?_) (isClosed_le (by fun_prop) (continuous_rk.comp ((continuous_map f).comp (x.continuous.comp (udiag _ L).continuous)))) X
    rw [← ulim_const_eq_ultrapowerDiagonal, q, ← ultralimit_map₂]
    refine le_rk_ultralimit ((typ (h := fun _ v => lossAt V v f X) (by simp) (fun _ => law.integrable_lossAt f X) (.of_forall fun _ => law.integral_lossAt_le f b)
      (law.ae_mul_loss_le f b)).mono fun j ⟨C, h⟩ => (A j).le_rk_map_iff.2 fun ε e => ?_)
    obtain ⟨t, p, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const e).eventually_ge_atTop C)).exists
    exact ⟨t, p, h.mono fun m h => sub_le_iff_le_add'.1 (le_of_mul_le_mul_left (((h.2 t).trans h.1).trans l) p)⟩
  · have : 1 ≤ rk ((x (ultralimitMap _ f).graph).map .fst) := by
      rw [← ultralimit_graph, q, ← ultralimit_map₂]; exact le_rk_ultralimit (.of_forall fun j => rk_domain (A j) (reg j) h)
    have e := rk_map_fst_add (x (ultralimitMap _ f).graph)
    rw [Spec.rk_eq, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at e
    exact x.exists_map (rk_eq_zero.1 (le_antisymm (by linarith) (rk_nonneg _)))
  · have : rk ((x (ultralimitMap _ f).graph).map .snd) ≤ 0 := by
      rw [← ultralimit_graph, q, ← ultralimit_map₂]; exact rk_ultralimit_le (.of_forall fun j => rk_range (A j) (reg j) h)
    have z := map_le_iff.1 (rk_eq_zero.1 (this.antisymm (rk_nonneg _))).le
    exact x.eq_of_le (fun x m => Lin.Map.mem_graph.2 (.symm (by simpa using z m))) (by simp)
  · obtain ⟨n, far, small⟩ := Scale.factorial.exists_slow fun n =>
      ((h (n + 1) (by positivity)).mono_left Nat.hyperfilter_le_atTop).eventually_le_const (u := 1 / (n + 1 : ℝ)) (by positivity)
    have e (t m w) : (testAt V w).exc t (X m) (Y m) = rk (X m) - countAt V t (X m) (Y m) w := by simp only [countAt, RankTwoForms.Tests.exc]; ring
    rw [q, q]
    refine ultralimit_mono₄ ((typ (h := fun m w => (testAt V w).exc (n m + 1) (X m) (Y m) * (n m + 1)) (c := 1) (fun _ _ => mul_nonneg (by simp) (by positivity))
      (fun m => ?_) (small.mono fun m h => ?_) law.ae_ord_pos).mono fun j ⟨C, h⟩ => (A j).lim_le_iff.2 fun t _ => ?_)
    · simp only [e]; exact ((integrable_const _).sub (integrable_countAt ..)).mul_const _
    · simp only [e]
      rw [integral_mul_const, integral_sub (integrable_const _) (integrable_countAt ..), integral_countAt o (by positivity), ← le_div_iff₀ (by positivity)]
      simpa [excess_eq_rank_sub_rank_inf₂] using h
    replace far := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp far).atTop_add (tendsto_const_nhds (x := 1))
    refine squeeze_zero' (by simp) ?_ ((tendsto_const_nhds (x := C)).div_atTop far)
    filter_upwards [h, far.eventually_ge_atTop t] with m h l
    exact le_trans (sub_le_sub_right (RankTwoForms.monotone_testAt _ _ _ _ l) _) ((le_div_iff₀ (n m).cast_add_one_pos).2 h.1)
  · simp only [q, ← ultralimit_inf]
    refine le_of_tendsto' (tendsto_finsetSum _ fun j _ => (tendsto_rk_ultralimit ..).const_mul (a j)) fun i => ?_
    choose c le t using fun j => exists_tendsto_count (A i) pos (X j) (Y j)
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (z j)).trans (le_of_tendsto (tendsto_finsetSum _ fun j _ => (t j).const_mul _) (good i))

end Grand.Residue
