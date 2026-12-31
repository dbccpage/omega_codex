import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.ShortestVectorDivisor
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.LinearRecurrenceDecay

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.Limit FormsAsCovers.Tests Set Real Filter Topology
variable {n : ℕ} {P₀ P : Type} [Divisors P₀] {c : P₀ → Chain n} {f : P → P₀} {𝒱 : PointedCone ℝ (P → ℝ)} {h D : P₀ → ℝ} {R ρ w w' B : ℝ} {Y : Space P}

omit [Divisors P₀] in
theorem Short.misses (s : Short c R D) (v : Bounds 𝒱 fun p => c (f p)) (l : R ≤ w) (hw : 0 < w') :
    ∃ V ∈ 𝒱, ∀ p, InTube (c (f p)) w w' → D (f p) ≤ V p := by
  obtain ⟨N, w₀, ⟨pos, le⟩, C, hC, s⟩ := s
  obtain ⟨V, a, dwell⟩ := v.dwell N pos hw
  obtain ⟨Z, b, fib⟩ := v.fibre one_ne_zero
  have hR := pos.trans_le le
  have log := log_nonneg ((one_le_div hR).2 l)
  refine ⟨_, 𝒱.smul_mem hC (add_mem a (𝒱.smul_mem (add_nonneg log zero_le_one) b)), fun p ⟨r, x, y⟩ => ?_⟩
  obtain ⟨A⟩ : Nonempty (Atoms (c (f p)) N) := inferInstance
  have z := (c (f p)).z_nonneg
  have : (c (f p)).z ≤ Z p := by simpa [fibre] using fib p
  have max : max (A.stop w₀ - A.stop R) 0 ≤ V p + (c (f p)).z * Real.log (w / R) :=
    max_le (by linarith [dwell p A r x.atomic y, x.lt A, le_stop A hR l le_rfl]) (add_nonneg (v.nonneg a p) (by positivity))
  refine (s _ A).trans (mul_le_mul_of_nonneg_left ?_ hC)
  dsimp
  nlinarith

variable (c f 𝒱) in
structure IsSplit (h : P₀ → ℝ) (R ρ : ℝ) (E : Fin 3 → P₀ → ℝ) : Prop where
  nonneg (i) : 0 ≤ E i
  le (p) : h p ≤ ∑ i, E i p
  first : Short c R (E 0)
  second : Short (fun p => (c p).mirror) R (E 1)
  rest : ∀ w ∈ Icc ρ⁻¹ ρ, ∀ w' ∈ Icc ρ⁻¹ ρ, ∃ V ∈ 𝒱, ∀ p, InTube (c (f p)) w w' → E 2 (f p) ≤ V p

theorem domLE_inv_pow_smul_majorant (l : 1 ≤ R) (k : ℕ) : DominatedSizeLE ((R ^ k)⁻¹ • majorant : P₀ → ℝ) 1 :=
  ((isConvex_majorant.dominatedSizeLE_of_sizeLE sizeLE_majorant).const_mul (R ^ k)⁻¹).mono (by rw [mul_one, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ l))

theorem exists_split (U : HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f)) (m : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, ∀ᶠ R : ℝ in atTop, ∃ E, IsSplit c f 𝒱 (h - (R ^ k)⁻¹ • majorant) R (R ^ m) E ∧ ∀ i, DominatedSizeLE (E i) (R ^ K) := by
  obtain ⟨ι, s, φ, ψ, le⟩ := on
  obtain ⟨M, d⟩ := d.choose_spec.exists_dominatedSizeLE
  obtain ⟨N, ne, K, first⟩ := exists_short U s φ m
  obtain ⟨N', ne', K', second⟩ := exists_short (units_mirror U) s ψ m
  obtain ⟨Z, hZ, fib⟩ := v.first.fibre ne
  obtain ⟨Z', hZ', fib'⟩ := v.second.fibre ne'
  obtain ⟨L, l₁, l₂, l₃⟩ := ((eventually_le_pow (· ^ K)).and ((eventually_le_pow (· ^ K')).and (eventually_le_pow fun R => 3 * (M + 1 + R ^ K + R ^ K' + 0)))).exists
  refine ⟨L, fun k => ?_⟩
  filter_upwards [first k, second k, eventually_ge_atTop 2] with R ⟨D, pos, dom, short, C, hC, sum⟩ ⟨D', pos', dom', short', C', hC', sum'⟩ two
  refine ⟨![D, D', fun p => max (h p - (R ^ k)⁻¹ * majorant p - D p - D' p) 0], ⟨fun i => ?_, fun p => ?_, short, short', fun w a w' b => ?_⟩, fun i => ?_⟩
  · fin_cases i
    exacts [pos, pos', fun _ => le_max_right ..]
  · simp [Fin.sum_univ_three]
    linarith [le_max_left (h p - (R ^ k)⁻¹ * majorant p - D p - D' p) 0]
  · obtain ⟨V, hV, le⟩ := le w (lt_of_lt_of_le (by positivity) a.1) w' (lt_of_lt_of_le (by positivity) b.1)
    have mem := add_mem hV (add_mem (𝒱.smul_mem hC hZ) (𝒱.smul_mem hC' hZ'))
    refine ⟨_, mem, fun p ⟨r, x, y⟩ => max_le ?_ (v.first.nonneg mem p)⟩
    have le := le p r x y
    dsimp at le ⊢
    nlinarith [fib p, fib' p, sum _ w a r x, sum' _ w' b _ y]
  fin_cases i
  exacts [dom.mono (l₁ R two), dom'.mono (l₂ R two), ((((d.sub (domLE_inv_pow_smul_majorant (by linarith) k)).sub dom).sub dom').max (.zero le_rfl)).mono (l₃ R two)]

variable (hY : ∀ u, IsConvex u → u ∘ f ∈ Y.Convex)
include hY

theorem dominates {H} (d : Dominates H h) : Y.Dominates (H ∘ f) (h ∘ f) := ⟨hY _ d.1, hY _ d.2⟩

theorem eventually_dom {u : ℕ → P₀ → ℝ} (hB : 0 < B) (d : ∀ J, DominatedSizeLE (u J) (B ^ J)) :
    ∀ᶠ T in Y.rich, ∀ᶠ A : ℝ in atTop, ∀ J, T.Dom (A * (2 * B) ^ J) (u J ∘ f) := by
  choose _ H size dom using d
  have convex (J) := (dom J).convex.const_mul (c := ((2 * B) ^ J)⁻¹) (by positivity)
  have size (J) : SizeLE (fun p => ((2 * B) ^ J)⁻¹ * H J p) (2⁻¹ ^ J) :=
    ((size J).const_mul (by positivity)).mono (le_of_eq (by rw [mul_pow, inv_pow]; field_simp))
  have sum : Summable fun J : ℕ => (2⁻¹ : ℝ) ^ J := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  set G := fun p => ∑' J, ((2 * B) ^ J)⁻¹ * H J p
  have all (J) : Dominates G fun p => ((2 * B) ^ J)⁻¹ * u J p := by
    refine ((dom J).const_mul (by positivity)).mono ((IsConvex.tsum (f := fun I p => if I = J then 0 else ((2 * B) ^ I)⁻¹ * H I p)
      (fun I => ?_) (fun I => ?_) sum).congr fun p => ?_)
    · split_ifs; exacts [.zero, convex I]
    · split_ifs; exacts [.zero (by positivity), size I]
    · exact eq_sub_of_add_eq' ((SizeLE.summable size sum p).tsum_eq_add_tsum_ite J).symm
  filter_upwards [eventually_countable_forall.2 fun J => (dominates hY (all J)).eventually, Y.eventually_div (Y.mem_div (hY _ (all 0).convex))] with T k d
  filter_upwards [T.eventually_dom d] with A a J
  convert (k J A a.2).smul (c := (2 * B) ^ J) (abs_of_pos (by positivity)).le using 1
  · ring
  · ext p; exact (mul_inv_cancel_left₀ (by positivity) _).symm

universe u

theorem eventually_cut {m : ℕ} {E : ℕ → Fin (m + 1) → P₀ → ℝ} (hB : 1 ≤ B) (d : ∀ᶠ J in atTop, ∀ i, 0 ≤ E J i ∧ DominatedSizeLE (E J i) (B ^ J)) :
    ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e, ν.Cuts T e → ∃ C, ∀ᶠ J in atTop,
      ∀ t, ∀ a ≥ 0, (∀ i, ν.le (E J i ∘ f) t a) → ν.le (∑ i, E J i ∘ f) t (C * ((2 * B) ^ e) ^ J * a) := by
  obtain ⟨J₀, d⟩ := eventually_atTop.1 d
  filter_upwards [eventually_all.2 fun i => eventually_dom hY (B := B) (u := fun J => if J₀ ≤ J then E J i else 0) (by positivity)
    fun J => by split_ifs with l; exacts [(d J l i).2, .zero (by positivity)]] with T dom F _ _ ν e cut
  obtain ⟨A, one, dom⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 dom)).exists
  refine ⟨(2 * ((m + 1) * A)) ^ e, eventually_atTop.2 ⟨J₀, fun J l t a ha le => ?_⟩⟩
  have big : 1 ≤ A * (2 * B) ^ J := one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (by linarith))
  refine ν.mono (cut (R := (m + 1) * (A * (2 * B) ^ J)) (one_le_mul_of_one_le_of_one_le (by simp) big) ha (fun i _ => (d J l i).1 _) (fun s => ?_) le) le_rfl
    (by rw [pow_right_comm, ← mul_pow]; simp only [mul_assoc, le_rfl])
  refine Objects.Dom.mono (R := s.card * (A * (2 * B) ^ J)) ?_ (by gcongr; exact mod_cast card_finset_fin_le s)
  induction s using Finset.cons_induction with
  | empty => simp [Objects.Dom]
  | cons i s _ ih => 
    have := dom i J
    rw [ite_eq_left l] at this
    rw [Finset.card_cons, Finset.sum_cons, Nat.cast_succ, add_one_mul, add_comm]
    exact this.add ih

theorem exists_cuts (U : HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f))
    (m : ℕ) {b : ℝ} (hb : 1 < b) : ∃ E : ℕ → ℕ → Fin 3 → P₀ → ℝ,
      (∀ k, ∀ᶠ J in atTop, IsSplit c f 𝒱 (h - ((b ^ J) ^ k)⁻¹ • majorant) (b ^ J) ((b ^ J) ^ m) (E k J) ∧ ∀ i, E k J i ∘ f ∈ Y.Div) ∧
      ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e t, ∀ A > 0, ν.Cuts T e →
        (∀ k l : ℕ, ∃ C ≥ 0, ∀ᶠ J in atTop, ∀ i, ν.le (E k J i ∘ f) t (C * A ^ J / (b ^ J) ^ l)) → ν.Rapid b (h ∘ f) (majorant ∘ f) t := by
  obtain ⟨K, split⟩ := exists_split U v d on m
  choose E split using fun k => ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (split k)).choice
  refine ⟨E, fun k => (split k).mono fun J h => ⟨h.1, fun i => (dominates hY (h.2 i).2.choose_spec.2).div⟩, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun k => eventually_cut.{u} hY (E := E k) (one_le_pow₀ (n := K) hb.le)
    ((split k).mono fun J h i => ⟨h.1.nonneg i, pow_right_comm b J K ▸ h.2 i⟩)] with T cut F _ _ ν e t A hA cuts le k
  obtain ⟨C, cut⟩ := cut k ν e cuts
  obtain ⟨l, small⟩ := exists_absorb hb (A := (2 * b ^ K) ^ e * A) (by positivity) k
  obtain ⟨C', _, le⟩ := le k (l + 1)
  filter_upwards [split k, cut, le, small (C * C')] with J split cut le small
  exact ν.mono (cut _ _ (by positivity) le) (fun p => by simpa using split.1.le (f p)) (le_trans (le_of_eq (by rw [mul_pow _ A]; ring)) small)

theorem rapid (U : HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f)) {b : ℝ} (hb : 1 < b) :
    ∃ S : Set (P → ℝ), S.Countable ∧ S ⊆ Y.Div ∧ ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e t,
      ν.Cuts T e → ν.IsFar 𝒱 (fun p => c (f p)) S b t → ∀ j, ν.Rapid b (h ∘ f) (majorant ∘ f) (t j) := by
  obtain ⟨E, split, rich⟩ := exists_cuts.{u} hY U v d on 5 hb
  refine ⟨(range fun x : ℕ × ℕ × Fin 3 => E x.1 x.2.1 x.2.2 ∘ f) ∩ Y.Div, (countable_range _).mono inter_subset_left, inter_subset_right, ?_⟩
  filter_upwards [rich] with T rich F _ _ ν _ t cuts ⟨⟨a, ha, decays⟩, g, ne, recurs⟩ j
  obtain ⟨G, hG, grows⟩ := ν.exists_growth ne
  refine rich ν _ _ (G ^ 4 * a ^ 4) (by positivity) cuts fun k l => ?_
  obtain ⟨C, hC, sees⟩ := decays l
  refine ⟨C, hC, ?_⟩
  filter_upwards [split k, eventually_ge_atTop (g.natDegree + j.natAbs)] with J ⟨split, div⟩ far e
  have pos : 0 < b := by positivity
  have quot (i : ℤ) : b ^ i / b ^ J = b ^ (i - J) := by rw [zpow_sub₀ pos.ne', zpow_natCast]
  have long {i : ℤ} (l : 2 * J ≤ i) : b ^ J ≤ b ^ i / b ^ J := by rw [quot, ← zpow_natCast]; exact zpow_le_zpow_right₀ hb.le (by omega)
  have range {i : ℤ} (l : i.natAbs ≤ 4 * J) : b ^ i / b ^ J ∈ Icc ((b ^ J) ^ 5)⁻¹ ((b ^ J) ^ 5) := by
    rw [quot, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    constructor <;> exact zpow_le_zpow_right₀ hb.le (by omega)
  suffices ∃ i₀ : ℤ, i₀.natAbs = 3 * J ∧ ∀ i ∈ Icc i₀ (i₀ + g.natDegree), ∃ V ∈ 𝒱, ∀ p, InTube (c (f p)) (b ^ i / b ^ J) (b ^ (-i) / b ^ J) → E k J e (f p) ≤ V p by
    obtain ⟨i₀, abs, misses⟩ := this
    refine ν.mono (grows _ t (recurs _) i₀ (C * a ^ (4 * J) / (b ^ J) ^ l) (by positivity) (fun i m => ?_) (4 * J) j
      ⟨by omega, by omega⟩) le_rfl (le_of_eq (by ring))
    exact ν.mono (sees i J _ ⟨⟨(k, J, e), rfl⟩, div e⟩ (misses i m)) le_rfl (by gcongr; grind)
  fin_cases e
  · exact ⟨3 * J, by omega, fun i m => split.first.misses v.first (long (by grind)) (by positivity)⟩
  · refine ⟨-(3 * J), by omega, fun i m => ?_⟩
    exact (split.second.misses v.second (long (i := -i) (by grind)) (by positivity)).imp fun V h => ⟨h.1, fun p k => h.2 p k.mirror⟩
  · exact ⟨3 * J, by omega, fun i m => split.rest _ (range (by grind)) _ (range (by grind))⟩

omit hY in
theorem Norms.Rapid.null {F : Type u} [AddCommGroup F] [Module ℝ F] {ν : Norms P F} {t} {b ε : ℝ} {h : P → ℝ} (r : ν.Rapid b h (majorant ∘ f) t)
    (hb : 1 < b) (hε : 0 < ε) : ν.Null (h - ε • majorant ∘ f) t := fun δ hδ => by
  have := (tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop
  obtain ⟨J, r, x, y⟩ := ((r 1).and ((this.eventually_le_const hε).and (this.eventually_le_const hδ))).exists
  rw [pow_one] at r
  exact ν.mono r (fun p => sub_le_sub_left (mul_le_mul_of_nonneg_right x (majorant_pos _).le) _) y

theorem eventually_thick (d : ∃ H, Dominates H h) {b : ℝ} (hb : 1 < b) : ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e t,
    ν.Cuts T e → ν.Rapid b (h ∘ f) (majorant ∘ f) t → ν.Thick (majorant ∘ f) t → ν.Null (h ∘ f) t := by
  obtain ⟨M, d⟩ := d.choose_spec.exists_dominatedSizeLE
  have grows := tendsto_pow_atTop_atTop_of_one_lt hb
  have dom (J k : ℕ) := domLE_inv_pow_smul_majorant (P₀ := P₀) (one_le_pow₀ (n := J) hb.le) k
  filter_upwards [eventually_countable_forall.2 fun k : ℕ => eventually_cut.{u} hY (m := 1)
    (E := fun J => ![(h - ((b ^ J) ^ k)⁻¹ • majorant) ⊔ 0, ((b ^ J) ^ k)⁻¹ • majorant]) hb.le <| (grows.eventually_ge_atTop (3 * (M + 1 + 0))).mono fun J l =>
      Fin.forall_fin_two.2 ⟨⟨fun _ => le_max_right .., (((d.sub (dom J k)).max (.zero le_rfl)).mono l).congr (by simp)⟩,
        fun p => mul_nonneg (by positivity) (majorant_pos p).le, (dom J k).mono (one_le_pow₀ hb.le)⟩] with T cut F _ _ ν e t cuts r ⟨k, thick⟩ ε hε
  obtain ⟨l, small⟩ := exists_absorb hb (A := (2 * b) ^ e) (by positivity) 1
  obtain ⟨C, cut⟩ := cut ((l + 1) * (k + 1)) ν e cuts
  obtain ⟨J, cut, small, r, thick, le⟩ := (cut.and ((small C).and ((r ((l + 1) * (k + 1))).and
    ((((tendsto_pow_atTop l.add_one_ne_zero).comp grows).eventually thick).and (grows.inv_tendsto_atTop.eventually_le_const hε))))).exists
  have one : 1 ≤ b ^ J := one_le_pow₀ hb.le
  refine ν.mono (cut t ((b ^ J) ^ (l + 1))⁻¹ (by positivity) (Fin.forall_fin_two.2 ⟨ν.pos (ν.mono r le_rfl ?_), ν.mono thick (fun p => ?_) le_rfl⟩))
    (fun p => ?_) (small.trans (by simpa using le))
  · gcongr; nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ (majorant_pos _).le
    rw [Function.comp_apply, ← pow_mul (b ^ J)]; gcongr; omega
  · simp [← sub_le_iff_le_add]

end FormsAsCovers.Boundary.Good
