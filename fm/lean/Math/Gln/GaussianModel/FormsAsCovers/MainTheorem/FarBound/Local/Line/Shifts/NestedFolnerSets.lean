import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.CellRanks

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Transport Toeplitz Filter Topology Finset
open Matrix (single)

local notation:10000 n "!" => Nat.factorial n

variable {ι K K' F A B C : Type} [Fintype ι] [DecidableEq ι] [OpField K] [Algebra ℚ K] [OpField K'] [Algebra ℚ K'] [OpField F] [Consts K' F] {N N' N'' : ℕ}

theorem exists_refine [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] [Fintype C] [DecidableEq C] (e : A × B ≃ C) (κ : Matrix A A ℚ →+* K) :
    ∃ κ' : Matrix C C ℚ →+* K, ∀ a b, κ (single a b 1) = ∑ t, κ' (single (e (a, t)) (e (b, t)) 1) := by
  classical
  obtain ⟨g, copy⟩ := exists_copy GaussianFoundations.TestsBoundedBy.even (Set.countable_range fun m : A → A → ℚ => κ m)
  let ρ := ((MulSemiringAction.toRingHom 𝔖 K g⁻¹).comp od).comp (nonempty_units K B).some
  let φ := Algebra.TensorProduct.lift κ.toRatAlgHom ρ.toRatAlgHom fun m n => show Commute (κ m) _ by
    rw [← inv_smul_eq_iff.2 (copy (κ m) ⟨m, rfl⟩)]; exact (commute_evenEmbedding_oddEmbedding ..).map (MulSemiringAction.toRingHom 𝔖 K g⁻¹)
  let ε := (Matrix.kroneckerAlgEquiv A B ℚ).trans (Matrix.reindexAlgEquiv ℚ ℚ e)
  refine ⟨(φ.comp ε.symm.toAlgHom).toRingHom, fun a b => ?_⟩
  have k t : ε.symm (single (e (a, t)) (e (b, t)) 1) = single a b 1 ⊗ₜ single t t 1 := ε.symm_apply_eq.2 (by simp [ε, Matrix.single_kronecker_single])
  refine .trans ?_ (sum_congr rfl fun t _ => congrArg φ (k t).symm)
  change _ = ∑ t, κ (single a b 1) * ρ (single t t 1)
  rw [← mul_sum, ← map_sum, Matrix.sum_single_one, map_one, mul_one]

variable (ι) in
def grid (N : ℕ) (a b : ℤ) : Finset (ι → ℚ) := (Fintype.piFinset fun _ => Ico a b).image fun x i => x i / N

theorem mem_grid {a b v} : v ∈ grid ι N a b ↔ ∀ i, ∃ x : ℤ, (a ≤ x ∧ x < b) ∧ x / N = v i := by simp [grid, funext_iff, Classical.skolem, forall_and]

theorem card_grid (p : N ≠ 0) {a b : ℤ} (l : a ≤ b) : (#(grid ι N a b) : ℝ) = (b - a) ^ Fintype.card ι := by
  rw [grid, card_image_of_injective _ fun _ _ => by simp [funext_iff, p]]
  simp [show ((b - a).toNat : ℝ) = b - a from mod_cast Int.toNat_of_nonneg (sub_nonneg.2 l)]

theorem eventually_grid (S : Finset (ι → ℚ)) {ε : ℝ} (p : 0 < ε) : ∀ᶠ j in atTop, IsFolner S (grid ι j ! 0 (j ! * j !)) ε := by
  obtain ⟨R, le⟩ := (S.eventually_all.2 fun w _ => eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop |w i|).exists
  have lim (c : ℝ) : Tendsto (fun j => (1 + c / j !) ^ Fintype.card ι) atTop (𝓝 1) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat c).comp factorial_tendsto_atTop).const_add 1).pow (Fintype.card ι)
  filter_upwards [(lim (-(2 * R))).eventually_const_le (sub_lt_self 1 p), (lim (2 * R)).eventually_le_const (lt_add_of_pos_right 1 p),
    factorial_tendsto_atTop.eventually_ge_atTop (2 * R), S.eventually_all.2 fun w _ => eventually_all.2 fun i =>
      (eventually_ge_atTop (w i).den).mono fun _ => Nat.dvd_factorial (w i).pos] with j low high big den
  have n := j.factorial_ne_zero
  generalize j ! = N at *
  have add {a b c d : ℤ} (l : c ≤ a - R * N) (k : b + R * N ≤ d) : ∀ w ∈ S, ∀ v ∈ grid ι N a b, w + v ∈ grid ι N c d := fun w m v o => mem_grid.2 fun i => by
    obtain ⟨⟨x, o, e⟩, q, f⟩ := And.intro (mem_grid.1 o i) (den w m i)
    obtain ⟨y, f⟩ : ∃ y : ℤ, y = w i * N := ⟨(w i).num * q, by simp [f, ← mul_assoc]⟩
    have : |y| ≤ R * N := by qify; grw [f, abs_mul, le w m i, Nat.abs_cast]
    exact ⟨y + x, by grind, by simp [← e, f, add_div, n]⟩
  have sub {a b c d : ℤ} (l : c ≤ a) (k : b ≤ d) : grid ι N a b ⊆ grid ι N c d := image_subset_image (Fintype.piFinset_subset _ _ fun _ => Ico_subset_Ico l k)
  have z : (0 : ℤ) ≤ R * N := by positivity
  have l : (2 * R * N : ℤ) ≤ N * N := mod_cast Nat.mul_le_mul_right N big
  refine ⟨grid ι N (R * N) (N * N - R * N), grid ι N (-(R * N)) (N * N + R * N), sub z (by linarith), sub (by linarith) (by linarith), add (by simp) (by simp),
    add (by simp) le_rfl, ?_, ?_⟩ <;> rw [card_grid n (by linarith), card_grid n (by linarith)]
  · grw [low, ← mul_pow]; exacts [le_of_eq (congrArg (· ^ _) (by push_cast; field_simp; ring)), by simp; positivity]
  · grw [← high, ← mul_pow]; exacts [le_of_eq (congrArg (· ^ _) (by push_cast; field_simp; ring)), by simp; positivity]

def Refines {Φ Ψ : Finset (ι → ℚ)} (N N' : ℕ) (κ : Matrix Φ Φ ℚ →+* K) (κ' : Matrix Ψ Ψ ℚ →+* K) : Prop := ∃ (T : Type) (_ : Fintype T) (t : T → ι → ℚ) (e : Φ → T → Ψ),
  (∀ a τ, (e a τ).1 = a.1 + t τ) ∧ (∀ τ i, ∃ z : ℤ, t τ i - z * N ∈ Set.Icc (0 : ℚ) (1 / N - 1 / N')) ∧ ∀ a b, κ (single a b 1) = ∑ τ, κ' (single (e a τ) (e b τ) 1)

theorem exists_refines {q : ℕ} (p : 0 < N) (q0 : 0 < q) (κ : Matrix (grid ι N 0 (N * N)) _ ℚ →+* K) :
    ∃ κ', Refines (Ψ := grid ι (q * N) 0 ((q * N : ℕ) * (q * N : ℕ))) N (q * N) κ κ' := by
  let t (τ : ι → Ico (0 : ℤ) q × Ico (0 : ℤ) q) i : ℚ := (τ i).1.1 / (q * N) + (τ i).2.1 * N
  let e (x : grid ι N 0 (N * N) × _) : grid ι (q * N) 0 ((q * N : ℕ) * (q * N : ℕ)) := ⟨x.1 + t x.2, mem_grid.2 fun i => by
    obtain ⟨⟨y, ⟨_, l⟩, e⟩, ⟨_, a⟩, _, b⟩ := And.intro (mem_grid.1 x.1.2 i) (And.intro (mem_Ico.1 (x.2 i).1.2) (mem_Ico.1 (x.2 i).2.2))
    exact ⟨y * q + (x.2 i).1 + (x.2 i).2 * (N * N * q), ⟨by positivity, by grw [Int.le_sub_one_of_lt l, Int.le_sub_one_of_lt b]; push_cast; linarith⟩,
      by simp only [t, ← e, Pi.add_apply]; push_cast; field_simp; ring⟩⟩
  have : Nonempty (Ico (0 : ℤ) q) := ⟨0, by simpa⟩
  obtain ⟨κ', h⟩ := exists_refine (.ofBijective e ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun v => by
    choose y l eq using mem_grid.1 v.2
    have n : (0 : ℤ) < N * N := by positivity
    have o : (0 : ℤ) < q := by positivity
    refine ⟨(⟨fun i => (y i / q % (N * N) : ℤ) / N, mem_grid.2 fun i => ⟨_, ⟨Int.emod_nonneg _ n.ne', Int.emod_lt_of_pos _ n⟩, rfl⟩⟩, fun i =>
      (⟨y i % q, mem_Ico.2 ⟨Int.emod_nonneg _ o.ne', Int.emod_lt_of_pos _ o⟩⟩, ⟨y i / q / (N * N), mem_Ico.2 ⟨by have := (l i).1; positivity,
        Int.ediv_lt_of_lt_mul n (Int.ediv_lt_of_lt_mul o ((l i).2.trans_eq (by push_cast; ring)))⟩⟩)), Subtype.ext (funext fun i => .trans ?_ (eq i))⟩
    simp only [e, t, Int.emod_def, Pi.add_apply]; push_cast; field_simp; ring, by
    rify; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Nat.cast_mul]
    rw [card_grid p.ne' (by positivity), card_grid (by positivity) (by positivity)]; simp; ring⟩)) κ
  refine ⟨κ', _, _, t, fun a τ => e (a, τ), fun _ _ => rfl, fun τ i => ⟨(τ i).2, ?_⟩, h⟩
  obtain ⟨a, b⟩ := mem_Ico.1 (τ i).1.2
  simp only [t, add_sub_cancel_right]
  exact ⟨by positivity, by grw [Int.le_sub_one_of_lt b]; exact le_of_eq (by push_cast; field_simp)⟩

variable (ι K) in
theorem exists_nested : ∃ Z : Shifts K (ι → ℚ), ∀ j, ∀ k ≥ j, Refines j ! k ! (Z.κ j) (Z.κ k) := by
  have ne j : (grid ι j ! 0 (j ! * j !)).Nonempty := ⟨0, mem_grid.2 fun _ => ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩⟩
  choose next h using fun j : ℕ => exists_refines (ι := ι) (K := K) j.factorial_pos j.succ_pos
  have := (ne 0).to_subtype
  refine ⟨⟨_, ne, fun j => j.rec (nonempty_units K _).some next, fun S _ p => Nat.hyperfilter_le_atTop (eventually_grid S p)⟩, fun j => Nat.le_induction
    ⟨Unit, inferInstance, 0, fun a _ => a, by simp, fun _ _ => ⟨0, by simp⟩, by simp⟩ fun k le ⟨T, _, t, e, a, b, c⟩ => ?_⟩
  obtain ⟨U, _, u, f, x, y, z⟩ := h k (k.rec (nonempty_units K _).some next)
  refine ⟨T × U, inferInstance, fun p => t p.1 + u p.2, fun v p => f (e v p.1) p.2, fun _ _ => by rw [x, a, add_assoc], fun p i => ?_,
    fun v w => (c v w).trans ((sum_congr rfl fun _ _ => z ..).trans (Fintype.sum_prod_type' _).symm)⟩
  obtain ⟨⟨m, b⟩, ⟨n, y⟩, q, e⟩ := And.intro (b p.1 i) (And.intro (y p.2 i) (Nat.factorial_dvd_factorial le))
  have : (n * k ! : ℚ) = n * q * j ! := by rw [e]; push_cast; ring
  exact ⟨m + n * q, by rw [Nat.factorial_succ, Int.cast_add, Int.cast_mul, Int.cast_natCast]; constructor <;> dsimp <;> linarith [b.1, b.2, y.1, y.2]⟩

variable (ι) in
def nested (j : K →ₒ K') : Shifts K' (ι → ℚ) := letI Z := (exists_nested ι K).choose; { Z with κ n := j.toRingHom.comp (Z.κ n) }

theorem mem_range_of_near {G : Type} [OpField G] (φ : F →ₒ G) {z} (h : ∀ ε > 0, ∃ a, ‖z - φ a‖ ≤ ε) : z ∈ Set.range φ :=
  (AddMonoidHomClass.isometry_of_norm φ φ.rank_map).isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_range_iff.2 fun ε p =>
    (h _ (half_pos p)).imp fun _ l => (dist_eq_norm ..).trans_lt (l.trans_lt (half_lt_self p))

section
variable (F) (j : K →ₒ K')

local notation "𝐙" => nested ι j
local notation "𝐣" => OpHom.comp (UltraPower.diag late) (OpHom.comp (emb K' F) j)

def atoms (n : ℕ) : Matrix ((𝐙).Φ n) ((𝐙).Φ n) ℚ →+* UltraPower F late := (UltraPower.diag late).toRingHom.comp ((od.comp (emb K' F).toRingHom).comp ((𝐙).κ n))

theorem atoms_mem (n m) : atoms (ι := ι) F j n m ∈ Set.range 𝐣 := ⟨od ((exists_nested ι K).choose.κ n m), congrArg (UltraPower.diag late) (map_oddEmbedding ..)⟩

theorem mul_atom {n} (M : ∀ k, Matrix ((𝐙).Φ k) ((𝐙).Φ k) ℚ) (a b : (𝐙).Φ n) (c : ℚ) (h : ∀ k (x y : (𝐙).Φ k) t, x = a.1 + t → y = b.1 + t →
    (∀ i, ∃ z : ℤ, t i - z * n ! ∈ Set.Icc (0 : ℚ) (1 / n !)) → M k * single x x 1 = c • single y x 1) :
    UltraPower.mk late (fun k => od (emb K' F ((𝐙).κ k (M k)))) * atoms F j n (single a a 1) = atoms F j n (c • single b a 1) := by
  refine (map_mul (UltraPower.mk late) ..).symm.trans (UltraPower.mk_congr late (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k l => ?_)))
  obtain ⟨T, _, t, e, x, y, z⟩ := (exists_nested ι K).choose_spec n k l
  refine (map_mul (od.comp ((emb K' F).comp j).toRingHom) ..).symm.trans (congrArg (od.comp ((emb K' F).comp j).toRingHom) ?_)
  refine (congrArg _ (z a a)).trans (.trans ?_ ((map_rat_smul ((exists_nested ι K).choose.κ n) c _).trans (congrArg _ (z b a))).symm)
  rw [mul_sum, smul_sum]
  exact sum_congr rfl fun τ _ => (map_mul ..).symm.trans ((congrArg _ (h k _ _ _ (x a τ) (x b τ) fun i =>
    (y τ i).imp fun _ m => ⟨m.1, m.2.trans (by simp)⟩)).trans (map_rat_smul ..))

theorem slides_mem (w) : slides F 𝐙 w ∈ Set.range 𝐣 := mem_range_of_near _ fun ε p => by
  obtain ⟨n, T, -, sub, -, move, -, large, -⟩ := ((𝐙).folner {w} p).exists
  refine (atoms_mem F j n (slide _ w)).imp fun _ e => ?_
  have zero (a : (𝐙).Φ n) (m : a.1 ∈ T) : (slides F 𝐙 w - atoms F j n (slide _ w)) * atoms F j n (single a a 1) = 0 := by
    have k {Φ : Finset (ι → ℚ)} {x y : Φ} (e : w + x = y) : slide Φ w * single x x 1 = (1 : ℚ) • single y x (1 : ℚ) := by
      ext u v; obtain rfl | n := eq_or_ne x v
      exacts [by simp [slide, e, Matrix.single_apply], by simp [n, n.symm]]
    rw [sub_mul, ← map_mul, k (y := ⟨w + a, move w (by simp) _ m⟩) rfl, ← mul_atom F j (fun _ => slide _ w) _ _ _ fun _ _ _ _ x y _ => k (by rw [x, y, add_assoc]), sub_eq_zero]
    exact congrArg (· * _) ((congrArg od (emb_mk _)).trans (oddEmbedding_mk _))
  have pos : (0 : ℝ) < #((𝐙).Φ n) := mod_cast ((𝐙).nonempty n).card_pos
  have one a : ‖atoms F j n (single (a : (𝐙).Φ n) a 1)‖ = (#((𝐙).Φ n) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using Toeplitz.norm_single (atoms F j n) a)
  rw [e, ← mul_one (_ - _), ← map_one (atoms (ι := ι) F j n), ← Matrix.sum_single_one, map_sum, mul_sum, ← sum_filter_of_ne (p := (·.1 ∉ T)) fun a _ => mt (zero a)]
  refine (norm_sum_le_of_le _ fun a _ => (rank_mul_le_right ..).trans (one a).le).trans ?_
  have := card_filter_add_card_filter_not (s := univ) fun a : (𝐙).Φ n => a.1 ∈ T
  rw [card_attach_le sub, card_univ, Fintype.card_coe] at this; rify at this
  rw [sum_const, nsmul_eq_mul, mul_inv_le_iff₀ pos]; linarith

theorem spread_mem (r : ℚ →+* Subring.center F) (f : (ι → ℚ) → ℚ) (h : ∀ ε > 0, ∃ (n : ℕ) (S : Set (ι → ℚ)), ‖spread F 𝐙 (S.indicator 1)‖ ≤ ε ∧
    ∀ a t : ι → ℚ, (∀ i, ∃ z : ℤ, t i - z * n ! ∈ Set.Icc (0 : ℚ) (1 / n !)) → a + t ∉ S → f (a + t) = f a) : spread F 𝐙 (r.compLeft _ f) ∈ Set.range 𝐣 := mem_range_of_near _ fun ε p => by
  obtain ⟨n, S, small, same⟩ := h ε p
  refine (atoms_mem F j n (.diagonal fun v : (𝐙).Φ n => f v)).imp fun _ e => ?_
  let δ := (spread F 𝐙).comp (r.compLeft _)
  have eq (g : (ι → ℚ) → ℚ) : δ g = .mk late fun k => od (emb K' F ((𝐙).κ k (.diagonal (g ·)))) := congrArg (UltraPower.mk late) <| funext fun k => by
    let κ := (od.comp (emb K' F).toRingHom).comp ((𝐙).κ k)
    change ∑ v, κ (single v v 1) * ((Subring.subtype _).comp r) (g v) = κ _
    simp [Subsingleton.elim ((Subring.subtype _).comp r) (κ.comp (algebraMap ..)), ← map_mul, ← map_sum, Algebra.algebraMap_eq_smul_one, Matrix.sum_single_eq_diagonal,
      -univ_eq_attach]
  have zero : δ (1 - S.indicator 1) * (δ f - atoms F j n (.diagonal fun v : (𝐙).Φ n => f v)) = 0 := by
    rw [← mul_one (_ * _), ← map_one (atoms (ι := ι) F j n), ← Matrix.sum_single_one, map_sum, mul_sum]
    refine sum_eq_zero fun a _ => ?_
    rw [mul_assoc, sub_mul, ← map_mul, show Matrix.diagonal (fun v : (𝐙).Φ n => f v) * single a a 1 = f a • single a a (1 : ℚ) by ext; simp [Matrix.single_apply]; grind,
      ← mul_atom F j (fun _ => .diagonal fun _ => f a) a a _ fun _ x y _ u v _ => by rw [Subtype.ext (v.trans u.symm)]; ext; simp [Matrix.single_apply],
      ← eq fun _ => f a, ← sub_mul, ← mul_assoc, ← map_sub, ← map_mul, eq, mul_atom F j _ a a 0, zero_smul, map_zero]
    intro k x _ t u _ m
    ext v w; by_cases o : a + t ∈ S <;> simp +contextual [Matrix.single_apply, eq_comm (a := x), u, o, same _ _ m]
  rw [map_sub, map_one, one_sub_mul, sub_eq_zero] at zero
  rw [e]
  exact (congrArg norm zero).trans_le ((rank_mul_le_left ..).trans (le_of_eq_of_le (congrArg (‖spread F 𝐙 ·‖) (funext fun v => by by_cases o : v ∈ S <;> simp [o])) small))

end
end FormsAsCovers.Summit.Far.Line
