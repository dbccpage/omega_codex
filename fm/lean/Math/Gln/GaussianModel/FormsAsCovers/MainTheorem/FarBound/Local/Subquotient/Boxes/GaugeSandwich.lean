import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Gauge
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ThinRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BezoutCones

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Finset
open Filter (atTop eventually_gt_atTop eventually_ge_atTop)
open Tiles (cone gauge_sup_le Grid)
open scoped ENNReal NNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f s G : P → ℝ} {b k m : ℕ} {δ ε ρ : ℝ} {A : Subring F} {Γ : Grid K F} {C : ℝ≥0}

variable (S r D₀) in
structure Sheet : Type 1 where
  V : Bound.Flat.Values
  N : Type
  [group : AddCommGroup N]
  [module : Module V.R N]
  φ : F →+* Module.End V.R N
  rows : Rows S r D₀ (space V φ)

attribute [instance] Sheet.group Sheet.module

abbrev Sheet.Sub (B : Sheet S r D₀) := Submodule B.V.R B.N

namespace Cross

variable (X : Cross S f) (B : Sheet S r D₀)

def top (G : P → ℝ) : B.Sub := X.hi B.rows.bundle G
def bot (b m : ℕ) (G : P → ℝ) : B.Sub := X.lo B.rows.bundle b m G

structure Piece (b m : ℕ) (G : P → ℝ) (Z Z' : B.Sub) : Prop where
  flat : G ∈ X.flat
  lo : X.bot B b m G ≤ Z'
  le : Z' ≤ Z
  hi : Z ≤ X.top B G
  stable : Stable X.degrees B.φ Z ∧ Stable X.degrees B.φ Z'

variable {X B}

theorem whole (flat : G ∈ X.flat) : X.Piece B b m G (X.top B G) (X.bot B b m G) :=
  ⟨flat, le_rfl, X.lo_le B.rows.bundle, le_rfl, fun _ _ => X.keeps_hi B.rows.bundle, fun _ _ => X.keeps_lo B.rows.bundle⟩

theorem flat_sub (flat : G ∈ X.flat) (j : ℕ) : G - j • X.U ∈ X.flat := sub_mem flat (nsmul_mem (show X.U ∈ X.flat from ⟨1, X.band⟩) j)

theorem bot_zero : X.bot B 0 m G = X.top B G := (X.lo_le B.rows.bundle).antisymm (le_sup_of_le_left (by simp))

theorem bot_le (j) : X.bot B k m (G - j • X.U) ≤ X.bot B (j + k) m G :=
  sup_le_sup (X.hi_mono B.rows.bundle (le_of_eq (by module))) (X.hi_mono B.rows.bundle (sub_le_sub_right (sub_le_self _ (nsmul_nonneg X.U_nonneg j)) _))

namespace Piece

variable {Z Z' : B.Sub} (h : X.Piece B b m G Z Z')

abbrev box : Lat X.degrees := (X.thin B.rows.bundle h.flat).lat b m

theorem between {Y : B.Sub} (a : Z' ≤ Y) (c : Y ≤ Z) (s : Stable X.degrees B.φ Y) : h.box.Between Y :=
  ⟨h.lo.trans a, (c.trans h.hi).trans (Thin.hi_lat _).ge, fun m _ i => s m ⟨_, i, rfl⟩⟩

theorem upper : (h.between le_rfl h.le h.stable.2).quot.Between Z := have k := h.between h.le le_rfl h.stable.1; ⟨h.le, k.hi, k.stable⟩

abbrev on : LatOn X.degrees B.φ := h.upper.sub.on

theorem hi_on : h.on.lat.hi = Z := h.upper.iSup_eq

include h in
theorem finite (t : X.degrees.IsTame A) : length _ Z Z' ≠ ∞ ∧ wordLen A B.φ Z Z' ≠ ∞ := by
  have a : length _ h.on.lat.hi Z' ≠ ∞ := h.on.lat.base.finite
  have b : length _ (word _ B.φ A h.on.lat.hi) (word _ B.φ A Z') ≠ ∞ := (h.on.lat.pair t).finite
  rw [word, word, Gauge.closure_left, Gauge.closure_right] at b
  exact h.hi_on ▸ ⟨a, b⟩

end Piece

variable (t : X.degrees.IsTame A)

include t in
variable (r D₀) in
theorem eventually_fills (pos : 0 < δ) : ∀ᶠ b : ℕ in atTop, ∀ ⦃B : Sheet S r D₀⦄ ⦃m G Z Z'⦄, b ≤ m → X.Piece B b m G Z Z' →
    length _ (times B.φ A Z) (Z ⊔ times B.φ A Z') ≤ .ofReal (δ * (b * (m * B.rows.u))) := by
  obtain ⟨a, a0, size⟩ := X.exists_thin r D₀
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (half_pos pos) a
  lift ε to ℝ≥0 using p.le
  obtain ⟨n, fills⟩ := Lat.exists_fills t (ε := ε) (mod_cast p.ne')
  obtain ⟨c, c0, big⟩ := exists_pos_mul_lt (half_pos pos) (1 + ε)
  filter_upwards [eventually_ge_atTop 1, X.eventually_edge r D₀ n c0] with b one edge B m G Z Z' l h
  have u0 := B.rows.pos
  refine le_trans ?_ ((fills (h.between h.le le_rfl h.stable.1)).trans ((add_le_add (mul_le_mul_right (size (X.thin B.rows.bundle h.flat) one l) _)
    (mul_le_mul_right (edge (X.thin B.rows.bundle h.flat) l) _)).trans ?_))
  · exact (Gauge.closure_right ..).ge.trans (Gauge.mono _ (Gauge.le_closure ..)
      (sup_le (le_sup_left.trans (Gauge.le_closure ..)) (Gauge.closure_mono _ (le_sup_of_le_right (times_mono le_rfl h.lo)))))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one p.le, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith! [mul_le_mul_of_nonneg_right (add_lt_add small big).le (show 0 ≤ b * (m * B.rows.u) by positivity)])

variable (X B A Γ s δ k m) in
structure Tiled (T n : ℕ) (M : ℝ) {ι : Type} [Fintype ι] (G : ι → P → ℝ) (Z Z' : ι → B.Sub) : Prop where
  cell (i : ι) : X.Piece B k m (G i) (Z i) (Z' i)
  pos : 0 < M
  card : Fintype.card ι ≤ 4 * M
  cones ⦃c : F⦄ ⦃μ : ℝ⦄ : HasBoundedFibreZeros Γ (T + 1) n c μ → ∑ i, cone (length B.V) (B.φ c) (Z i) (Z' i) ≤ .ofReal (((1 + δ) * S.dot s f * μ + δ * k) * (M * (m * B.rows.u)))
  fills : ∑ i, length _ (times B.φ A (Z i)) (Z i ⊔ times B.φ A (Z' i)) ≤ .ofReal (δ * k * (M * (m * B.rows.u)))
  full : .ofReal (X.width * k * (M * (m * B.rows.u))) ≤ ∑ i, wordLen A B.φ (Z i) (Z' i)

variable (q : ∀ B : Sheet S r D₀, B.Sub → B.Sub → ℝ)

variable (X A Γ s δ k) in
def Tiles (p : Set ℝ) : Prop := ∀ᶠ T in atTop, ∃ n, ∀ᶠ m in atTop, ∀ ⦃B M ι⦄ [Fintype ι] ⦃G Z Z'⦄, X.Tiled s k m δ A Γ B T n M (ι := ι) G Z Z' →
  (∑ i, q B (Z i) (Z' i)) / (k * (M * (m * B.rows.u))) ∈ p

variable (X ρ) in
def Lower : Prop := ∀ᶠ b : ℕ in atTop, ∀ m ≥ b, ∀ B, ∀ G ∈ X.flat, ρ * (b * (m * B.rows.u)) ≤ q B (X.top B G) (X.bot B b m G)

variable (X ρ) in
def Upper : Prop := ∃ k > 0, ∀ᶠ M : ℕ in atTop, ∀ m ≥ M * k, ∀ ⦃B G⦄ ⦃Z : ℕ → Sheet.Sub B⦄, (∀ i, X.Piece B (M * k) m G (Z (i + 1)) (Z i)) → Z 0 = X.bot B (M * k) m G →
  Z 4 = X.top B G → ∑ i ∈ range 4, q B (Z (i + 1)) (Z i) ≤ ρ * ((M * k : ℕ) * (m * B.rows.u))

variable (X) in
structure Equation (γ : Fˣ) : Prop where
  central (a : F) : Commute γ.1 a
  mem : γ.1 ∈ S.sec (f - X.z)
  inv : X.z - f ∈ S.cone ∧ γ⁻¹.1 ∈ S.sec (X.z - f)

theorem Equation.map_top {γ} (h : X.Equation γ) (n : ℕ) (G) : (X.top B G).map (B.φ (γ ^ n)) = X.top B (G - n • X.z) := by
  have one (G) : (X.top B G).map (B.φ γ) = X.top B (G - X.z) := by
    refine le_antisymm ((B.rows.bundle.map_loc _ X.fast.2.1 h.mem G).trans (B.rows.bundle.loc_le _ 1 ?_)) fun v m => ⟨B.φ ↑γ⁻¹ v, ?_, by simp [← Module.End.mul_apply, ← map_mul]⟩
    · rw [one_smul, add_sub_left_comm, add_comm]; exact add_le_add_right X.fast.2.2.2 _
    · exact X.hi_mono B.rows.bundle (by simpa using X.fast.2.2.1) (B.rows.bundle.map_loc _ h.inv.1 h.inv.2 _ ⟨v, m, rfl⟩)
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n k => rw [pow_succ', map_mul, Module.End.mul_eq_comp, Submodule.map_comp, k, one, succ_nsmul, sub_sub]

variable [Serves K F] {q} (carries : X.Carries Γ s) (meet : 0 < S.dot s f) (pos : 0 < δ) (gauge : ∀ B, IsGauge X.degrees A B.φ C (q B))
include carries meet pos

variable (r D₀) in
theorem eventually_cones : ∀ᶠ k : ℕ in atTop, ∀ j, ∀ᶠ T in atTop, ∀ n, ∀ᶠ m : ℕ in atTop, ∀ B : Sheet S r D₀, ∀ G ∈ X.flat, ∀ ⦃c μ⦄, HasBoundedFibreZeros Γ (T + 1) n c μ →
    cone (length B.V) (B.φ c) (X.top B G) (X.bot B j m G) ≤ .ofReal (((1 + δ / 2) * S.dot s f * μ + δ / 2 * k) * (m * B.rows.u)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * S.dot s f)] with k big j
  filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually (carries.eventually_cone (r := r) (D₀ := D₀) j (mul_pos (half_pos pos) meet))] with T h n
  exact (h n).mono fun m h B G flat c μ cheap => (h B.rows.bundle G flat cheap).trans <| ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_right (by linear_combination δ / 2 * big) (mul_nonneg m.cast_nonneg B.rows.pos.le)

include t gauge

theorem lower {γ} (eq : X.Equation γ) (h : ∀ᶠ k in atTop, X.Tiles s k δ A Γ q (.Ici ρ)) : X.Lower ρ q := by
  filter_upwards [h, eventually_cones r D₀ carries meet pos, eventually_fills r D₀ t pos, eventually_gt_atTop 0] with b h cones fills b0 m le B G flat
  obtain ⟨T, ⟨n, h⟩, cones⟩ := (h.and (cones b)).exists
  have m0 : 0 < m := by omega
  have u0 := B.rows.pos
  obtain ⟨e, ⟨h, cones⟩, e0⟩ := (((Filter.tendsto_id.atTop_mul_const' m0).eventually (h.and (cones n))).and (eventually_gt_atTop 0)).exists
  have a := @h B 1 Unit _ (fun _ => G) _ _ <| show X.Tiled s b (e * m) δ A Γ B T n 1 _ _ _ by
    refine ⟨fun _ => whole flat, one_pos, by simp, fun c μ cheap => ?_, ?_, ?_⟩ <;> rw [Fintype.sum_unique, one_mul]
    · have := cheap.mem.2
      exact (cones B G flat cheap).trans (by dsimp only [id]; gcongr <;> linarith)
    · rw [mul_assoc]; exact fills (by nlinarith) (whole flat)
    · rw [mul_comm X.width]; exact X.area_le B.rows.bundle t A.one_mem flat
  have zero : X.bot B b (0 * m) G = X.top B G := (X.lo_le B.rows.bundle).antisymm (le_sup_of_le_right (by simp))
  have c := ((gauge B).le_sum (Q := fun j => X.bot B b (j * m) G) (M := e) (fun _ => (whole flat).stable.2)
    (fun _ _ l => sup_le_sup_left (X.hi_mono B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.z_nonneg (by gcongr)) _)) _) (zero ▸ ((whole flat).finite t).2)).trans <|
    sum_le_card_nsmul _ _ (q B (X.top B G) (X.bot B b m G)) fun j _ => sub_nonneg.1 <| And.left <| (gauge B).onto (whole (b := b) (m := m) flat).stable.1 (whole flat).stable.2
      (whole flat).stable.2 (whole flat).stable.2 ((whole flat).finite t).2 (fun a => ((eq.central a).pow_left (j * m)).map B.φ) ((eq.map_top ..).trans_le le_sup_right)
      ((Submodule.map_sup ..).trans_le (sup_le_sup ((eq.map_top ..).trans_le (X.hi_mono B.rows.bundle (sub_le_self _ (nsmul_nonneg X.z_nonneg _))))
        ((eq.map_top ..).trans_le (X.hi_mono B.rows.bundle (le_of_eq (by module)))))) (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left (eq.map_top ..).ge))
  rw [Set.mem_Ici, le_div_iff₀ (by dsimp only [id]; positivity), Fintype.sum_unique] at a
  simp only [zero, card_range, nsmul_eq_mul, id, Nat.cast_mul] at a c
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 e0)

set_option maxHeartbeats 800000 in
theorem upper (h : ∃ᶠ k in atTop, X.Tiles s k δ A Γ q (.Iic ρ)) (p : 0 < ε) : X.Upper (ρ + ε) q := by
  obtain ⟨θ, θ0, less, small⟩ : ∃ θ > 0, θ ≤ δ / 4 ∧ 13 * C * θ ≤ ε := let ⟨θ, p, l⟩ := exists_pos_mul_lt p (13 * C); ⟨min _ θ, by positivity, min_le_left .., by grw [min_le_right, l]⟩
  obtain ⟨k, h, cones, thin, k0⟩ := (h.and_eventually ((eventually_cones r D₀ carries meet pos).and ((eventually_fills r D₀ t θ0).and (eventually_gt_atTop 0)))).exists
  obtain ⟨T, ⟨n, h⟩, cones⟩ := (h.and (cones (4 * k))).exists
  refine ⟨k, k0, ?_⟩
  filter_upwards [(Filter.tendsto_id.atTop_mul_const' k0).eventually ((Filter.eventually_forall_ge_atTop.2 (h.and (cones n))).and ((eventually_fills r D₀ t θ0).and
    (X.eventually_box (r := r) (D₀ := D₀) θ0))), eventually_ge_atTop 4, eventually_linear (half_pos pos) (4 * (1 + δ / 2))] with M ⟨h, fills, box⟩ four many m le B G Z cell bot top
  dsimp only [id] at h fills box
  obtain ⟨h, cones⟩ := h m le
  have u0 := B.rows.pos
  have flat := (cell 0).flat
  have long : k ≤ m := by nlinarith
  have m0 : 0 < m := by omega
  let Q (j : ℕ) := X.bot B (j * k) m G
  let H (j : ℕ) := X.top B (G - (j * k) • X.U)
  have zero : Q 0 = X.top B G := (congrArg (X.bot B · m G) k.zero_mul).trans bot_zero
  have step (j) : X.bot B k m (G - (j * k) • X.U) ≤ Q (j + 1) := (bot_le _).trans_eq (by rw [← Nat.succ_mul])
  have layer (j) : X.Piece B k m _ (H j) _ := whole (flat_sub flat (j * k))
  have flag : IsFlag X.degrees A B.φ Z Q H 4 M := ⟨(cell · |>.stable.2), fun j => ⟨(whole flat).stable.2, (layer j).stable.1⟩, monotone_nat_of_le_succ (cell · |>.le),
    fun j => (sup_assoc ..).symm.trans (congrArg (· ⊔ _) (sup_eq_left.2 (X.hi_mono B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg (by gcongr; simp)) _)))),
    bot, top.trans zero.symm, fun i => zero ▸ (cell i).le.trans (cell i).hi, fun j => zero ▸ ⟨((whole flat).finite t).1, ((whole flat).finite t).2,
      ne_top_of_le_ne_top ((layer j).finite t).2 (wordLen_le le_sup_left (le_inf (layer j).le (step j)))⟩⟩
  have cells (i j) : X.Piece B k m (G - (j * k) • X.U) (induced Z Q H (i + 1) j) (induced Z Q H i j) := ⟨flat_sub flat _, le_inf (layer j).le (le_sup_of_le_right (step j)),
    inf_le_inf_left _ (sup_le_sup_right (cell i).le _), inf_le_left, flag.stable _ _, flag.stable _ _⟩
  have sum {α : Type} [AddCommMonoid α] (f : ℕ → ℕ → α) : ∑ x : Fin 4 × Fin M, f x.1 x.2 = ∑ i ∈ range 4, ∑ j ∈ range M, f i j := by simp only [Fintype.sum_prod_type, sum_range]
  have area : .ofReal ((M * k : ℕ) * X.width * (m * B.rows.u)) ≤ wordLen A B.φ (Q 0) (Q M) := zero ▸ X.area_le B.rows.bundle t A.one_mem flat
  have a := @h B M (Fin 4 × Fin M) _ _ _ _ <| show X.Tiled s k m δ A Γ B T n M (fun x => G - (x.2 * k : ℕ) • X.U) (fun x => induced Z Q H (x.1 + 1) x.2) fun x => induced Z Q H x.1 x.2 by
    refine ⟨fun _ => cells .., by positivity, by simp, fun c μ cheap => ?_, ?_, ?_⟩
    · have μ0 := cheap.mem.2
      refine (sum fun i j => cone _ _ (induced Z Q H (i + 1) j) (induced Z Q H i j)).trans_le <| (flag.cones_le (carries.sec_le _ _ cheap.mem.1) fun j =>
        (gauge_sup_le (le_sup_of_le_right le_sup_right)).trans <| (Gauge.anti_right _ (sup_le_sup (Submodule.map_mono le_sup_left) ((bot_le _).trans_eq (by rw [← add_mul])))).trans
          (cones B _ (flat_sub flat (j * k)) cheap)).trans ?_
      rw [← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, ← mul_assoc _ (M : ℝ), Nat.cast_add, Nat.cast_ofNat]
      have four : (4 : ℝ) ≤ M := by exact_mod_cast four
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right many (mul_nonneg meet.le μ0), mul_le_mul_of_nonneg_right four (mul_nonneg pos.le k.cast_nonneg)]
    · refine (sum_le_card_nsmul _ _ _ fun _ _ => thin long (cells ..)).trans ?_
      rw [← ENNReal.ofReal_nsmul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal (by grw [less]; exact le_of_eq (by push_cast; ring))
    · exact le_trans (le_of_eq (by push_cast; ring_nf)) (area.trans (flag.le_words.trans (sum fun i j => wordLen A B.φ (induced Z Q H (i + 1) j) (induced Z Q H i j)).ge))
  have c := flag.le_induced (gauge B) (x := θ * ((M * k : ℕ) * (m * B.rows.u))) (y := θ * (k * (m * B.rows.u))) (by positivity) (by positivity)
    (le_trans (b := .ofReal ((X.width + θ) * ((M * k : ℕ) * (m * B.rows.u)))) (by rw [zero]; exact box m le B.rows.bundle G flat)
      (le_trans (le_of_eq (by ring_nf)) (ENNReal.ofReal_add_le.trans (add_le_add_left area _))))
    (fun j => (Gauge.mono_left _ times_sup.le).trans <| (gauge_sup_le (le_sup_of_le_right (times_mono le_rfl le_sup_right))).trans <|
      (Gauge.anti_right _ (sup_le_sup le_sup_left (times_mono le_rfl (step j)))).trans (thin long (layer j)))
    fun i => fills le ⟨flat, le_rfl, (cell i).lo, (cell i).le.trans (cell i).hi, (cell i).stable.2, (whole flat).stable.2⟩
  rw [Set.mem_Iic, div_le_iff₀ (by positivity), sum fun i j => q B (induced Z Q H (i + 1) j) (induced Z Q H i j)] at a
  push_cast at c ⊢
  linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ M * k * (m * B.rows.u) by positivity)]

end Cross

end FormsAsCovers.Summit.Far.Boxes
