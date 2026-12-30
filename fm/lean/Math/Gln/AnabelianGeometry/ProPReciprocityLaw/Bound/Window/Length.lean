import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Estimates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Evaluation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}

theorem lg_vl_le {R κ J : Type} [CommRing R] [Fintype κ] [Fintype J] {M : FiniteLengthSystem.{0} R} (e : J → R)
    (y : M.Sub (κ × J)) :
    lg (TranscendenceDegreeOne.E.N.vl (fun a => e a • (1 : Matrix Unit Unit R)) y) ≤ lg (evalSub e y) := by
  classical
  refine (sub_length_mono (JetModuleSystems.pi_map_le fun q => ?_)).trans (length_map_le₆ (inB R κ ()) (evalSub e y))
  refine le_of_eq (Eq.trans (congrArg (Sub.map · y) ?_) (Sub.map_map _ _ _).symm)
  ext ⟨k, ⟨⟩⟩ z
  simp [Matrix.mul_apply, TranscendenceDegreeOne.E.N.ev, evalMatrix, inB]

variable (dg K) in
theorem exists_le_lg_evalSub : ∃ C : ℝ, 1 ≤ C ∧ ∀ {O : Type} [CommRing O] {ρ : 𝓞 K →+* O}
    {mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf K)} {M : FiniteLengthSystem.{0} O}
    {rd : ∀ (ι : Type) [Fintype ι], mo.M.Sub ι →o M.Sub ι} {κ J : Type} [Fintype κ] [Fintype J]
    [Nonempty J] (e : J → O) (t : ℕ) (h ε : ℝ) (y : mo.M.Sub (κ × J)), Idx mo ρ rd →
    A.Word (mo.ε _ y) → HeightForForm dg (mo.ε _ y) (EmbeddingNormSqForm K _) ≤ h * card ((κ × J) × B K) → 0 ≤ h →
    (1 : ℝ) ≤ t → 0 < Real.log (Nat.card O) → C * card J * t ≤ ε * Real.log (Nat.card O) →
    C * (h + 1 + Real.log (1 + card κ * Real.log (Nat.card O))) ≤ ε * t →
    (∀ c : J → 𝓞 K, c ≠ 0 → (∀ a (σ : K →+* ℂ), ‖σ (c a)‖ ≤ C * 2 ^ t) →
      NearlyUnit ε (∑ a, ρ (c a) * e a)) →
    lg y / card J - 4 * ε * card κ ≤ lg (evalSub e (rd _ y)) := by
  obtain ⟨C₁, h₁⟩ := exists_house_le K
  obtain ⟨C₂, hC₂, h₂⟩ := TranscendenceDegreeOne.E.N.core_W K dg
  obtain ⟨C, c₁, c₂, c₃⟩ := ((eventually_ge_atTop C₁).and
    ((eventually_ge_atTop (3 * card (B K) : ℝ)).and (eventually_ge_atTop (4 * C₂ + 2)))).exists
  refine ⟨C, by linarith, ?_⟩
  intro O _ ρ mo M rd κ J _ _ _ e t h ε y I word ht hh t₁ hg k₁ k₂ unit
  have := I.fin
  have hJ : (0 : ℝ) < card J := Nat.cast_pos.2 card_pos
  have hK : (0 : ℝ) < card (B K) := Nat.cast_pos.2 card_pos
  have hΛ : 0 ≤ Real.log (1 + card κ * Real.log (Nat.card O)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine le_of_forall_copies hC₂ hh hg (mul_pos hK hJ) (Nat.cast_nonneg _) t₁
    ((div_le_iff₀ hJ).2 ((sub_length_le_card mo.mass y).trans_eq (by simp))) (sub_length_nonneg _)
    (le_trans (by rw [← mul_assoc]; gcongr) k₁) (le_trans (by gcongr) k₂) fun D hD => ?_
  have key := h₂ (fun a => e a • (1 : Matrix Unit Unit O)) t D h y I word ht fun c c₀ hc => ?_
  · have e₁ : (card κ * card J * D * card (B K) : ℝ) = D * (card (B K) * card J) * card κ := by ring
    have e₂ : t * Real.log 2 * (D * (card (B K) * card J)) * (lg y / card J) =
        t * Real.log 2 * (D * (card (B K) * lg y)) := by field_simp
    simp only [HeightLimitLattices.mu, Nat.cast_mul, e₁] at key
    rw [e₂]
    linarith [mul_le_mul_of_nonneg_left (lg_vl_le e (rd _ y)) hg.le]
  have hu := unit (fun a => ∑ z, c (a, z) • RingOfIntegers.basis K z)
    (fun h => c₀ (funext fun z => Fintype.linearIndependent_iff.1
      (RingOfIntegers.basis K).linearIndependent _ (congrFun h z.1) z.2))
    (fun a σ => (h₁ _ t (fun z => hc _) σ).trans (by gcongr)) Unit
  have he : (∑ z, c z • ρ (RingOfIntegers.basis K z.2) • e z.1 • (1 : Matrix Unit Unit O)) =
      (∑ a, ρ (∑ z, c (a, z) • RingOfIntegers.basis K z) * e a) • 1 := by
    simp only [Fintype.sum_prod_type, map_sum, map_zsmul, Finset.sum_smul, mul_smul, smul_assoc]
  have hv : ∀ z : O, (z • (1 : Matrix Unit Unit O)).mulVec = fun v => z • v := fun z =>
    funext fun v => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [he, hv, ← Nat.cast_le (α := ℝ),
    ← Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 Nat.card_pos)]
  refine le_trans ?_ hu
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, card_unique,
    Nat.cast_one]
  linarith

omit [NumberField K] in
theorem nearlyUnit_of_le_norm {j ρ : ℕ} [Finite (o.O j)] {z : TranscendenceDegreeOne.E.PadicFieldIntegerSubring (o.k j)}
    (hz : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖z.1‖) : NearlyUnit (ρ / r j) (o.π j z) := by
  have p₁ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have r₀ := (o.fin j).2.1
  have : Nontrivial (o.O j) := ⟨1, 0, fun e => ((o.ker j 1).1 ((map_one _).trans e)).not_gt
    (by simpa using inv_lt_one_of_one_lt₀ (one_lt_pow₀ p₁ r₀.ne'))⟩
  obtain ⟨q, q₂, hO, hq⟩ := MumfordTateTateForms.LU.card_pow (o.π j p) (r j)
    (by rw [← map_pow, o.ker, TranscendenceDegreeOne.E.N.norm_p]) fun z hz => by
      obtain ⟨z, rfl⟩ := o.surj j z
      rw [← map_mul, o.ker, Subring.coe_mul, norm_mul, ← pow_one (p : TranscendenceDegreeOne.E.PadicFieldIntegerSubring _),
        TranscendenceDegreeOne.E.N.norm_p, inv_mul_le_iff₀ (by positivity)] at hz
      rw [← map_pow]
      refine map_dvd _ (TranscendenceDegreeOne.E.N.dvd_of (hz.trans_eq ?_) (by rw [TranscendenceDegreeOne.E.N.norm_p]; positivity))
      rw [TranscendenceDegreeOne.E.N.norm_p,
        show (p : ℝ) ^ r j = p ^ 1 * p ^ (r j - 1) by rw [← pow_add]; congr 1; omega, mul_inv,
        mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨z', hz'⟩ := TranscendenceDegreeOne.E.N.dvd_of ((TranscendenceDegreeOne.E.N.norm_p ρ).trans_le hz)
    (lt_of_lt_of_le (by positivity) hz)
  intro Ω _
  have hle : q ^ ((r j - ρ) * card Ω) ≤ Nat.card (Set.range fun y : Ω → o.O j => o.π j z • y) :=
    (hq ρ Ω).ge.trans <| Nat.card_mono (Set.toFinite _) <| Set.range_subset_iff.2 fun v =>
      ⟨o.π j z' • v, by simp only [smul_smul, ← map_mul, ← hz', map_pow]⟩
  refine le_trans ?_ (Real.log_le_log (by positivity) (Nat.cast_le.2 hle))
  simp only [hO, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  calc _ = (r j - ρ : ℝ) * card Ω * Real.log q := by field_simp
    _ ≤ _ := by
      gcongr
      exact sub_le_iff_le_add.2 (by exact_mod_cast le_tsub_add)

def evalRed (w : FixedPlaceWindow m o) {J : ExponentialSizeIndexSets b} (κ : ExponentialSizeIndexSets b) {j : ℕ} (e : J.ι j → o.O j) :
    W.L.T (κ.mul J) j →o w.S.T κ j :=
  (w.S.mp (ι := κ.mul J) (evalMatrix (κ.ι j) e)).comp (w.D.v (κ.mul J) j).f

theorem e_evalRed (w : FixedPlaceWindow m o) {J κ : ExponentialSizeIndexSets b} {j : ℕ} (e : J.ι j → o.O j) (x) :
    w.S.e (evalRed w κ e x) = evalSub e (w.D.r j _ (m.e x)) :=
  (w.S.e_mp _ _).trans (congrArg _ (w.D.e_v x))

theorem eventually_val_evalRed {w : FixedPlaceWindow m o} (wf : WindowLaws₂ w) {J : ExponentialSizeIndexSets b} {H : ℕ → ℕ} {C₀ : ℝ}
    (bud : PeriodBoundConeSystems.Bud b (H ·)) (top : Tendsto (fun j => (H j : ℝ)) b.U atTop)
    (e : ∀ j, J.ι j → o.O j)
    (h : ∀ᶠ j in (b.U : Filter ℕ), Real.log (Real.log (Nat.card (o.O j))) ≤ C₀ * H j ∧
      (H j : ℝ) ^ 10 * card (J.ι j) ≤ 2 * Real.log (Nat.card (o.O j)) ∧
      ∀ c : J.ι j → 𝓞 K, c ≠ 0 → (∀ a (σ : K →+* ℂ), ‖σ (c a)‖ ≤ Real.exp ((H j : ℝ) ^ 4)) →
        NearlyUnit ((H j : ℝ) ^ 2)⁻¹ (∑ a, o.ρ₀ j (c a) * e j a))
    (κ : ExponentialSizeIndexSets b) (D ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g (H ·) (κ.mul J)).Low D j,
      2 * H j * (val x - val (evalRed w κ (e j) x)) ≤ ε := by
  obtain ⟨C, C₁, hC⟩ := exists_le_lg_evalSub dg K
  obtain ⟨D', small⟩ := κ.small
  have top' := top.const_mul_atTop (show 0 < ε / 8 by positivity)
  filter_upwards [h, small, top.eventually_ge_atTop C, top.eventually_ge_atTop 2,
    top'.eventually_ge_atTop (2 * C), top'.eventually_ge_atTop (C * (|D| + |D'| + C₀ + 4))]
    with j ⟨hlog, hg, unit⟩ small g₁ g₂ g₃ g₄ x hx
  have H₁ : (1 : ℝ) ≤ H j := by linarith
  have hJ : (1 : ℝ) ≤ card (J.ι j) := Nat.one_le_cast.2 card_pos
  have hκ : (1 : ℝ) ≤ card (κ.ι j) := Nat.one_le_cast.2 card_pos
  have hg' : 1 / 2 ≤ Real.log (Nat.card (o.O j)) := by
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 10) H₁) hJ]
  obtain ⟨k₁, k₂, k₃⟩ := parameters_le
    (h := |D| * H j + 1 + Real.log (1 + card (κ.ι j) * Real.log (Nat.card (o.O j)))) C₁ H₁
    (Nat.cast_nonneg _) g₃ g₄ hg (by
      linarith [log_one_add_mul_le hκ hg', mul_le_mul (le_abs_self D') (GK.H_le bud j).1
        (zero_le_one.trans (b.ge j)) (abs_nonneg _)])
  have low := (GK.low W bud).1 hx
  rw [← m.ε_e] at low
  have key := hC (κ := κ.ι j) (e j) (H j ^ 3) (|D| * H j) (ε / 8 / H j) (m.e x) (wf.idx j) low.1
    (low.2.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm))
    (by positivity) (by rw [Nat.cast_pow]; exact one_le_pow₀ H₁) (by linarith)
    (by rwa [Nat.cast_pow]) (by rwa [Nat.cast_pow])
    fun c c₀ hc => (unit c c₀ fun a σ => (hc a σ).trans (mul_two_pow_le_exp g₁ g₂)).mono k₁
  rw [← le_div_iff₀' (by positivity), m.val_e, UltrafilterModuleSystem.val_e, e_evalRed, sub_le_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key (inv_pos.2 (κ.pos j)).le)
  rw [card_prod, Nat.cast_mul]
  field_simp
  ring

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
