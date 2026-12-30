import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.ValuationRingReduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2MC4
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem norm_tsum_sub_constant_term_lt_one [IsUltrametricDist B] [CompleteSpace B] {g : ℕ → B} (hg : ∀ n, ‖g n‖ ≤ 1)
    {z : B} (hz : ‖z‖ < 1) : ‖(∑' n : ℕ, g n * z ^ n) - g 0‖ < 1 := by
  have hsum : Summable fun n : ℕ => g n * z ^ n :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) fun n => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hg n)
  rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_) hz
  rw [norm_mul, norm_pow, pow_succ]
  calc ‖g (n + 1)‖ * (‖z‖ ^ n * ‖z‖) ≤ 1 * (1 * ‖z‖) := by
        gcongr
        · exact hg _
        · exact pow_le_one₀ (norm_nonneg _) hz.le
    _ = ‖z‖ := by ring

theorem norm_algebraMap_residue_eq_one₂ (U : TiltedModelCover X Y) {d : κ} (hd : d ≠ 0) : ‖algebraMap κ B d‖ = 1 := by
  obtain ⟨w, rfl⟩ := b.ok.2.1 d
  have hwu : ‖b.j (w : Ω)‖ = 1 := by
    have h1 : ‖b.j (w : Ω)‖ ≤ 1 := (b.ok.2.2.1 w).1 w.2
    by_contra hne
    have hlt : ‖b.j (w : Ω)‖ < 1 := lt_of_le_of_ne h1 hne
    have hnu : ¬ IsUnit w := by
      intro hu
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv1 : ‖b.j (v : Ω)‖ ≤ 1 := (b.ok.2.2.1 v).1 v.2
      have : (w : Ω) * v = 1 := by rw [← Subring.coe_mul, hv]; rfl
      have h2 : ‖b.j (w : Ω)‖ * ‖b.j (v : Ω)‖ = 1 := by rw [← norm_mul, ← map_mul, this, map_one, norm_one]
      nlinarith [norm_nonneg (b.j (w : Ω)), norm_nonneg (b.j (v : Ω))]
    have : IsLocalHom b.r := b.ok.1.2.2
    exact hnu ((isUnit_map_iff b.r w).1 (Ne.isUnit hd))
  have hal : IsAlgebraic ℚ_[l] (b.j (w : Ω)) := (b.ok.2.2.2 _).1 ⟨_, rfl⟩
  have h := (norm_rd_le_one_and_eq_one U hal hwu.le).2 hwu
  have e1 := U.xt.2.1 w
  rw [e1] at h
  exact h

theorem place_value_inv {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) {f : L} {c : K} (h : Val Q f c)
    (hc : c ≠ 0) : Val Q f⁻¹ c⁻¹ := by
  have hf := valuation_eq_one_of_value_ne_zero₃ Q h hc
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, map_zero] at hf; exact zero_ne_one hf
  show Q.1.valuation (f⁻¹ - algebraMap K L c⁻¹) < 1
  have e : f⁻¹ - algebraMap K L c⁻¹ = -(f - algebraMap K L c) * f⁻¹ * algebraMap K L c⁻¹ := by
    rw [map_inv₀]; field_simp [hf0, (map_ne_zero (algebraMap K L)).2 hc]; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, hf, inv_one, mul_one, LtL_E2_A.cst_one Q (inv_ne_zero hc), mul_one]
  exact h

theorem val_place_pow {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) {f : L} {c : K} (h : Val Q f c)
    (n : ℕ) : Val Q (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using LtL_E2_A.val_cst Q (1 : K)
  | succ n ih => rw [pow_succ, pow_succ]; exact LtL_E2_A.val_mul Q ih h

theorem exists_value_near_at_disc_point (U : TiltedModelCover X Y) (j : Fin (r + 1)) {a : F} (haV : a ∈ M.V (X.w j).1) (c₀ : b.O)
    (hv : Val (X.w j).2 (M.red (X.w j).1 a) (b.r c₀)) {z : B} (hz : ‖z‖ < 1) :
    ∃ v, Val (U.Q j z) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 a)) v ∧ ‖v - algebraMap κ B (b.r c₀)‖ < 1 := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have : CompleteSpace B := Y.tt.1.ul.1.2.1
  obtain ⟨hc0, hneg⟩ := ((((X.xp.2.2 a).2.2.2 j).2.2 haV c₀).1 hv)
  have hb := (((X.xp.2.2 a).2.2.2 j).1).1 haV
  obtain ⟨k', hk'⟩ := (X.xp.2.2 a).2.1
  refine ⟨_, (U.pt j z hz).2 a haV hneg, ?_⟩
  have hg : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex a) j n)‖ ≤ 1 := fun n =>
    (norm_rd_le_one_and_eq_one U (isAlgebraic_of_mem_finite_extension (hk' j n)) (hb n)).1
  have hj0 : ‖b.j (c₀ : Ω)‖ ≤ 1 := (b.ok.2.2.1 c₀).1 c₀.2
  have h0 : U.rd (S.C.co (X.ex a) j ((0 : ℕ) : ℤ)) = algebraMap κ B (b.r c₀) := by
    rw [Nat.cast_zero, rd_eq_of_norm_sub_lt_one U (isAlgebraic_of_mem_finite_extension (hk' j 0)) ((b.ok.2.2.2 _).1 ⟨_, rfl⟩) (hb 0) hj0 hc0]
    exact U.xt.2.1 c₀
  rw [← h0]
  exact norm_tsum_sub_constant_term_lt_one hg hz

theorem chart_disc_place_eq_inv (j : Fin (r + 1)) : M.ch (X.w j) = M.t⁻¹ := by
  have h : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  unfold GaussModel.ch; rw [if_neg h]

theorem exists_function_separating_disc_points (U : TiltedModelCover X Y) {j j' : Fin (r + 1)} (hjj : j ≠ j') {z z' : B} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) :
    ∃ a : F, ∃ v v' : B, Val (U.Q j z) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 a)) v ∧
      Val (U.Q j' z') (algebraMap _ (U.L (X.w j').1) (M.red (X.w j').1 a)) v' ∧ v ≠ v' := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hw : X.w j' ≠ X.w j := fun h => hjj (X.pl.2.2.1 h).symm
  have hns : ¬ M.SameChartValues (X.w j) (X.w j') := fun h => hw ((X.pl.2.2.2.2 j).1.1 _ h)
  unfold GaussModel.SameChartValues at hns
  push Not at hns
  obtain ⟨a, ha, hna⟩ := hns
  have ha' : a ∈ IntegralOverChart b (M.ch (X.w j')) := by rw [chart_disc_place_eq_inv] at ha ⊢; exact ha
  have hm := red_mem_of_integralOverChart (X.w j) ha
  have hm' := red_mem_of_integralOverChart (X.w j') ha'
  obtain ⟨-, -, hκ, -, -, hFf, -⟩ := U.xt.1 (X.w j).1
  obtain ⟨-, -, -, -, -, hFf', -⟩ := U.xt.1 (X.w j').1
  have : IsAlgClosed κ := hκ
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hFf (X.w j).2 hm
  obtain ⟨c', hc'⟩ := PadicSections.V.CPDeg1_value hFf' (X.w j').2 hm'
  have hcc : c ≠ c' := by
    rintro rfl; exact hna c hc hc'
  obtain ⟨c₀, rfl⟩ := b.ok.2.1 c
  obtain ⟨c₀', rfl⟩ := b.ok.2.1 c'
  obtain ⟨v, hv, hvn⟩ := exists_value_near_at_disc_point U j (mem_V_of_mem_integralOverChart M _ _ _ ha) c₀ hc hz
  obtain ⟨v', hv', hvn'⟩ := exists_value_near_at_disc_point U j' (mem_V_of_mem_integralOverChart M _ _ _ ha') c₀' hc' hz'
  refine ⟨a, v, v', hv, hv', fun hvv => ?_⟩
  rw [← hvv] at hvn'
  have h1 := norm_algebraMap_residue_eq_one₂ U (sub_ne_zero.2 hcc)
  rw [map_sub] at h1
  have e : algebraMap κ B (b.r c₀) - algebraMap κ B (b.r c₀') = (v - algebraMap κ B (b.r c₀')) + -(v - algebraMap κ B (b.r c₀)) := by ring
  rw [e] at h1
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hvn' (by rw [norm_neg]; exact hvn))
  rw [h1] at this
  exact lt_irrefl _ this

theorem value_ta_at_disc_point (U : TiltedModelCover X Y) (j : Fin (r + 1)) {z : B} (hz : ‖z‖ < 1) :
    Val (U.Q j z) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) z := by
  have hco : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have hV : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  have hneg : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
    rw [hco, Pi.single_eq_of_ne (by omega)]; simp
  have hv := (U.pt j z hz).2 (X.ta j) hV hneg
  have hs : (∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j)) j n) * z ^ n) = z := by
    rw [tsum_eq_single 1 (fun n hn => by
      rw [hco, Pi.single_eq_of_ne (by omega), rd_zero₂, zero_mul])]
    rw [hco]; simp [rd_one₂]
  rwa [hs] at hv

theorem red_pow₂ (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (n : ℕ) : M.red i (a ^ n) = M.red i a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, reduction_eq_residueMap M i (M.V i).one_mem]; exact map_one _
  | succ n ih => rw [pow_succ, pow_succ, gaussModel_red_mul₃ M i ((M.V i).pow_mem ha n) ha, ih]

theorem norm_coeff_sub_coeff_expansion_lt_one {x : F} {x' : S.K} (hx' : ‖x' - X.ex x‖ ≤ ρ) (j : Fin (r + 1)) (m : ℤ) :
    ‖S.C.co x' j m - S.C.co (X.ex x) j m‖ < 1 := by
  have hρ : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hx'
  have := (S.C.nr (x' - X.ex x) ρ hρ0).1 hx' j m
  rw [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  exact this.trans_lt hρ

theorem expansion_coeff_bounds_of_pole_orders {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ)
    (hSh : IsModelMapWithOrders E S x' y' e) (j : Fin (r + 1)) :
    (∀ m, ‖S.C.co (X.ex x) j m‖ ≤ 1) ∧ (∀ m, ‖S.C.co (X.ex y) j m‖ ≤ 1) ∧
    (∀ m : ℤ, m < -(2 * e j : ℤ) → ‖S.C.co (X.ex x) j m‖ < 1) ∧ (∀ m : ℤ, m < -(3 * e j : ℤ) → ‖S.C.co (X.ex y) j m‖ < 1) ∧
    (0 < e j → ‖S.C.co (X.ex x) j (-(2 * e j : ℤ))‖ = 1) := by
  have h1x : ∀ m, ‖S.C.co x' j m‖ ≤ 1 := fun m => (S.C.nr x' 1 zero_le_one).1 hSh.2.2.1 j m
  have h1y : ∀ m, ‖S.C.co y' j m‖ ≤ 1 := fun m => (S.C.nr y' 1 zero_le_one).1 hSh.2.2.2.1 j m
  have hb : ∀ {c c' : ℂ_[l]}, ‖c‖ ≤ 1 → ‖c - c'‖ < 1 → ‖c'‖ ≤ 1 := fun {c c'} h hd => by
    have : c' = c + -(c - c') := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rw [norm_neg]; exact hd.le))
  obtain ⟨hS, hl⟩ := hSh.2.2.2.2.2 j
  exact ⟨fun m => hb (h1x m) (norm_coeff_sub_coeff_expansion_lt_one hx' j m), fun m => hb (h1y m) (norm_coeff_sub_coeff_expansion_lt_one hy' j m),
    fun m hm => norm_lt_one_of_norm_sub_lt_one (norm_coeff_sub_coeff_expansion_lt_one hx' j m) ((hS m).2.2.1 hm),
    fun m hm => norm_lt_one_of_norm_sub_lt_one (norm_coeff_sub_coeff_expansion_lt_one hy' j m) ((hS m).2.2.2 hm),
    fun he => norm_eq_one_of_close_to_unit (norm_coeff_sub_coeff_expansion_lt_one hx' j _) (hl he)⟩

theorem exists_value_x_one_lt_norm (U : TiltedModelCover X Y) {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx : x ∈ IntegralOverChart b M.t)
    (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e) (j : Fin (r + 1)) (he : 0 < e j)
    {z : B} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∃ ν : B, Val (U.Q j z) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) ν ∧ 1 < ‖ν‖ := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have : CompleteSpace B := Y.tt.1.ul.1.2.1
  obtain ⟨hb, -, hneg, -, hlead⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  have hxV := mem_part_ring_of_integralOverChart M (X.w j).1 x hx
  have hmem := ta_pow_mul_mem_discRegularFunctions (X := X) j (2 * e j) hxV (fun n hn => hneg n (by push_cast at hn ⊢; omega))
  have hv := (U.pt j z hz).2 _ hmem.1 hmem.2
  obtain ⟨k', hk'⟩ := (X.xp.2.2 (X.ta j ^ (2 * e j) * x)).2.1
  have hg : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j n)‖ ≤ 1 := fun n => by
    refine (norm_rd_le_one_and_eq_one U (isAlgebraic_of_mem_finite_extension (hk' j n)) ?_).1
    rw [coeff_expansion_ta_pow_mul]; exact hb _
  have hg0 : ‖U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j ((0 : ℕ) : ℤ))‖ = 1 := by
    refine (norm_rd_le_one_and_eq_one U (isAlgebraic_of_mem_finite_extension (hk' j 0)) ?_).2 ?_
    · rw [coeff_expansion_ta_pow_mul]; exact hb _
    · rw [coeff_expansion_ta_pow_mul]; convert hlead he using 3; push_cast; ring
  have hv1 := norm_tsum_eq_one_of_unit_constant_term hg hg0 hz
  set v₁ := ∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j n) * z ^ n
  have hta := value_ta_at_disc_point U j hz
  set tL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))
  have hzn : z ^ (2 * e j) ≠ 0 := pow_ne_zero _ hz0
  have hinv := place_value_inv _ (val_place_pow _ hta (2 * e j)) hzn
  have hprod := LtL_E2_A.val_mul _ hv hinv
  have htV : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  have htL0 : tL ≠ 0 := by
    intro h0
    have := valuation_eq_one_of_value_ne_zero₃ _ hta hz0
    rw [h0, map_zero] at this; exact zero_ne_one this
  have e1 : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (2 * e j) * x)) * (tL ^ (2 * e j))⁻¹ =
      algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x) := by
    rw [gaussModel_red_mul₃ M _ ((M.V _).pow_mem htV _) hxV, red_pow₂ _ htV, map_mul, map_pow]
    field_simp [pow_ne_zero _ htL0]
    exact mul_comm _ _
  rw [e1] at hprod
  refine ⟨_, hprod, ?_⟩
  rw [norm_mul, norm_inv, norm_pow, hv1, one_mul]
  exact one_lt_inv₀ (pow_pos (norm_pos_iff.2 hz0) _) |>.2 (pow_lt_one₀ (norm_nonneg _) hz (by omega))
end U2MC4
end PadicSections.G.LocalCurveModels
