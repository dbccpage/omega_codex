import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisorPoles
import Gln.GaussianModel.RankTwo.Planes.Matrices.Main

noncomputable section

namespace Grand
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Weil
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {D E : Weil.Divisor K}
  {x y : τ → Qbar} {β : Type*}

open Nat in
theorem exists_rounding (τ : Scale) : ∃ m : ℝ → τ → ℤ, (∀ x, Tendsto (fun i => (m x i / τ.N i : ℝ)) τ.𝒰 (𝓝 x)) ∧
    ∀ x y, ∀ᶠ i in τ.𝒰, m (x + y) i = m x i + m y i := by
  obtain ⟨j, t, le⟩ := τ.exists_slow fun m => τ.tendsto_N.eventually_ge_atTop (m ! * m)
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let f : ℝ →ₗ[ℚ] τ → ℚ := b.constr ℚ fun x i => (j i)! * ⌊b x * τ.N i / (j i)!⌋
  have key (x : ℝ) : (∀ q : ℚ, ∀ᶠ i in τ.𝒰, ∃ z : ℤ, q * f x i = z) ∧ Tendsto (fun i => (f x i / τ.N i : ℝ)) τ.𝒰 (𝓝 x) := by
    induction b.mem_span x using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      simp only [f, Module.Basis.constr_basis]
      refine ⟨fun q => (t.eventually_ge_atTop q.den).mono fun i l => ?_, tendsto_iff_dist_tendsto_zero.2 <|
        squeeze_zero' (by simp) ?_ (tendsto_one_div_atTop_nhds_zero_nat.comp t)⟩
      · obtain ⟨d, e⟩ := dvd_factorial q.pos l
        exact ⟨q.num * d * ⌊b x * τ.N i / (j i)!⌋, by rw [e]; push_cast; rw [← q.mul_den_eq_num]; ring⟩
      filter_upwards [le, t.eventually_gt_atTop 0] with i l p
      have := τ.N_pos i
      have e (z : ℝ) : b x - (j i)! * z / τ.N i = (j i)! / τ.N i * (b x * τ.N i / (j i)! - z) := by field
      push_cast
      rw [_root_.dist_comm, Real.dist_eq, e, Int.self_sub_floor, abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
      refine (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
      rw [one_mul]; exact_mod_cast l
    | zero => exact ⟨fun _ => .of_forall fun _ => ⟨0, by simp⟩, by simp⟩
    | add x y _ _ h k =>
      exact ⟨fun q => ((h.1 q).and (k.1 q)).mono fun _ ⟨⟨a, u⟩, c, v⟩ => ⟨a + c, by simp [mul_add, u, v]⟩, by simpa [_root_.add_div] using h.2.add k.2⟩
    | smul r x _ h => simp only [map_smul]; exact ⟨fun q => by simpa [mul_assoc] using h.1 (q * r), by simpa [Rat.smul_def, mul_div] using h.2.const_mul (r : ℝ)⟩
  have int x : ∀ᶠ i in τ.𝒰, (⌊f x i⌋ : ℚ) = f x i := ((key x).1 1).mono fun i ⟨z, e⟩ => by rw [← one_mul (f x i), e]; simp
  refine ⟨fun x i => ⌊f x i⌋, fun x => (key x).2.congr' ((int x).mono fun i e => ?_), fun x y => (int y).mono fun i e => ?_⟩
  · simp only; rw [← e]; simp
  · simp only [map_add, Pi.add_apply]; rw [← e]; simp

def rounding (τ : Scale) : ℝ → τ → ℤ := (exists_rounding τ).choose

theorem tendsto_rounding (x : ℝ) : Tendsto (fun i => (rounding τ x i / τ.N i : ℝ)) τ.𝒰 (𝓝 x) := (exists_rounding τ).choose_spec.1 x

theorem rounding_add (x y : ℝ) : ∀ᶠ i in τ.𝒰, rounding τ (x + y) i = rounding τ x i + rounding τ y i := (exists_rounding τ).choose_spec.2 x y

structure HasLogs (e : K →+* Qbar) (D : Weil.Divisor K) (x : τ → Qbar) : Prop where
  ne (i) : x i ≠ 0
  poles : Poles e D x
  zeros : Poles e (-D) fun i => (x i)⁻¹

namespace HasLogs

protected theorem const {c : K} (n : c ≠ 0) : HasLogs e 0 fun _ : τ => e c := ⟨by simp [n], .const c, by simpa using Poles.const (τ := τ) (e := e) c⁻¹⟩

protected theorem one : HasLogs e 0 fun _ : τ => 1 := by simpa using HasLogs.const (τ := τ) (e := e) one_ne_zero

protected theorem mul (h : HasLogs e D x) (k : HasLogs e E y) : HasLogs e (D + E) fun i => x i * y i :=
  ⟨fun i => mul_ne_zero (h.ne i) (k.ne i), h.poles.mul k.poles, by simpa only [neg_add, mul_inv] using h.zeros.mul k.zeros⟩

protected theorem inv (h : HasLogs e D x) : HasLogs e (-D) fun i => (x i)⁻¹ := ⟨by simp [h.ne], h.zeros, by simpa using h.poles⟩

protected theorem div (h : HasLogs e D x) (k : HasLogs e E y) : HasLogs e (D - E) fun i => x i / y i := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul k.inv

protected theorem prod {s : Finset β} {D : β → Weil.Divisor K} {x : β → τ → Qbar} (h : ∀ a ∈ s, HasLogs e (D a) (x a)) :
    HasLogs e (∑ a ∈ s, D a) fun i => ∏ a ∈ s, x a i := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons, Finset.sum_cons] using h.1.mul (ih h.2)

protected theorem zpow {c : K} (n : c ≠ 0) {m : τ → ℤ} {t : ℝ} (h : Tendsto (fun i => (m i / τ.N i : ℝ)) τ.𝒰 (𝓝 t)) :
    HasLogs e (t • logs c) fun i => e c ^ m i :=
  ⟨fun _ => zpow_ne_zero _ (by simpa), .zpow c h, by simpa using Poles.zpow (e := e) c⁻¹ h⟩

protected theorem pow {c : K} (n : c ≠ 0) {m : τ → ℕ} {t : ℝ} (h : (Width.N τ).Ratio m t) : HasLogs e (t • logs c) fun i => e c ^ m i := by
  simpa using HasLogs.zpow (e := e) n (m := (m ·)) h

end HasLogs

variable (τ) in
open Classical in
def powers (s : Finset β) (c : β → Qbar) (w : β → ℝ) (i : τ) : Qbar := ∏ a ∈ s with c a ≠ 0, c a ^ rounding τ (w a) i

theorem hasLogs_powers (s : Finset β) (c : β → K) (w : β → ℝ) : HasLogs e (∑ a ∈ s, w a • logs (c a)) (powers τ s (fun a => e (c a)) w) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun a => e (c a) ≠ 0) fun a _ n z => by simp_all]
  exact .prod fun a m => .zpow (by simp_all) (tendsto_rounding _)

theorem powers_add (s : Finset β) (c : β → Qbar) (v w : β → ℝ) :
    ∀ᶠ i in τ.𝒰, powers τ s c (fun a => v a + w a) i = powers τ s c v i * powers τ s c w i := by
  filter_upwards [s.eventually_all.2 fun a _ => rounding_add (v a) (w a)] with i h
  rw [powers, powers, powers, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a m => by rw [h a (by simp_all), zpow_add₀ (by simp_all)]

variable (W) in
def number (x : τ → Qbar) : Auto L := Classical.epsilon fun a => ∀ Q (F : RankTwoForms.Planes.Frame W Q), a.1 = F.act fun i => x i • 1

theorem val_number (h : Adm x) (n : ∀ i, x i ≠ 0) {Q} (F : RankTwoForms.Planes.Frame W Q) : (number W x).1 = F.act fun i => x i • 1 :=
  have i := F.injective_scalar h (.of_forall n)
  Classical.epsilon_spec (p := fun a : Auto L => ∀ Q (F : RankTwoForms.Planes.Frame W Q), a.1 = F.act fun i => x i • 1)
    ⟨Auto.ofMap _ ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩, fun _ G => F.scalar_eq G h⟩ Q F

instance instNonemptyFrame_gaussianModel (Q) : Nonempty (RankTwoForms.Planes.Frame W Q) := (RankTwoForms.Planes.Frame.exists_fresh Q W Set.countable_empty).nonempty

namespace HasLogs
variable (h : HasLogs e D x) (k : HasLogs e E y)
include h

theorem val_eq {Q} (F : RankTwoForms.Planes.Frame W Q) : (number W x).1 = F.act fun i => x i • 1 := val_number h.poles.adm h.ne F

theorem on_number : On ∅ (number W x).1.graph := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  rw [h.val_eq F]; exact F.on_scalar h.poles.adm

theorem hasSize : HasSize (number W x).1.graph (Weil.deg (D ⊔ 0)) 0 := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  rw [h.val_eq F, ← F.op_block]
  exact .of_height_le₂ (F.bdl_hasMap_op _ _ (.scalar h.poles.adm)) ((Weil.ht_graph_le F _ _ (.scalar (h.poles.mono le_sup_left)) le_sup_right).trans (by simp))

include k

theorem number_congr (eq : ∀ᶠ i in τ.𝒰, x i = y i) : number W x = number W y := Units.ext <| by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  rw [h.val_eq F, k.val_eq F]; exact F.act_congr (.scalar h.poles.adm) (eq.mono fun _ e => by rw [e])

theorem number_mul : (number W fun i => x i * y i) = number W x * number W y := Units.ext <| by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  rw [Units.val_mul, h.val_eq F, k.val_eq F, (h.mul k).val_eq F, ← F.act_mul (.scalar h.poles.adm) (.scalar k.poles.adm)]
  simp only [Matrix.smul_mul, one_mul, mul_smul]

end HasLogs

theorem matrixClass_mul_of_scalar {Ω : Lin} [Sited Ω] {a : Auto Ω} (o : On ∅ a.1.graph) (b : Auto Ω) : matrixClass (a * b) = matrixClass a * matrixClass b := matrixClass_mul_of_indep ⟨∅, o, by simp⟩

theorem Auto.commute_of_scalar {Ω : Lin} [Tensor Ω] {a : Auto Ω} (o : On ∅ a.1.graph) (b : Auto Ω) : Commute a b := Auto.commute ⟨∅, o, by simp⟩

end Grand
