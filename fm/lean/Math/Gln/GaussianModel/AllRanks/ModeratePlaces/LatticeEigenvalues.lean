import Gln.GaussianModel.AllRanks.ModeratePlaces.LatticeLimit
import Gln.GaussianModel.AllRanks.ModeratePlaces.MeasurableLaws
import Gln.GaussianModel.QuaternionForms.Spectral.Main

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Polynomial
open scoped ENNReal

variable {L : Type} [CField L] {B : CSubring L}

variable (B) in
structure Eigen where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  E : X → Type
  [field : ∀ x, VField (E x)]
  val (x) : B.Ty →ᵣ E x
  measurable (b) : LawMeasurable (val · b)
  const (x c) : 0 ≤ v (val x (B.ofConst c))
  rank (b : B.Ty) : ∀ᵐ x ∂μ, ‖val x b‖ = ‖(b : L)‖

attribute [instance] Eigen.space Eigen.prob Eigen.field

theorem exists_witness (b : B.Ty) : ∃ u : B.Ty, IsUnit (u : L) ∧ ∀ (E : Type) [OpField E] (x : B.Ty →ᵣ E), IsUnit (x u) → ‖(b : L)‖ ≤ ‖x b‖ := by
  obtain ⟨e, γ, δ, i, -, r, q⟩ := Special.Place.exists_block B.serves B.incl b
  have k (E : Type) [OpField E] (x : B.Ty →ᵣ E) (c : B.Ty) :
      ‖x (B.ofConst e * c * B.ofConst e + (1 - B.ofConst e))‖ = ‖x (B.ofConst e * c * B.ofConst e)‖ + (1 - ‖(b : L)‖) := by
    have j : x (B.ofConst e) * x (B.ofConst e) = x (B.ofConst e) := by rw [← map_mul, ← map_mul, i]
    rw [map_add, rank_add_of_blocks (e := x (B.ofConst e)) (f := x (B.ofConst e)) (by simp [← mul_assoc, j]) (by simp [mul_sub, j])
      (by simp [mul_assoc, j]) (by simp [sub_mul, j]), map_sub, map_one, rank_one_sub j]
    exact congrArg (fun t => _ + (1 - t)) (((x.comp B.ofConst).rank_map e).trans r)
  refine ⟨B.ofConst e * (B.ofConst γ * b * B.ofConst δ) * B.ofConst e + (1 - B.ofConst e), isUnit_iff_rank.2 ((k _ B.incl _).trans ?_), fun E _ x u => ?_⟩
  · simp only [← mul_assoc, q]; simp
  · rw [isUnit_iff_rank, k] at u
    simp only [map_mul] at u
    linarith [(rank_mul_le_mid (x (B.ofConst e)) _ (x (B.ofConst e))).trans (rank_mul_le_mid (x (B.ofConst γ)) (x b) (x (B.ofConst δ)))]

section Shift

variable {E : Type} [VField E] {w b : E} {c : 𝒪 E} {a : ℕ} (h : Within 1 1 w) (e : (c : E) = w ^ a * b)
include h e

private theorem rks_shift (s) : rks s b = rks (s + a) (c : E) := by simp [e, (h.pow a).rks_mul_left]

private theorem pole_shift : pole b = .ofReal (a - lenTo a (c : E)) := by
  rw [← poleAt_eq_sub_lenTo c.v_nonneg, e, (h.pow a).poleAt_mul_left]; simp [pole_eq_poleAt]

private theorem len_shift : a + len b = len (c : E) + pole b := by
  have k := h.pow a
  simpa [← e, k.len_le.antisymm (le_len k.le), pole_eq_zero.2 (le_v_of_le k.le (by simp))] using (len_mul_add_pole (w ^ a) b).symm

private theorem le_shift : (-a : ℝ) ≤ v b := le_v_iff_rks.2 fun s l => (rks_shift h e s).trans (rks_eq_zero_of_le (r := 0) c.v_nonneg (by linarith))

end Shift

scoped instance polynomialRing {A : Type} [NRing A] : NRing A[X] where
  lies p := (Nominal.lies fun n => p.coeff n).of fun _ e => ext (congrFun e)
  commute {p q} h := ext fun n => by
    have k {p : A[X]} (n) (g : 𝔖) (e : g • p = p) : g • p.coeff n = p.coeff n := congrArg (coeff · n) e
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ => ((h.of (k _)).symm.of (k _)).symm.comm

namespace Filtered

variable (M : Filtered B)

def Degree (a : ℕ) (b : B.Ty) : Prop := ∀ g : 𝔖, (-a : ℝ) ≤ v (M.act (g • b))

def rees : NSubring B.Ty[X] where
  carrier := {p | ∀ n, M.Degree n (p.coeff n)}
  zero_mem' _ _ := by simp
  one_mem' n _ := by cases n <;> simp [coeff_one]
  neg_mem' h n g := by simpa using h n g
  add_mem' h k n g := by simpa using le_v_add (h n g) (k n g)
  mul_mem' h k n g := by
    simp only [coeff_mul, Finset.smul_sum, map_sum, smul_mul', map_mul]
    exact le_v_sum fun i m => le_v_mul_of_le (h _ g) (k _ g) (by simp [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, add_comm])
  smul_mem' g _ h n k := by simpa [mul_smul] using h n (k * g)

variable {M} {a : ℕ} {b : B.Ty}

def Degree.term (h : M.Degree a b) : M.rees := ⟨monomial a b, fun n => by rw [coeff_monomial]; split; exacts [‹a = n› ▸ h, fun _ => by simp]⟩

theorem degree_one : M.Degree 1 1 := fun _ => le_v_of_le (s := 0) (by simp) (by simp)

theorem exists_value {F : Type} [OpField F] (y : M.rees →ᵣ F) (u : IsUnit (y degree_one.term)) :
    ∃ z : B.Ty →ᵣ F, ∀ {a b} (h : M.Degree a b), y h.term = y degree_one.term ^ a * z b := by
  have f (g : 𝔖) : g • y degree_one.term = y degree_one.term := by rw [← map_smul]; exact congrArg _ (Subtype.ext (by simp [Degree.term, smul_monomial]))
  have (b : B.Ty) : ∃ z, ∀ {a} (p : M.rees), p.1 = monomial a b → y p = y degree_one.term ^ a * z := by
    obtain ⟨a, h : M.Degree a b⟩ := M.bounded b
    obtain ⟨z, e⟩ := (u.pow a).dvd (a := y h.term)
    refine ⟨z, fun {n} p q => (u.pow a).mul_left_cancel ?_⟩
    rw [(Commute.pow_pow_self _ a n).left_comm, ← e]
    simp only [← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp [Degree.term, q, monomial_mul_monomial, add_comm]))
  choose z e using this
  generalize y degree_one.term = w at *
  choose d h using show ∀ b, ∃ a, M.Degree a b from M.bounded
  refine ⟨⟨.mk' ⟨⟨z, by simpa using (e 1 (a := 0) 1 (by simp)).symm⟩, fun b c => (u.pow (d b + d c)).mul_left_cancel ?_⟩
    fun b c => (u.pow (d b + d c)).mul_left_cancel ?_, fun g b => (u.pow (d b)).mul_left_cancel ?_⟩, fun h => e _ _ rfl⟩ <;> try dsimp
  · rw [← e _ ((h b).term * (h c).term) (monomial_mul_monomial ..), map_mul, e b _ rfl, e c _ rfl, pow_add,
      ((Apart.of_fixed f).commute.pow_left _).symm.mul_mul_mul_comm]
  · have p : M.Degree (d b + d c) b := fun g => le_v_of_le (h b g) (by simp)
    have q : M.Degree (d b + d c) c := fun g => le_v_of_le (h c g) (by simp)
    rw [← e _ (p.term + q.term) (map_add _ b c).symm, map_add, e b _ rfl, e c _ rfl, mul_add]
  · change w ^ d b * z (g • b) = w ^ d b * g • z b
    rw [← e _ (g • (h b).term) (smul_monomial ..), map_smul, e b _ rfl]; simp [smul_pow', f]

variable (M)

theorem exists_act : ∃ (F : Type) (_ : VField F) (j : M.E →ᵥ F) (w : F) (ρ : Act M.rees (𝒪 F)), Within 1 1 w ∧
    ∀ {a b} (p : M.rees), p.1 = monomial a b → (ρ p : F) = w ^ a * j (M.act b) := by
  obtain ⟨F, _, -, j, w, f, k, -⟩ := exists_scalars M.E
  let e : B.Ty[X] →+* F := eval₂RingHom' (j.toRingHom.comp M.act.toRingHom) (w 1) fun _ => (Apart.of_fixed (f 1)).commute.symm
  have m (a b) : e (monomial a b) = w 1 ^ a * j (M.act b) := (eval₂_monomial ..).trans ((Apart.of_fixed (f 1)).commute.pow_left _).symm
  refine ⟨F, _, j, w 1, .of M.act (fun p => .mk (e p) ?_) (fun _ _ => 𝒪.ext (map_add e ..)) (fun _ _ => 𝒪.ext (map_mul e ..)) fun g h p => 𝒪.ext ?_,
    k 1, fun p q => (congrArg e q).trans (m ..)⟩
  · rw [p.1.as_sum_support, map_sum]
    exact le_v_sum fun a _ => m a _ ▸ le_v_mul_of_le (r := 0) (s' := -a) ((k 1).pow a).le (by simpa using p.2 a 1) (by simp)
  change e (g • p.1) = g • e p.1
  induction p.1 using Polynomial.induction_on' with
  | add _ _ p q => simp [p, q]
  | monomial a b => simp [smul_monomial, m, smul_pow', f, Act.smul_eq_iff.1 h]

set_option maxHeartbeats 600000 in
theorem exists_eigen : ∃ S : Eigen B, ∀ b, (∀ a, M.Degree a b → ∀ x, (-a : ℝ) ≤ v (S.val x b)) ∧
    (∃ g : 𝔖, ∫⁻ x, pole (S.val x b) ∂S.μ ≤ pole (M.act (g • b)) ∧ ∫⁻ x, len (S.val x b) ∂S.μ ≤ len (M.act (g • b))) ∧
    ∀ l : ℝ, (∀ (n : ℕ) c, IsPow b n c → .ofReal (n * l) ≤ pole (M.act c)) → .ofReal l ≤ ∫⁻ x, pole (S.val x b) ∂S.μ := by
  classical
  obtain ⟨F, _, j, w, ρ, hw, hρ⟩ := M.exists_act
  have : ρ.Unital := ⟨𝒪.ext (by simpa using hρ (a := 0) (b := 1) 1 (by simp))⟩
  have away {a b} (h : M.Degree a b) (p : b ⫫ ρ) : h.term ⫫ ρ := p.of fun g e => Subtype.ext (by simp [Degree.term, smul_monomial, e])
  have good : ∀ᵐ x : Pt _ ∂ρ.measure, Within 1 1 (x degree_one.term) := ρ.ae_mem_support.mono fun x m =>
    Act.within_of_support m (away _ one_apart) (by simpa [hρ degree_one.term rfl])
  obtain ⟨y, my, ey, hy⟩ : ∃ y : Pt M.rees → Pt M.rees, Measurable y ∧ (∀ᵐ x ∂ρ.measure, y x = x) ∧ ∀ x, Within 1 1 (y x degree_one.term) :=
    ⟨fun x => if Within 1 1 (x degree_one.term) then x else good.exists.choose, .ite (Pt.isClosed_within ..).measurableSet measurable_id measurable_const,
      good.mono fun _ h => by simp [h], fun x => iteInduction (motive := fun x : Pt _ => Within 1 1 (x _)) id fun _ => good.exists.choose_spec⟩
  choose z hz using fun x => exists_value ((𝒪.incl _).comp (y x).hom) (hy x).unit
  replace hz (x) {a b} (h : M.Degree a b) : ((y x).hom h.term : (y x).Field) = y x degree_one.term ^ a * z x b := hz x h
  have bound : ∀ b, ∃ a, M.Degree a b := M.bounded
  have meas (b) : LawMeasurable (z · b) := fun s => by
    obtain ⟨a, h⟩ := bound b
    simp only [fun x => rks_shift (hy x) (hz x h)]
    exact (Pt.upperSemicontinuous_rks _ _).measurable.comp my
  have poles {a b} (h : M.Degree a b) : ∫⁻ x, pole (z x b) ∂ρ.measure = .ofReal (∫ x, a - x.lenTo a h.term ∂ρ.measure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (Act.integrable_measure (by fun_prop)) (.of_forall fun x => by simp [x.lenTo_le])]
    exact lintegral_congr_ae (ey.mono fun x e => by dsimp only; rw [pole_shift (hy x) (hz x h), Pt.lenTo_hom, e])
  have up {b} (p : b ⫫ ρ) : ∫⁻ x, pole (z x b) ∂ρ.measure ≤ pole (M.act b) ∧ ∫⁻ x, len (z x b) ∂ρ.measure ≤ len (M.act b) := by
    obtain ⟨a, h⟩ := bound b
    have l : ∫⁻ x, pole (z x b) ∂ρ.measure ≤ pole (j (M.act b)) := by
      grw [poles h, pole_shift hw (hρ h.term rfl), Act.integral_sub_lenTo_le (away h p) (by simp)]
    refine ⟨by simpa using l, ENNReal.le_of_add_le_add_left (ENNReal.natCast_ne_top a) ?_⟩
    grw [← j.len_map, len_shift hw (hρ h.term rfl), ← l, Act.len_apply (away h p), ← lintegral_add_left (by fun_prop)]
    refine le_trans (b := ∫⁻ x, a + len (z x b) ∂ρ.measure) (by simp [lintegral_add_left]) (lintegral_mono_ae (ey.mono fun x e => ?_))
    rw [len_shift (hy x) (hz x h), Pt.len_hom, show (y x).len h.term = x.len h.term by rw [e]]
  have low (b : B.Ty) : ∀ᵐ x ∂ρ.measure, ‖(b : L)‖ ≤ ‖z x b‖ := by
    obtain ⟨u, i, k⟩ := exists_witness b
    obtain ⟨g, p⟩ := exists_apart_copy u ρ
    filter_upwards [ae_lt_top (meas _).len (ne_top_of_le_ne_top (Valued.LengthLaw.pole_ne_top ((bound u).choose_spec g))
      ((up p).2.trans (M.len_le (by simpa))))] with x l
    exact k _ _ (isUnit_of_len (by simpa using l.ne))
  refine ⟨⟨_, ρ.measure, _, z, meas, fun x c => ?_, fun b => ?_⟩, fun b => ⟨fun a h x => le_shift (hy x) (hz x h), ?_, fun l k => ?_⟩⟩
  · have h : M.Degree 0 (B.ofConst c) := fun g => by simpa using M.const (g • c)
    simpa using le_shift (hy x) (hz x h)
  · obtain ⟨g, p⟩ := exists_apart_copy b ρ
    obtain ⟨a, h⟩ := bound (g • b)
    have e : ∀ᵐ x : Pt _ ∂ρ.measure, ‖x h.term‖ = ‖z x b‖ := ey.mono fun x e =>
      (congrArg (fun x : Pt _ => ‖x h.term‖) e).symm.trans (by simp [hz x h, rank_unit_mul ((hy x).unit.pow a)])
    have l : ∀ᵐ x : Pt _ ∂ρ.measure, ‖(b : L)‖ ≤ ‖x h.term‖ := by filter_upwards [e, low b] with x e l using e ▸ l
    have i : Integrable (fun x : Pt _ => ‖x h.term‖) ρ.measure :=
      .of_bound (Pt.lowerSemicontinuous_rank _).measurable.aestronglyMeasurable 1 (by simp [GaussianFoundations.Laurent.rank_le_one])
    have u := Act.integral_rank_le (away h p)
    grw [hρ h.term rfl, rank_mul_le_right, j.rank_map, M.rank_le] at u
    filter_upwards [e, (integral_eq_iff_of_ae_le (integrable_const _) i l).1 ((integral_mono_ae (integrable_const _) i l).antisymm (by simpa using u))]
      with x e k using (k.trans e).symm
  · exact (exists_apart_copy b ρ).imp fun g p => by simpa using up p
  obtain ⟨a, h⟩ := bound b
  choose p i o using fun n => exists_isPow h.term n ρ
  have q {n p} (i : IsPow h.term n p) : ∃ c, IsPow b n c ∧ p.1 = monomial (n * a) c := by
    induction i with
    | zero => exact ⟨1, .zero, by simp⟩
    | succ g _ o k =>
      obtain ⟨c, k, e⟩ := k
      have f {p : M.rees} {a c} (e : p.1 = monomial a c) (g : 𝔖) (f : g • p = p) : g • c = c := by simpa [e] using congrArg (·.1.coeff a) f
      exact ⟨_, k.succ g ((o.of (f e)).symm.of (f (smul_monomial ..))).symm, by simp [e, Degree.term, smul_monomial, monomial_mul_monomial, add_mul]⟩
  have t := le_of_tendsto (b := a - l) (Act.tendsto_lenTo_pow i o a) <| (eventually_gt_atTop 0).mono fun n o => by
    obtain ⟨c, i, e⟩ := q (i n)
    have := k n c i
    rw [← j.pole_map, pole_shift hw (hρ _ e), ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (lenTo_le (by positivity) _))] at this
    rw [Act.pad_eq, div_le_iff₀ (by simpa)]; push_cast at this; linarith
  refine (ENNReal.ofReal_le_ofReal ?_).trans (poles h).ge
  rw [integral_sub (by simp) (Act.integrable_measure (by fun_prop)), integral_const, probReal_univ, one_smul, le_sub_comm,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (by simp)) (by fun_prop)]
  exact (ENNReal.toReal_mono (Parts.lintegral_min_ne_top _) (lintegral_mono fun x =>
    le_min (x.lenTo_le_len ..) (ENNReal.ofReal_le_ofReal (x.lenTo_le (by simp) _)))).trans t

end Filtered

end Grand.Place
