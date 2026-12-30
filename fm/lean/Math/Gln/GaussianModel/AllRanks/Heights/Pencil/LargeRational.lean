import Gln.GaussianModel.RankTwo.Points.Line.AgreementPlaces
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand.Pencil
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Finset Real
open GaussianFoundations.Motives (Qbar)
open RankTwoForms.Points.Line (meet meet_nonneg abs_degree_meet_sub_log_le exists_poles eventually_le_log)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {z : (Degrees.divisors L).P} {x y : Qbar} {δ : ℝ}

variable {W} in
theorem abs_add_le_exp (f : W.infty.1 z = 0) {d} (h : W.abs z x ≤ exp d) (h' : W.abs z y ≤ exp d) : W.abs z (x + y) ≤ exp d := by
  simpa [f] using W.abs_sum_le z (s := univ) (x := ![x, y]) (c := log 2) (d := d) (by simp [exp_log]) (by simp [h, h'])

def localRing (f : W.infty.1 z = 0) : Subring Qbar where
  carrier := {x | W.abs z x ≤ exp 0}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' := abs_add_le_exp f
  mul_mem' h h' := by simpa using AllFields.abs_mul_le_exp h h'

theorem mem_localRing (f : W.infty.1 z = 0) : x ∈ localRing W f ↔ (W.size x).1 z ≤ 0 :=
  (W.abs_le_exp z x).trans (by by_cases e : x = 0 <;> simp [e])

theorem eventually_taylorSize (a b : Qbar) (p : 0 < δ) : ∀ᶠ ζ : ℕ in atTop, ddeg (taylorSize W (a + ζ * b)) ≤ (1 + δ) * log ζ := by
  obtain rfl | n := eq_or_ne b 0
  · simpa using eventually_le_log _ (by positivity)
  obtain ⟨d, C, -, h⟩ := exists_poles W (-a / b)
  filter_upwards [h, eventually_le_log (C + ddeg (W.size b ⊔ 0) + log 2) p] with ζ h l
  have : W.size (a + ζ * b) ⊔ 0 ≤ (W.size (ζ - -a / b) ⊔ 0) + (W.size b ⊔ 0) := by
    rw [show a + ζ * b = (ζ - -a / b) * b by field_simp; ring]
    refine sup_le ?_ (add_nonneg le_sup_right le_sup_right)
    by_cases e : ζ - -a / b = 0
    · simp [e]
    exact (W.size_mul_le e n).trans (add_le_add le_sup_left le_sup_left)
  have a := divisor_degree_mono this
  have b := divisor_degree_mono h.1
  simp only [taylorSize, map_add, map_smul, W.degree_size_nat, W.degree_infty, smul_eq_mul] at a b ⊢; linarith

structure IsHuge (s : Finset Qbar) (δ u : ℝ) (ξ : Qbar) (V : Qbar → L.Div) : Prop where
  nonneg (c) : 0 ≤ V c
  disjoint : Pairwise fun c c' => V c ⊓ V c' = 0
  degree : ∀ c ∈ s, |ddeg (V c) - u| ≤ δ * u
  height : ∀ a ∈ s, ∀ b ∈ s, ddeg (taylorSize W (a + ξ * b)) ≤ (1 + δ) * u
  zeros {c z} : (V c).1 z ≠ 0 → W.infty.1 z = 0 ∧ (W.size (ξ - c)).1 z = -(V c).1 z ∧ ∀ a ∈ s, (W.size a).1 z ≤ 0

theorem inf_eq_zero {U V : L.Div} (p : 0 ≤ U) (q : 0 ≤ V) (h : ∀ z, V.1 z ≠ 0 → U.1 z = 0) : U ⊓ V = 0 := Subtype.ext <| funext fun z => by
  have a : 0 ≤ U.1 z := p z
  have b : 0 ≤ V.1 z := q z
  change min (U.1 z) (V.1 z) = 0; grind

theorem exists_huge (s : Finset Qbar) (p : 0 < δ) (A : ℝ) : ∃ u ξ V, A ≤ u ∧ IsHuge W s δ u ξ V := by
  classical
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨d, n, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s ∪ image₂ (fun c c' => (c - c')⁻¹) s s)
  obtain ⟨ζ, big, two, h⟩ := ((eventually_le_log A one_pos).and <| (eventually_le_log (log 2 + 1) one_pos).and <| (eventually_all_finset s).2 fun c _ =>
    ((abs_degree_meet_sub_log_le W (c - (d ^ 2 : Qbar)⁻¹)).choose_spec.and (eventually_le_log (abs_degree_meet_sub_log_le W (c - (d ^ 2 : Qbar)⁻¹)).choose p)).and <|
    (exists_poles W (c - (d ^ 2 : Qbar)⁻¹)).choose_spec.choose_spec.2.and <|
    (eventually_all_finset s).2 fun b _ => eventually_taylorSize W (c + (d ^ 2 : Qbar)⁻¹ * b) b p).exists
  let ξ : Qbar := ζ + (d ^ 2 : Qbar)⁻¹
  have e (c) : ζ - (c - (d ^ 2 : Qbar)⁻¹) = ξ - c := by ring
  let V (c) := if c ∈ s then meet W (c - (d ^ 2 : Qbar)⁻¹) ζ else 0
  have pos (c) : 0 ≤ V c := by simp only [V]; split_ifs; exacts [meet_nonneg W, le_rfl]
  have key {c z} (m : (V c).1 z ≠ 0) : c ∈ s ∧ W.infty.1 z = 0 ∧ (W.size (ξ - c)).1 z = -(V c).1 z ∧ ∀ a, IsIntegral ℤ (d • a) → (W.size a).1 z ≤ 0 := by
    have mem : c ∈ s := by_contra fun n => by simp [V, n] at m
    have v : (V c).1 z = max (-(W.size (ξ - c)).1 z) 0 := by simp only [V, mem, meet, e]; rfl
    have l : (log ζ - log 2) * W.infty.1 z ≤ max ((W.size (ξ - c)).1 z) 0 := e c ▸ (h c mem).2.1.2 z
    have neg : (W.size (ξ - c)).1 z ≤ 0 := by grind
    have f : W.infty.1 z = 0 := le_antisymm (by rw [max_eq_right neg] at l; nlinarith) (W.infty_nonneg z)
    have O {x} (i : IsIntegral ℤ x) := (mem_localRing W f).2 (W.size_nonpos z x i f)
    refine ⟨mem, f, by grind, fun a i => (mem_localRing W f).1 ?_⟩
    convert mul_mem (O i) (add_mem (mul_mem (intCast_mem _ d) (sub_mem ((mem_localRing W f).2 neg) (natCast_mem _ ζ))) (O (int c (by simp [mem]))))
    simp only [ξ, zsmul_eq_mul]; field_simp; ring
  refine ⟨log ζ, ξ, V, by linarith, pos, fun c c' ne => inf_eq_zero (pos c) (pos c') fun z m' => by_contra fun m => ?_,
    fun c m => by simpa only [V, m, ite_true] using (h c m).1.1.trans (h c m).1.2, fun a m b m' => by convert (h a m).2.2 b m' using 3; ring,
    fun m => (key m).2.imp_right (.imp_right fun h a m => h a (int a (by simp [m])))⟩
  obtain ⟨i, f, a, u⟩ := key m
  obtain ⟨i', -, a', -⟩ := key m'
  have := AllFields.abs_mul_le_exp ((W.abs_le_exp z _).2 fun _ => u _ (int _ (mem_union_right _ (mem_image₂_of_mem i i'))))
    (abs_add_le_exp (x := ξ - c') (y := -(ξ - c)) (d := max (-(V c).1 z) (-(V c').1 z)) f ((W.abs_le_exp ..).2 fun _ => by simp [a'])
      ((W.abs_le_exp ..).2 fun _ => by rw [W.size_neg]; simp [a]))
  rw [show ξ - c' + -(ξ - c) = c - c' by ring, inv_mul_cancel₀ (sub_ne_zero.2 ne)] at this
  simp only [W.abs_one, zero_add, one_le_exp_iff, le_sup_iff, neg_nonneg] at this
  exact this.elim (fun l => m (l.antisymm (pos c z))) fun l => m' (l.antisymm (pos c' z))

variable {W} in
theorem IsHuge.distAt_le {s u ξ V} (h : IsHuge W s δ u ξ V) {Q : Width τ} [Q.Linear] (F : Frame W Q) (p : 0 < Q.scale) {α : Type} (w) {S : Finset α}
    {a b : α → Qbar} (ψ) (m : ∀ t ∈ S, a t ∈ s ∧ b t ∈ s) {c} (n : c ∈ s) (o : 0 < ddeg (V c)) {θ : ℝ} (q : 0 < θ) :
    distAt (θ • V c) (F.model w S (fun t => a t + ξ * b t) ψ) (F.model w S (fun t => a t + c * b t) ψ) ≤ 2 * #S / Q.scale * θ := by
  have o := PosDiv.smul ⟨h.nonneg c, o⟩ q
  have Z {z} (m : (θ • V c).1 z ≠ 0) := h.zeros (right_ne_zero_of_mul m)
  have : Fact (W.infty ⊓ θ • V c = 0) := ⟨inf_eq_zero W.infty_nonneg o.nonneg fun _ m => (Z m).1⟩
  have P {x} (n : x ∈ s) : Powers (W.Integral (θ • V c)) x := .of_size fun _ m => (Z m).2.2 x n
  have X : Powers (W.Integral (θ • V c)) (ξ - c) := .of_size fun z m => (Z m).2.1 ▸ neg_nonpos.2 (h.nonneg c z)
  have int {x} (p : Powers (W.Integral (θ • V c)) x) t (n : t ∈ S) := (P (m t n).1).add (p.mul (P (m t n).2))
  have i := int (sub_add_cancel ξ c ▸ X.add (P n))
  have z := (div_pos q p).le
  rw [distAt_eq o, F.red_model i, F.red_model (int (P n))]
  refine ((F.mod _).motion i (int (P n)) z fun t k => F.kills o ?_).trans_eq (by ring)
  simp only [add_sub_add_left_eq_sub, ← sub_mul, mul_pow]
  refine .mul_right (.mono_on (.pow (Z := Function.support (θ • V c).1) _ (Q.ratio_N (Q.ratio_len z))) le_rfl fun z m => ?_) (P (m t k).2 (Q.short_len _))
  simp [p.ne', (Z m).2.1]

end Grand.Pencil
