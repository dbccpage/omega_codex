import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.StripValues
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {ω : W.Place} {R : Reduced W} {ξ P h : ℝ} {lo hi : W.Sub Unit} {N : ℕ}

def homOf {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f) : BoundedLatticeHom L M :=
  ⟨⟨⟨f, h.sup⟩, h.inf⟩, f.top, f.bot⟩

variable (R) in
def redR : BoundedLatticeHom R.L R.L := homOf embed_right

theorem redR_red (Z : W.Sub Unit) : redR R (R.red Z) = R.red (right Z) := (R.red_right Z).symm

theorem indep_red (X : W.Sub Unit) : Shtuka₂.Scaling.Indep (redR R) (R.red (left X)) := fun Z => by
  rw [len_grade R.grade_red, embL.rk_eq]; exact R.rk_left_inf_right X Z

theorem red_left_le (le : R.red lo ≤ R.red hi) : R.red (left lo) ≤ R.red (left hi) := by
  simpa only [R.red_left] using (left_embed (V := R.lin)).le_iff.2 le

variable (Q) in
def stripValuePreimage (hi : W.Sub Unit) (B : Strip G) (Z : R.L) : R.L :=
  Shtuka₂.Scaling.cond (redR R) (R.red (left hi)) (R.red (left (Q.ker B ⊓ hi))) Z

theorem slot_red (le : lo ≤ hi) :
    Shtuka₂.Scaling.Slot (redR R) (R.red (left hi)) (R.red (left lo)) :=
  ⟨R.red.mono (GaussianFoundations.Flag.Map.mono _ le), indep_red _, indep_red _⟩

theorem stripValuePreimage_inf (Z Z' : R.L) : Q.stripValuePreimage hi B (Z ⊓ Z') = Q.stripValuePreimage hi B Z ⊓ Q.stripValuePreimage hi B Z' := (slot_red inf_le_right).cond_inf ..

theorem cylinder_sup (Z Z' : R.L) : Q.stripValuePreimage hi B (Z ⊔ Z') = Q.stripValuePreimage hi B Z ⊔ Q.stripValuePreimage hi B Z' := (slot_red inf_le_right).cond_sup ..

theorem excess_red_cylinder_le (t : Thin B) (onto : GaussianFoundations.exc hi (Q.ker B) = B.mass) (le : Y ≤ left hi) (Z : W.Sub Unit) :
    GaussianFoundations.exc (R.red Y) (Q.stripValuePreimage hi B (R.red Z)) ≤ GaussianFoundations.exc Y (Q.stripVanishing B ⊔ right Z) := by
  have pr := Host.isProd (W := W)
  have i (X) : Shtuka₂.Scaling.Indep (homOf (isEmb_right₂ (W := W))) (left X) := fun Z =>
    (embL.rk_eq X).symm ▸ Host.len_left_inf_right X Z
  have s : Shtuka₂.Scaling.Slot (homOf (isEmb_right₂ (W := W))) (left hi) (left (Q.ker B ⊓ hi)) :=
    ⟨GaussianFoundations.Flag.Map.mono _ inf_le_right, i _, i _⟩
  rw [stripValuePreimage, ← s.map_cond R.grade_red R.grade_red (fun Z => (redR_red Z).symm) (slot_red inf_le_right)]
  refine (gap_grade_le R.grade_red _ _).trans_eq ?_
  have e : left (Q.ker B ⊓ hi) ⊔ left hi ⊓ right Z = left hi ⊓ (Q.stripVanishing B ⊔ right Z) := by
    refine GaussianFoundations.eq_of_le_of_rk_le (by rw [embL.inf, inf_comm]; exact le_inf_sup) ?_
    have top : hi ⊔ Q.ker B = ⊤ := len_eq_total.1 (by rw [FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, t.len_ker] at onto; rw [total_eq]; linarith)
    have a := len_modular (left hi) (Q.stripVanishing B ⊔ right Z)
    have b := rk_sup_inf_of_isProd pr (le_top (a := Q.ker B)) Z
    rw [GaussianFoundations.Flag.Map.top, top_inf_eq, t.len_ker, len_whole, total_eq] at b
    rw [← sup_assoc, ← embL.sup, top, GaussianFoundations.Flag.Map.top, top_sup_eq, len_whole, total_eq, embL.rk_eq, b] at a
    rw [rk_sup_inf_of_isProd pr inf_le_right, show GaussianFoundations.rk (Q.ker B ⊓ hi) = GaussianFoundations.rk hi - B.mass by rw [← onto, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm, sub_sub_cancel]]
    linarith
  refine (congrArg (GaussianFoundations.exc Y) e).trans ?_
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 le]

variable (Q) in
structure Fills (R : Reduced W) {ι : Type} (s : Finset ι) (B : ι → Strip G) (lo hi : W.Sub Unit) : Prop where
  le : lo ≤ hi
  thin : ∀ i ∈ s, Thin (B i)
  vanish : ∀ i ∈ s, R.red lo ≤ R.red (Q.ker (B i) ⊓ hi)
  onto : GaussianFoundations.exc (R.red hi) (s.inf fun i => R.red (Q.ker (B i) ⊓ hi)) = ∑ i ∈ s, (B i).mass

theorem Thin.gap_le (t : Thin B) (X : W.Sub Unit) : GaussianFoundations.exc X (Q.ker B) ≤ B.mass :=
  (FiniteCoverTheory.Flags.excess_mono_left le_top _).trans_eq (by simp [GaussianFoundations.excess_of_ge₂, t.len_ker])

namespace Fills
variable {ι : Type} {s : Finset ι} {B : ι → Strip G}

theorem gap_ker (f : Q.Fills R s B lo hi) : ∀ i ∈ s, GaussianFoundations.exc hi (Q.ker (B i)) = (B i).mass := by
  have le (i) (m : i ∈ s) := (f.thin i m).gap_le (Q := Q) hi
  refine (Finset.sum_eq_sum_iff_of_le le).1 ((Finset.sum_le_sum le).antisymm (f.onto.ge.trans ?_))
  exact (Shtuka₂.Scaling.gap_le_sum ..).trans (Finset.sum_le_sum fun i _ => (gap_grade_le R.grade_red _ _).trans_eq
    (by rw [inf_comm, FiniteCoverTheory.Flags.exc_self_inf₂]))

theorem gap_le (f : Q.Fills R s B lo hi) (le : Y ≤ left hi) (Z : ι → R.L) :
    GaussianFoundations.exc (R.red Y) (R.red (left lo)) ≤ GaussianFoundations.exc hi lo - ∑ i ∈ s, (B i).mass +
      ∑ i ∈ s, (GaussianFoundations.exc (R.red Y) (Q.stripValuePreimage hi (B i) (Z i)) + (B i).mass * GaussianFoundations.rk (Z i)) := by
  have m (i) (m : i ∈ s) :
      GaussianFoundations.exc (R.red (left hi)) (R.red (left (Q.ker (B i) ⊓ hi))) = (B i).mass := by
    rw [GaussianFoundations.excess_of_ge₂ (slot_red inf_le_right).le, ← f.gap_ker i m, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm]
    simp only [len_grade R.grade_red, embL.rk_eq]
  refine (gap_le_of_cond (s := s) Z (fun i _ => slot_red (inf_le_right (a := Q.ker (B i)))) ?_ (slot_red f.le).le
    (fun i m => red_left_le (f.vanish i m)) (R.red.mono le)).trans_eq ?_
  · have a := left_embed (V := R.lin)
    have b (X) := (R.red_left X).symm
    rw [Finset.sum_congr rfl m, ← f.onto, ← gap_embed a (R.red hi), b]
    exact congrArg _ ((congrArg s.inf (funext fun _ => (b _).symm)).trans (map_finset_inf (homOf a) ..).symm)
  · rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i k => ?_)
    · rw [GaussianFoundations.excess_of_ge₂ (slot_red f.le).le, GaussianFoundations.excess_of_ge₂ f.le]
      simp only [len_grade R.grade_red, embL.rk_eq]
    · rw [m i k, stripValuePreimage]; ring

theorem gap_sup_le (f : Q.Fills R s B lo hi) (all : GaussianFoundations.exc hi lo ≤ ∑ i ∈ s, (B i).mass) (n : extendedHeight lo = 0) {V V' : GaussianFoundations.Flag (W.Sub Unit)}
    (nV : Neutral V) (nV' : Neutral V') (le : V ⊔ V' ≤ GaussianFoundations.Flag.ind (left hi)) (y y' : ι → GaussianFoundations.Flag (W.Sub Unit)) :
    GaussianFoundations.Flag.excess (V ⊔ V') (GaussianFoundations.Flag.ind (left lo)) 0 ≤ ∑ i ∈ s, (GaussianFoundations.Flag.excess V (GaussianFoundations.Flag.ind (Q.stripVanishing (B i)) ⊔ GaussianFoundations.Flag.map (y i) right) 0 +
      GaussianFoundations.Flag.excess V' (GaussianFoundations.Flag.ind (Q.stripVanishing (B i)) ⊔ GaussianFoundations.Flag.map (y' i) right) 0 +
      (B i).mass * GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map (y i) R.red ⊔ GaussianFoundations.Flag.map (y' i) R.red) 0 0) := by
  have i₁ (V) (y : ι → GaussianFoundations.Flag (W.Sub Unit)) (i) := integrable_gap V (GaussianFoundations.Flag.ind (Q.stripVanishing (B i)) ⊔ GaussianFoundations.Flag.map (y i) right)
  have i₂ (i) := (integrable_gap (GaussianFoundations.Flag.map (y i) R.red ⊔ GaussianFoundations.Flag.map (y' i) R.red) 0).const_mul (B i).mass
  have i₃ (i) := (i₁ V y i).fun_add (i₁ V' y' i)
  simp only [gap_eq_integral, ← integral_const_mul, ← integral_add (i₁ ..) (i₁ ..), ← integral_add (i₃ _) (i₂ _)]
  rw [← integral_finsetSum _ fun i _ => (i₃ i).fun_add (i₂ i)]
  refine integral_mono (integrable_gap ..) (integrable_finsetSum _ fun i _ => (i₃ i).fun_add (i₂ i)) fun t => ?_
  have l := GaussianFoundations.Flag.le_def.1 le t
  by_cases k : 0 < t ∧ t ≤ 1
  · simp only [GaussianFoundations.Flag.sup_apply, step_indic_of_mem _ k.1 k.2, GaussianFoundations.Flag.map_apply, GaussianFoundations.Flag.zero_apply,
      ite_eq_right k.1.not_ge] at l ⊢
    have a := neutral_iff.1 nV t
    have b := neutral_iff.1 nV' t
    rw [← gap_red R (ht_sup_zero a b) ((ht_left _).trans n)]
    refine (f.gap_le l fun i => R.red ((y i) t) ⊔ R.red ((y' i) t)).trans
      (add_le_of_nonpos_of_le (sub_nonpos.2 all) (Finset.sum_le_sum fun i m => add_le_add ?_ (by simp [GaussianFoundations.excess_of_ge₂])))
    have g := R.grade_red
    have e := gap_red R a b
    simp only [FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, len_grade g, sub_left_inj] at e
    rw [← GaussianFoundations.eq_of_le_of_rk_le (R.red.le_sup (DFunLike.coe (F := GaussianFoundations.Flag _) V t) (V' t)) (by rw [e, len_grade g]), cylinder_sup]
    exact (GaussianFoundations.excess_sup_sup ..).trans (add_le_add (excess_red_cylinder_le (f.thin i m) (f.gap_ker i m) (le_sup_left.trans l) _)
      (excess_red_cylinder_le (f.thin i m) (f.gap_ker i m) (le_sup_right.trans l) _))
  · refine (FiniteCoverTheory.Flags.exc_eq_zero_of_le (l.trans ?_)).trans_le (Finset.sum_nonneg fun i m => add_nonneg
      (add_nonneg (GaussianFoundations.exc_nonneg ..) (GaussianFoundations.exc_nonneg ..)) (mul_nonneg (f.thin i m).mass_pos.le (GaussianFoundations.exc_nonneg ..)))
    simp only [GaussianFoundations.Flag.ind_apply]
    split_ifs with x y
    exacts [le_rfl, absurd ⟨not_le.1 x, y⟩ k, le_rfl]

end Fills

@[simps] def per (ξ P : ℝ) (N : ℕ) (h : ℝ) (i : ℕ × G) : Strip G := ⟨ξ + i.1 * (P / N), ξ + i.1 * (P / N) + P / N, h, i.2⟩

theorem per_mass (i : ℕ × G) : (per ξ P N h i).mass = h * (P / N) / Fintype.card G := by simp [Strip.mass]

theorem per_slack (i : ℕ × G) : Q.slack c (per ξ P N h i) = Q.cost * (P / N + h * log (2 / (P / N))) + h * c := by simp [slack]

theorem per_thin (pos : 0 < P / N) (short : P / N ≤ 1 / 2) (h0 : 0 < h) (h1 : h ≤ 1 / 2) (ξ : ℝ) (i : ℕ × G) : Thin (per ξ P N h i) :=
  ⟨⟨by simpa using pos.le, by simpa using short, h0.le⟩, by simpa using pos, h0, h1⟩

section
variable (th : ∀ i : ℕ × G, Thin (per ξ P N h i))
include th

theorem per_pos : 0 < P / N := by simpa using (th (0, 1)).lt

theorem per_ne : (N : ℝ) ≠ 0 := fun e => by simpa [e] using per_pos th

theorem per_family (s : Finset (ℕ × G)) : Strip.Family s (per ξ P N h) := by
  refine ⟨fun i _ => (th i).toOk, fun i _ j _ ne e => ?_⟩
  refine (lt_or_gt_of_ne fun k => ne (Prod.ext k e)).imp ?_ ?_ <;> intro lt <;> simp only [per_hi, per_lo] <;>
    nlinarith [per_pos th, Nat.cast_succ (R := ℝ) _ ▸ Nat.cast_le.2 (Nat.succ_le_of_lt lt)]

theorem per_mem {Γ : Finset G} {i} (m : i ∈ Finset.range N ×ˢ Γ) : ξ ≤ (per ξ P N h i).lo ∧ (per ξ P N h i).hi ≤ ξ + P := by
  have : (i.1 + 1 : ℝ) ≤ N := mod_cast Finset.mem_range.1 (Finset.mem_product.1 m).1
  simp only [per_hi, per_lo]
  constructor <;> nlinarith [per_pos th, mul_div_cancel₀ P (per_ne th), i.1.cast_nonneg (α := ℝ)]

theorem sum_per (Γ : Finset G) : ∑ i ∈ Finset.range N ×ˢ Γ, (per ξ P N h i).mass = Γ.card / Fintype.card G * (h * P) := by
  have := per_ne th
  simp only [per_mass, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem sum_per_univ : ∑ i ∈ Finset.range N ×ˢ (.univ : Finset G), (per ξ P N h i).mass = h * P := by simp [sum_per th]

end

theorem half_le_log (g : Q.Good p) : 1 / 2 ≤ log p :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (Q.prime g).two_le))

theorem log_pos (g : Q.Good p) : 0 < log p := one_half_pos.trans_le (half_le_log g)

variable (Q) in
theorem eventually_per (c : ℝ) (pos : 0 < P) {ε : ℝ} (e : 0 < ε) : ∀ᶠ N : ℕ in atTop, P / N ≤ ε ∧ ∀ᶠ h in 𝓝[>] 0, h ≤ ε ∧
    ∀ ξ (i : ℕ × G), Thin (per ξ P N h i) ∧ Q.slack c (per ξ P N h i) ≤ ε := by
  have t := tendsto_const_div_atTop_nhds_zero_nat P
  filter_upwards [t.eventually_le_const e, t.eventually_le_const one_half_pos, eventually_gt_atTop 0,
    (t.const_mul Q.cost).eventually_lt_const (u := ε) (by simpa)] with N a b n k
  have : Continuous fun h => Q.cost * (P / N + h * log (2 / (P / N))) + h * c := by fun_prop
  refine ⟨a, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [(this.tendsto 0).eventually_le_const (u := ε) (by simpa), eventually_le_nhds e,
    eventually_le_nhds one_half_pos] with h x y z h0
  exact ⟨y, fun ξ i => ⟨per_thin (by positivity) b h0 z ξ i, (per_slack i).trans_le x⟩⟩

theorem gap_ord_ord (g : Q.Good p) (a0 : 0 ≤ a) (le : a ≤ b) (b1 : b ≤ 1) : GaussianFoundations.exc ((Q.ord p) a) ((Q.ord p) b) = b - a := by
  rw [GaussianFoundations.excess_of_ge₂ (GaussianFoundations.Flag.antitone _ le), Q.len_ord g a0 (le.trans b1), Q.len_ord g (a0.trans le) b1, sub_sub_sub_cancel_left]

theorem fills_ord {φ} (w : Q.IsPlace p ω φ) (t : ∀ i : ℕ × G, Thin (per ξ (log p) N h i)) (a0 : 0 ≤ a) (e : a + h * log p = b)
    (b1 : b ≤ 1) (Γ : Finset G) : Q.Fills (fibreAt ω) (Finset.range N ×ˢ Γ) (per ξ (log p) N h) ((Q.ord p) b) ((Q.ord p) a) := by
  subst e
  exact ⟨GaussianFoundations.Flag.antitone _ (le_add_of_nonneg_right (mul_nonneg (t (0, 1)).nonneg (log_natCast_nonneg p))), fun i _ => t i,
    fun i _ => w.vanish (t i).toOk a0 b1, w.onto (per_family t _) a0 fun i m => ⟨(per_mem t m).1, (per_mem t m).2, b1⟩⟩

end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
