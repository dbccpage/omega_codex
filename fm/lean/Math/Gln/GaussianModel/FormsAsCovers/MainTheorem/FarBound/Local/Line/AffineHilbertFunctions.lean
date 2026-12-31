import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineRows

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Tests.Mods (row res)

section
variable {P A R ι : Type} [Ring A] [Ring R] [Algebra ℚ R] [BigLength R] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} (E : (F.axes H).Mod R)
  {g g' h : S.under H}

theorem chi_affine (apart : g.1 ⊓ g'.1 = 0) {u v} (m : u ∈ F.sec ↑(g - g')) (n : v ∈ F.sec ↑(g' - g)) (inv : u * v = 1 ∧ v * u = 1) (a) (p q : ℤ) :
    E.obj.chi (a + (p • g + q • g')) - E.obj.chi a = (p + q) * (E.obj.chi (a + g) - E.obj.chi a) := by
  have back (M : GrMod (F.deg H) (Spaces R)) a {g g' : S.under H} {u v} (m : u ∈ F.sec ↑(g - g')) (n : v ∈ F.sec ↑(g' - g)) (e : v * u = 1) :
      M.act (a + g') (a + g) (F.of (g - g') u) ≫ M.act _ (a + g') (F.of (g' - g) v) = 𝟙 _ := by
    rw [M.act_comp (by rw [add_sub_add_left_eq_sub]; exact of_mem ..), ← of_mul n m (by abel : g' - g + (g - g') = 0), e, of_one, M.act_one]
  have same a : E.obj.chi (a + g') = E.obj.chi (a + g) := by
    obtain ⟨N, p, q⟩ := ((Frame.chi_eq_sum E (a + g')).and (Frame.chi_eq_sum E (a + g))).exists
    rw [p, q]; exact sum_congr rfl fun j _ => congrArg _ (len_congr ⟨_, _, back _ a m n inv.2, back _ a n m inv.1⟩)
  have step : Function.Periodic (fun a => E.obj.chi (a + g) - E.obj.chi a) g := fun a => by
    have : E.obj.chi (a + g' + g) - E.obj.chi (a + g') = E.obj.chi (a + g) - E.obj.chi a := chi_pair (x := (F.cox H).form g) (y := (F.cox H).form g')
      (by rw [form_x (apart ▸ inf_le_left), form_x (apart ▸ inf_le_right)]; exact (F.cox H).apart apart) E a
    rwa [add_right_comm, same, same] at this
  have unit : Function.Periodic E.obj.chi (g' - g) := fun a => by simpa [add_comm_sub] using same (a - g)
  rw [show a + (p • g + q • g') = a + (p + q) • g + q • (g' - g) by module, unit.zsmul q, ← Int.cast_add]
  induction p + q using Int.induction_on with
  | zero => simp
  | succ q k => rw [add_one_zsmul, ← add_assoc, Int.cast_add, Int.cast_one]; linear_combination k + step.zsmul q a
  | pred q k =>
    have := step.zsmul (-q - 1) a
    rw [add_assoc, ← add_one_zsmul, sub_add_cancel] at this
    rw [Int.cast_sub, Int.cast_one]; linear_combination k - this

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' N c : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (k : f.lines.Fits H H') {h a b : Deg H'} {m η K : ℝ}
  {E : (X'.self.all.axes H').Mod R}

local notation "𝐀" => X'.self.all.rich H'

theorem tip_fst_nonneg (e) : 0 ≤ (k.tip e).1 := le_sup_right

theorem tips_apart (i b) {x y : ℝ} (u : 0 ≤ x) (v : 0 ≤ y) : (x • k.tip (i, b)).1 ⊓ (y • k.tip (i, !b)).1 = 0 := funext fun p => by
  have : (k.tip (i, b)).1 p = 0 ∨ (k.tip (i, !b)).1 p = 0 := by
    have := (le_total (f.lines.υ i p) 0).imp posPart_eq_zero.2 negPart_eq_zero.2
    cases b; exacts [this.symm, this]
  change min (x * _) (y * _) = (0 : ℝ)
  obtain e | e := this <;> rw [e, mul_zero]
  exacts [min_eq_left (mul_nonneg v (tip_fst_nonneg k _ p)), min_eq_right (mul_nonneg u (tip_fst_nonneg k _ p))]

variable (E) in
theorem chi_tips (i b) {t : ℚ} (pos : (0 : ℝ) ≤ t) (a) (p q : ℤ) : E.obj.chi (a + (p • (t : ℝ) • k.tip (i, b) + q • (t : ℝ) • k.tip (i, !b))) - E.obj.chi a =
    (p + q) * (E.obj.chi (a + (t : ℝ) • k.tip (i, b)) - E.obj.chi a) := by
  have other : f.lines.unit (Pi.single i t) ∈ X'.self.all.sec ↑((t : ℝ) • k.tip (i, true) - (t : ℝ) • k.tip (i, false)) :=
    X'.self.sec_le (le_of_eq (by rw [← k.tip_true_sub_tip_false]; push_cast; module)) (f.lines.unit_single i t)
  cases b
  exacts [chi_affine E (tips_apart k i _ pos pos) (k.unit_back i) other (f.lines.unit_neg _) .., chi_affine E (tips_apart k i _ pos pos) other (k.unit_back i) (f.lines.unit_neg _).symm ..]

theorem dom_tips (nef : h ∈ (𝐀).nef) (K0 : 0 ≤ K) (dom : Dom 𝐀 ((c : ℝ) • h) (K • k.ends)) (q : ℕ) (s : Finset _) : Dom 𝐀 ((c : ℝ) • h) (∑ e ∈ s, (K / q) • k.tip e) := by
  have tips (s : Finset _) : K • ∑ e ∈ s, k.tip e ∈ (𝐀).nef := PointedCone.smul_mem _ K0 (sum_mem fun e _ => f.lines.convex_pole e)
  have part := (Dom.of_nef (tips s) (Set.mem_of_eq_of_mem (by rw [Lines.Fits.ends, ← sum_compl_add_sum s]; module) (tips sᶜ)) :
    Dom 𝐀 (K • k.ends) _).mono dom.2
  exact ((part.smul (x := (q : ℝ)⁻¹) (by simp)).of_le (PointedCone.smul_mem _ c.cast_nonneg nef) q.cast_inv_le_one).congr (one_smul ..) (by rw [← smul_sum, smul_smul, inv_mul_eq_div])

end FormsAsCovers.Summit.Far.Line
