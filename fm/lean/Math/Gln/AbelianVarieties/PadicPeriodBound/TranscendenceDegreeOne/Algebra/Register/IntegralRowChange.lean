import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.MeansOverStars
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.JointHats
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
variable {v : Win c.F} {r : ℕ} {e e' : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ}
theorem linearIndependent_of_restrict {R τ τ' : Type} [CommRing R] {ε : σ → τ' → R} {e : σ → τ → R} (h : LinearIndependent R e) (i : τ → τ') (k : ∀ α y, ε α (i y) = e α y) :
    LinearIndependent R ε := .of_comp (LinearMap.funLeft R R i) (by rwa [show ⇑(LinearMap.funLeft R R i) ∘ ε = e from funext₂ k])
theorem linearIndependent_blockDiagonal_copies {R τ N : Type} [CommRing R] [Fintype N] [DecidableEq N] {e : σ → τ → ℤ} (i : LinearIndependent R fun α y => (e α y : R)) :
    LinearIndependent R fun (α : σ × N) (y : τ × N) => ((if y.2 = α.2 then e α.1 y.1 else 0 : ℤ) : R) :=
  Fintype.linearIndependent_iff.2 fun g z y => Fintype.linearIndependent_iff.1 i (fun α => g (α, y.2)) (funext fun u => by
    simpa [Finset.sum_apply, Fintype.sum_prod_type] using congrFun z (u, y.2)) y.1
theorem linearForm_rowChange_eq (l : r < 2 * k) (j s) (e : c.LevelRowIndex j → ℤ) : form j (ur v r j s) e = gf v false j s fun y => if y.2 = ⟨r, l⟩ then e y.1 else 0 := funext fun ω => by
  simp only [form, gf, ur, dif_pos l, Bool.false_eq_true, if_false, Nat.div_one]
  rw [Fintype.sum_prod_type (α₂ := Fin (2 * k))]
  simp
theorem form_node (j s) (e : c.LevelRowIndex j → ℤ) : form j (node v j s) e = gf v true j s fun y => e y.1 * pw v y.2 j := funext fun ω => by
  simp only [form, gf, node, MumfordTateTateForms.AW.node, if_true, Finset.mul_sum, Finset.sum_mul]
  rw [Fintype.sum_prod_type (α₂ := Fin (2 * k))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_pow]; ring
abbrev SingleTurnVector (v : Win c.F) (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : IntegerVariableFamily (WindowMonomialIndex v) σ := fun j s α => form j (ur v r j s) (e j α) + f j α
abbrev FormVector (v : Win c.F) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : IntegerVariableFamily (WindowMonomialIndex v) σ := fun j s α => form j (node v j s) (e j α) + f j α
abbrev AllTurnsVector (v : Win c.F) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : IntegerVariableFamily (WindowMonomialIndex v) (σ × Fin (2 * k)) := fun j s y => SingleTurnVector v y.2 e f j s y.1
def FrR (c : Rc A 𝕂 k ℛ 𝒞) (𝓘 : ℕ → Finset Name) : Prop := ∃ I : ℕ, ∀ᶠ j in c.UU, ∀ s : c.Co j, I ≤ s.2 → c.cn' j s ∉ 𝓘 j
theorem fr_empty : c.FrR fun _ => ∅ := ⟨0, .of_forall fun _ _ _ => Finset.notMem_empty _⟩
theorem Ad.comp {σ' : Type} [Fintype σ'] (h : c.Ad f) (g : σ' → σ) : c.Ad fun j α => f j (g α) :=
  let ⟨b, I, h⟩ := h; ⟨fun j α => b j (g α), I, h.mono fun _ ⟨𝓘, d, a⟩ => ⟨𝓘, fun α => d (g α), a⟩⟩
theorem Sm'.comp {σ' : Type} [Fintype σ'] (h : c.Sm' e f) {g : σ' → σ} (i : g.Injective) : c.Sm' (fun j α => e j (g α)) fun j α => f j (g α) :=
  ⟨h.1.comp g, h.2.mono fun _ a => ⟨a.1.comp g i, fun _ => a.2 _⟩⟩
theorem loc_lin {j} {B : Type} [Fintype B] (a : B → ℤ) (s : B → c.Co j) : Loc fun ω => ∑ y, a y * c.ξ j (s y) ω :=
  (Loc.pi fun s => (loc_iv _ _ : Loc (c.ξ j s))).comp fun u => ∑ y, a y * u (s y)
theorem Ad.loc (h : c.Ad f) : ∀ᶠ j in c.UU, ∀ α, Loc (f j α) := let ⟨b, _, h⟩ := h
  h.mono fun j ⟨𝓘, d, _⟩ α => by simpa [lin] using JetTheory.Vars.loc₂ ⟨𝓘, d α⟩ (loc_lin (b j α) id) (· + ·)
theorem eventually_card_entries_letters_le_scale (c : Rc A 𝕂 k ℛ 𝒞) : ∀ᶠ j in c.UU, card (c.LevelEntryIndex j) ≤ c.Q j ∧ card (c.LevelRowIndex j) ≤ c.Q j := (c.jointHatScale_ll_tau.trans (by simpa using c.τ_Q 1)).lt.mono fun _ h =>
  have a := (Nat.le_mul_of_pos_right _ (by have := c.pos; omega)).trans h.le
  have := c.ne
  ⟨a, ((Nat.le_mul_of_pos_right _ card_pos).trans (card_prod _ _).ge).trans a⟩
theorem Sm'.ind (h : c.Sm' e f) : ∀ᶠ P in c.mostP, Ind (c := c) (pp P) e := indP (3 * c.lam) ((h.2.and c.eventually_card_entries_letters_le_scale).mono fun _ a =>
  ⟨a.1.1, a.2.2, fun α y => ((a.1.2 α).1 y).trans_eq (Nat.cast_pow _ _)⟩)
theorem ξ_le (c : Rc A 𝕂 k ℛ 𝒞) : ∀ᶠ j in c.UU, ∀ s ω, |c.ξ j s ω| ≤ c.Q j ^ (4 * c.lam) := μ_LP.mono fun j a s ω => by
  rw [ξ, iv, Nat.abs_cast]
  have : NeZero (c.μ s.1 j) := ⟨(c.μ_pos _ _).ne'⟩
  exact_mod_cast (ZMod.val_le _).trans ((a s.1).2.trans_eq (one_mul _))
theorem Sm'.bdd (h : c.Sm' e f) {u : ∀ j, ι.ι j → c.LevelEntryIndex j → ℤ} (b : ∀ᶠ j in c.UU, ∀ s y, |u j s y| ≤ c.Q j ^ (2 * k + 2)) (α) :
    ∃ 𝓘, Bdd 𝓘 (ι := ι) fun j s => form j (u j s) (e j α) + f j α := by
  refine bdd_of ?_
  filter_upwards [h.2, h.1.loc, b, c.ξ_le, c.eventually_card_entries_letters_le_scale, c.Q_top.eventually_ge_atTop 2] with j h o b z N q s
  refine ⟨JetTheory.Vars.loc₂ (loc_lin _ _) (o α) (· + ·), fun ω => (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ (c.LP 3 j * c.Q j ^ (2 * k + 2) * c.Q j ^ (4 * c.lam) : ℤ) fun y _ => ?_)) ((h.2 α).2 ω)).trans ?_)⟩
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((h.2 α).1 _) (b s y) (abs_nonneg _) (by positivity)) (z _ _) (abs_nonneg _) (by positivity)
  · have k0 := c.pos
    have a : card (c.LevelEntryIndex j) * (c.LP 3 j * c.Q j ^ (2 * k + 2) * c.Q j ^ (4 * c.lam)) ≤ c.LP 8 j := (Nat.mul_le_mul_right _ N.1).trans (by
      rw [← pow_add, ← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega)))
    have a' : 2 * c.LP 8 j ≤ c.LP 9 j := (Nat.mul_le_mul_right _ q).trans ((pow_succ' _ _).ge.trans (Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega))))
    rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast (Nat.add_le_add_right a _).trans ((two_mul _).ge.trans a')
theorem WindowInRange.wtQ (h : c.WindowInRange v) : ∀ᶠ j in c.UU, c.wt (fun j => (v j).p.1) j < c.Q j ^ (2 * k + 1) ∧ c.wt (pw v 1) j = c.wt (fun j => (v j).p.1) j := by
  filter_upwards [h.wt, h.eventually_windowPower_bounds₂ (2 * k - 1), (c.sc_Q 0 (r := 0) (i := 2) (by first | omega | (have := c.lam_ge; omega)) (by have := c.E_pos; omega)).lt] with j w p s
  rw [show 2 * k - 1 + 1 = 2 * k by have := c.pos; omega] at p
  rw [pow_zero, pow_zero, mul_one, mul_one] at s
  exact ⟨by rw [w.2, pow_succ]; exact Nat.mul_lt_mul_of_le_of_lt p.2.2 s (pow_pos (by first | omega | (have := c.lam_ge; omega)) _), w.1.trans w.2.symm⟩
theorem WindowInRange.eventually_abs_auxEntry_le_pow (h : c.WindowInRange v) : ∀ᶠ j in c.UU, ∀ s y, |ur v r j s y| ≤ c.Q j ^ (2 * k + 2) := by
  filter_upwards [h.wtQ, c.Q_top.eventually_gt_atTop 0] with j w q s y
  unfold ur
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.le_of_lt_succ (Fin.is_lt _)).trans (w.1.le.trans (Nat.pow_le_pow_right q (by first | omega | (have := c.lam_ge; omega))))
  · rw [abs_zero]; positivity
theorem WindowInRange.node_le (h : c.WindowInRange v) : ∀ᶠ j in c.UU, ∀ s y, |node v j s y| ≤ c.Q j ^ (2 * k + 2) := by
  filter_upwards [h.wtQ, c.Q_top.eventually_ge_atTop (2 * k)] with j w q s y
  have : ∑ i : Fin (2 * k), s.1 (y, i) / pw v (2 * k - 1 - i) j * (v j).p.1 ^ (i : ℕ) ≤ c.Q j ^ (2 * k + 2) :=
    (Finset.sum_le_card_nsmul _ _ (c.Q j ^ (2 * k + 1)) fun i _ => (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans ((mul_comm _ _).trans_le
      ((Finset.single_le_sum (f := fun y : c.LevelEntryIndex j × Fin (2 * k) => (v j).p.1 ^ (y.2 : ℕ) * s.1 y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (y, i))).trans
        (s.2.trans w.1.le)))).trans (by rw [Finset.card_fin, smul_eq_mul, pow_succ' _ (2 * k + 1)]; exact Nat.mul_le_mul_right _ q)
  rw [show node v j s y = ((∑ i : Fin (2 * k), s.1 (y, i) / pw v (2 * k - 1 - i) j * (v j).p.1 ^ (i : ℕ) : ℕ) : ℤ) by
    simp only [node, MumfordTateTateForms.AW.node, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow], abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast this
variable (hv : c.WindowInRange v) {𝓘 : ℕ → Finset Name}
include hv
theorem hat_n {p : ℕ → Nat.Primes} {w} (a : c.Ad f) (i : Ind (c := c) p e) (F : c.FrR 𝓘) (b : ∀ᶠ j in c.UU, (p j).1 ^ w ≤ 2 * c.LP 1 j ∧ c.Q j ≤ (p j).1) :
    ∃ E, HatI p w 𝓘 (FormVector v e f) E := by
  obtain ⟨I, F⟩ := F
  rw [show FormVector v e f = _ from funext₃ fun j s α => congrArg (· + f j α) (form_node j s (e j α))]
  exact hatS hv σ p w I true (fun j α y => e j α y.1 * pw v y.2 j) f 𝓘 a (Eventually.mono i fun j i => linearIndependent_of_restrict i (fun y => (y, ⟨0, by have := c.pos; omega⟩)) fun _ _ => by simp)
    ((b.and F).mono fun _ a => ⟨a.1.1, a.1.2, a.2⟩)
theorem hat_q (a : c.Ad f) (i : Ind (c := c) (pp v) e) (F : c.FrR 𝓘) : ∃ E, HatI (pp v) (2 * k) 𝓘 (FormVector v e f) E :=
  hat_n hv a i F ((hv.prime_pow_le_scalePower.and hv.bd).mono fun _ a => ⟨a.1.trans (Nat.le_mul_of_pos_left _ two_pos), a.2.1.1⟩)
theorem hat_P (h : c.Sm' e f) (F : c.FrR 𝓘) : ∀ᶠ P in c.mostP, ∃ E, HatI (pp P) 1 𝓘 (FormVector v e f) E := (h.ind.and bdP).mono fun _ a =>
  hat_n hv h.1 a.1 F (a.2.mono fun _ a => ⟨a.1, (Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _).trans a.2⟩)
theorem hat_t (h : c.Sm' e f) (F : c.FrR 𝓘) : ∀ᶠ P in c.mostP, ∃ E, HatI (pp P) 1 𝓘 (AllTurnsVector v e f) E := (h.ind.and bdP).mono fun P a => by
  obtain ⟨I, F⟩ := F
  have := hatS hv (σ × Fin (2 * k)) (pp P) 1 I false (fun j α y => if y.2 = α.2 then e j α.1 y.1 else 0) (fun j α => f j α.1) 𝓘 (h.1.comp Prod.fst)
    (Eventually.mono a.1 fun j i => linearIndependent_blockDiagonal_copies i) ((a.2.and F).mono fun _ a => ⟨a.1.1, a.1.2, a.2⟩)
  rwa [← funext₃ fun j s (α : σ × Fin (2 * k)) => congrArg (· + f j α.1) (linearForm_rowChange_eq α.2.2 j s (e j α.1))] at this
theorem eventually_most_primes_of_small_fst (h : c.Sm' e f) : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg (FormVector v e f) := (hat_P hv h fr_empty).mono fun _ ⟨_, a⟩ => a.hh
theorem eventually_most_primes_of_small_snd (h : c.Sm' e f) : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg (AllTurnsVector v e f) := (hat_t hv h fr_empty).mono fun _ ⟨_, a⟩ => a.hh
theorem eventually_condition_singleTurnVector (h : c.Sm' e f) (l : r < 2 * k) : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg (SingleTurnVector v r e f) :=
  (eventually_most_primes_of_small_snd hv h).mono fun _ a => a.sub (e := fun α => (α, ⟨r, l⟩)) fun _ _ e => congrArg Prod.fst e
omit hv
theorem has_row {V : IntegerVariableFamily ι σ} (h : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg V) (α) : Has fun j s => V j s α :=
  has_iff.2 (h.mono fun _ a => a.sub (e := fun _ => α) fun _ _ _ => rfl)
theorem sum_onRow {p w} (a : σ → JetWeights₂ Unit p w) : ∑ α, onR α (a α) = fun y => a y.1 ((), y.2) := by ext y; simp [onR, Finset.sum_apply]
abbrev ev (v : Win c.F) (p : c.Pl) : p.S.X (WindowMonomialIndex v) → p.S.X (WindowMonomialIndex v) := p.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => evM v j _
theorem ev_int (R : ℕ → Type) [∀ j, CommRing (R j)] : (fun j => evM v j (R j)) = fun j => (evM v j ℤ).map (↑) := funext fun j => (evM_map v j (Int.castRingHom (R j))).symm
variable (ha : Alg v)
include ha
theorem admissible_evaluation : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => evM v j (c.F.L j) := .unit (.of_forall fun j => ha.ev j _ fun _ p _ => Nat.cast_ne_zero.2 p.ne')
theorem ev_iso : Iso (ev v c.K) := c.K.S.op_iso _ (admissible_evaluation ha)
include hv
theorem ev_red : ∀ᶠ P in c.mostP, ∀ y, c.red P (ev v c.K y) = ev v (c.pl P) (c.red P y) := bdP.mono fun P b => by
  simp only [ev, ev_int c.F.L, ev_int fun j => (P j).k]
  refine (int_op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) _ P (ev_int (v := v) (fun j => (P j).k) ▸ IsQuasiIsomorphism₂.unit ?_)).2
  filter_upwards [b, hv.wtQ, c.Q_top.eventually_gt_atTop 0] with j b w q
  have : CharP (P j).k (P j).p.1 := (CharP.charP_iff_prime_eq_zero (P j).p.2).2 ((map_natCast (P j).ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (P j).mem))
  exact ha.ev j _ fun i p l z => (Nat.le_of_dvd p ((CharP.cast_eq_zero_iff _ (P j).p.1 i).1 z)).not_gt
    ((l.trans_lt (w.2.trans_lt w.1)).trans_le ((Nat.pow_le_pow_right q (by first | omega | (have := c.lam_ge; omega))).trans b.2))
theorem eval_mem_iff_of_weight_le {H : ℕ → ℕ} (l : ∀ᶠ j in c.UU, c.wt (pw v 1) j * c.τ j ≤ H j) (y) : ev v c.K y ∈ c.BoundedElements₂ H _ ↔ y ∈ c.BoundedElements₂ H _ := by
  simp only [ev, ev_int c.F.L]
  refine integral_matrix_condition (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) H _ ((2 * k + 1) * 2) (ev_int (v := v) c.F.L ▸ admissible_evaluation ha) ?_ y
  filter_upwards [l, hv.wtQ, c.Q_top.eventually_gt_atTop 0, c.eventually_logScale_le₂] with j l w q t s e
  have a : ∏ y, (s.1 y : ℕ) ^ (e.1 y : ℕ) ≤ c.Q j ^ ((2 * k + 1) * c.wt (pw v 1) j) := (Finset.prod_le_prod' fun y _ => Nat.pow_le_pow_left
    ((Nat.le_of_lt_succ (s.1 y).2).trans w.1.le) _).trans (by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
      exact Nat.pow_le_pow_right q (Nat.mul_le_mul_left _ (((Finset.sum_le_sum fun y _ => Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans e.2).trans w.2.ge)))
  rw [show ((evM v j ℤ s e : ℤ) : ℝ) = (∏ y, (s.1 y : ℕ) ^ (e.1 y : ℕ) : ℕ) by simp only [evM, Int.cast_prod, Int.cast_pow, Int.cast_natCast, Nat.cast_prod, Nat.cast_pow],
    abs_of_nonneg (Nat.cast_nonneg _)]
  refine (Nat.cast_le.2 a).trans ?_
  rw [Nat.cast_pow, ← Real.exp_log (Nat.cast_pos.2 q), ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans ?_)
  exact_mod_cast (le_of_eq (by ring)).trans (Nat.mul_le_mul_left ((2 * k + 1) * 2) l)
theorem wt_τ : ∀ᶠ j in c.UU, c.wt (pw v 1) j * c.τ j ≤ c.wt (pw v 1) j * c.τ j ^ 2 := .of_forall fun _ => Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
theorem honestAtom_iff {y} : Hon v r e f y ↔ y ∈ c.BoundedElements₂ (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _ ∧ IsReadAsWeightedJetSum (ev v c.K y) (fun P j => alR σ (c.bw (2 * k - 1 - r) P j)) (SingleTurnVector v r e f) := by
  unfold Hon
  simp only [jetSum_eq_of_coefficients]
  exact and_congr_right fun m => ⟨fun h => ⟨weight_matrix_condition_at_place hv 2 ((eval_mem_iff_of_weight_le hv ha (wt_τ hv ha) y).2 m), (h.and (scP.and (ev_red hv ha))).mono fun P a =>
    ⟨tight_intJetSum (a := fun j => alR σ (c.bw (2 * k - 1 - r) P j)) a.2.1 (fun j _ => starWeight_le_one _ P j ()) _, (a.2.2 y).trans a.1⟩⟩, fun h => (h.2.and (ev_red hv ha)).mono fun P a => (a.2 y).symm.trans a.1.2⟩
variable (κ : c.Kit) (l : r < 2 * k) (h : c.Sm' e f)
include κ l h
theorem honestAtom_spec : Hon v r e f (hon v r e f) ∧ ∃ y, (∀ α, At (2 * k - 1 - r) (fun j s => SingleTurnVector v r e f j s α) (y α)) ∧ ev v c.K (hon v r e f) = finsetBoxSum Finset.univ y := by
  choose y m a using fun α => (h.bdd (hv.eventually_abs_auxEntry_le_pow (r := r)) α).elim fun _ b => κ.ex (r := 2 * k - 1 - r) (by first | omega | (have := c.lam_ge; omega)) (has_row (eventually_condition_singleTurnVector hv h l) α) b
  have z := IsReadAsWeightedJetSum.isReadAsWeightedJetSum_finset_box Finset.univ fun α => IsReadAsWeightedJetSum.on (at_iff.1 (a α)) (starWeight_le_one _) (eventually_condition_singleTurnVector hv h l)
  simp only [sum_onRow] at z
  obtain ⟨u, hu⟩ := (c.K.S.op_bij (admissible_evaluation ha)).2 (finsetBoxSum Finset.univ y)
  have cn := c.isCone_boundCone (fun j => c.wt (pw v 1) j * c.τ j ^ 2) (WindowMonomialIndex v)
  have H : Hon v r e f (hon v r e f) := Classical.epsilon_spec_aux ⟨0⟩ (Hon v r e f) ⟨u, (honestAtom_iff hv ha).2 ⟨(eval_mem_iff_of_weight_le hv ha (wt_τ hv ha) u).1 (by
    rw [ev, hu]
    exact JetTheory.IsCone.finsetBoxSum₂ ⟨cn.1, cn.2.1, cn.2.2⟩ fun α _ => boundedElements_mono 1 (c.τ_pos.mono fun j p => (Nat.le_mul_of_pos_right _ (pow_pos p 2)).trans (one_mul _).ge) _
      (κ.H_le _ (by first | omega | (have := c.lam_ge; omega)) v _ hv (m α))), by rw [ev, hu]; exact z⟩⟩
  exact ⟨H, y, a, Rd.uniq ((honestAtom_iff hv ha).1 H).2 z⟩
theorem honestAtom_reading : IsReadAsWeightedJetSum (ev v c.K (hon v r e f)) (fun P j => alR σ (c.bw (2 * k - 1 - r) P j)) (SingleTurnVector v r e f) := ((honestAtom_iff hv ha).1 (honestAtom_spec hv ha κ l h).1).2
theorem honestAtom_integral_row_change (h' : c.Sm' e' f') (M : ℕ → Matrix σ σ ℤ) (a : ∀ᶠ j in c.UU, ∀ α, e' j α = ∑ γ, M j α γ • e j γ)
    (b : ∀ α, Sml (ι := WindowMonomialIndex v) c.lg fun j _ ω => ∑ γ, M j α γ * f j γ ω - f' j α ω) : hon v r e' f' = hon v r e f := by
  refine (ev_iso ha).1.injective (Rd.eq (honestAtom_reading hv ha κ l h') (honestAtom_reading hv ha κ l h) ?_)
  filter_upwards [scP, eventually_condition_singleTurnVector hv h l, eventually_condition_singleTurnVector hv h' l, h'.ind] with P s u u' i
  have : ∀ j, Fact ((pp P j).1 ^ 1).Prime := fun j => ⟨(pow_one (pp P j).1).symm ▸ (pp P j).2⟩
  refine limitJetSum_linear_change s (c.g.toGlobalLocalConeSystem.Z P) (starWeight_le_one _ P) u u' M ((a.and i).mono fun j ⟨a, i⟩ z => ?_) fun α => (b α).two (b α) (fun _ _ y _ => y) (ae_all (a.mono fun j a s ω => ?_))
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    obtain ⟨g, g0, z⟩ := exists_vecMul_eq_zero_iff.2 (((Int.castRingHom (ZMod (pp P j).1)).map_det (M j)).symm.trans z)
    refine g0 (funext (Fintype.linearIndependent_iff.1 i g (funext fun y => ?_)))
    have := congrArg (· ⬝ᵥ fun γ => (e j γ y : ZMod (pp P j).1)) z
    simp only [← dotProduct_mulVec, zero_dotProduct] at this
    simpa [a, Finset.sum_apply, dotProduct, mulVec] using this
  · simp only [SingleTurnVector, form, a, Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; ring
theorem honestAtom_congr (h' : c.Sm' e f') (b : ∀ α, Sml (ι := WindowMonomialIndex v) c.lg fun j _ ω => f j α ω - f' j α ω) : hon v r e f' = hon v r e f :=
  honestAtom_integral_row_change hv ha κ l h h' 1 (.of_forall fun _ _ => by simp [one_apply]) fun α => by simpa [one_apply] using b α
theorem honS : PartsDef9 v r e f where
  ex := (honestAtom_spec hv ha κ l h).1
  has α := ⟨has_row (eventually_condition_singleTurnVector hv h l) α, has_row (eventually_most_primes_of_small_fst hv h) α⟩
  split := (honestAtom_spec hv ha κ l h).2
  gl M e' f' h' a := honestAtom_integral_row_change hv ha κ l h h' M (a.mono fun _ a α => (a α).1) fun α => (Sml.const c.tendsto_logScale_atTop₃ fun _ _ => ()).mono
    (ae_all (a.mono fun j a _ _ _ _ => by simp [(a α).2, Finset.sum_apply]))
  ren g a b := by
    have h' : c.Sm' e fun j α => f j α ∘ (g j).1.symm := ⟨b, h.2.mono fun _ h => ⟨h.1, fun α => ⟨(h.2 α).1, fun _ => (h.2 α).2 _⟩⟩⟩
    refine (ev_iso ha).1.injective ((c.K.S.rename_operator_comm g _ (admissible_evaluation ha) _).symm.trans (Rd.eq_of_eventually_near (Rd.reading_rename (honestAtom_reading hv ha κ l h) g) (honestAtom_reading hv ha κ l h') ?_))
    filter_upwards [scP, eventually_condition_singleTurnVector hv h l] with P s u
    refine (limitJetSum_renaming_near (a := fun j => alR σ (c.bw (2 * k - 1 - r) P j)) s (fun j _ => starWeight_le_one _ P j ()) u fun j _ => g j).2.trans (.of_eq (.of_forall fun y => congrArg _ (funext₂ fun α ω => ?_)))
    refine congrArg (· + f y.1 α ((g y.1).1.symm ω)) (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
    exact (congrFun (a _ _) _).symm.trans (congrArg _ (Equiv.apply_symm_apply _ _))
end Rc
theorem rHon (hA : PartsDef26) : PartsDef30 := fun c κ v i _ _ _ l _ _ h => Rc.honS i (hA c κ v i) κ l h

end TranscendenceDegreeOne.E
