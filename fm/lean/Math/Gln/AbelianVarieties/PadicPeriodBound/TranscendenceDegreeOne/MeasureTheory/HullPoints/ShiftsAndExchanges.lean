import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Renamings
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Norms

open Filter Topology Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S TN
open JetTheory (NameSampleSpace Ren coord iv nm Loc variableMap₂)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
  {c : Rc A 𝕂 k ℛ 𝒞} {σ : Type} [Fintype σ]
theorem uniform_rename_residue {m : ℕ} [NeZero m] {E : σ → NameSampleSpace → ZMod m} (u : JointlyUniformMod E) (g : Ren) : JointlyUniformMod fun y => variableMap₂ g (E y) := u.variableMap₃ g
namespace Rc
namespace PartialDegreeName
variable (N : c.PartialDegreeName V σ) {R R' : Nam V σ} {j : ℕ}
theorem mem (j y) : nm (U.blockSide (c.Q j) y) (N.e j y) ∈ N.I j := Finset.mem_image_of_mem _ (Finset.mem_univ y)
theorem not_mem {a} : a ∉ N.I j ↔ ∀ y, a ≠ nm (U.blockSide (c.Q j) y) (N.e j y) := by simp only [I, Finset.mem_image, Finset.mem_univ, true_and, not_exists, ne_eq, eq_comm]
omit [Fintype σ] in
theorem big (M : ℕ) : ∀ᶠ j in c.UU, (N.e j).Injective ∧ M ≤ N.K j ∧ N.K j ≤ c.κ j ^ c.E ∧ N.K j < c.Q j ∧ ∀ y : U.Bk σ V (N.K j), 2 ≤ U.blockSide (c.Q j) y := by
  filter_upwards [N.ok, c.κ_top.eventually_ge_atTop (M + 1), (c.κτ_Q₀ 0 (r := c.E) (by have := c.E_pos; omega)).lt, c.Q₀_le] with j a p q o
  simp only [pow_zero, mul_one] at q
  exact ⟨a.1, by omega, a.2.2, by omega, fun y => le_trans (Nat.one_lt_pow (by omega) (by omega)) (U.pow_le_blockSide (by omega) y)⟩
theorem dep (j) : DependsOn (N.G j) (N.I j : Set Name) := fun _ _ z => congrArg U.pol (funext fun y => by simp only [iv, co_eq (z _ (N.mem j y))])
abbrev NameAuxiliaryData (R : Nam V σ) (j : ℕ) := Add (U.blockSide (c.Q j)) (N.e j) fun ω y => (R j ω y.1).coeff (mon y.2)
theorem ad (f : c.Fr N.I R) : ∀ᶠ j in c.UU, N.NameAuxiliaryData R j (N.add R j) := (f.and (N.big 0)).mono fun j ⟨⟨J, d, o⟩, z⟩ => by
  obtain ⟨g, a, b⟩ := ex_eq z.2.2.2.2 (fun _ _ h => z.1 (congrArg Prod.snd h)) d (fun y => Finset.disjoint_right.1 o (N.mem j y))
    fun r => Equiv.addRight fun y => ((r y.1).coeff (mon y.2) : ℤ)
  have := epsilon_spec (p := fun g : Ren => (∀ ω, ∀ a ∉ N.I j, g.1 ω a = ω a) ∧ ∀ ω y, variableMap₂ g (coord (U.blockSide (c.Q j) y) (N.e j y)) ω =
    coord (U.blockSide (c.Q j) y) (N.e j y) ω + ((R j ω y.1).coeff (mon y.2) : ℤ)) ⟨g, fun ω n h => a ω n (N.not_mem.1 h), b⟩
  exact ⟨fun ω n h => this.1 ω n (N.not_mem.2 h), this.2⟩
theorem thin {ε : ℝ} (e : 0 < ε) : ∀ᶠ j in c.UU, card (U.Bk σ V (N.K j)) * (2 / (c.Q j ^ (card V + 1) : ℕ) : ℝ) ≤ ε := by
  filter_upwards [N.big 0, (tendsto_natCast_atTop_atTop.comp c.Q_top).eventually_ge_atTop (card σ * 2 / ε : ℝ)] with j z q
  have : (0 : ℝ) < c.Q j := by exact_mod_cast Nat.zero_lt_of_lt z.2.2.2.1
  have l : ((N.K j + 1 : ℕ) : ℝ) ^ card V ≤ c.Q j ^ card V := by exact_mod_cast Nat.pow_le_pow_left z.2.2.2.1 _
  rw [card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_div_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_le_iff₀ (by positivity), pow_succ', ← mul_assoc, mul_right_comm]
  exact mul_le_mul ((div_le_iff₀' e).1 q) l (by positivity) (by positivity)
theorem gd [Nonempty V] (f : N.Fit R) : c.Gd (N.G + R) ∧ c.AlmostEverywhereEqual (vm (N.add R) N.G) (N.G + R) := by
  have h : ∀ᶠ j in c.UU, JetTheory.Indep (fun ω y => coord (U.blockSide (c.Q j) y) (N.e j y) ω) (R j) ∧ (∀ ω p u, (R j ω p).degreeOf u ≤ N.K j) ∧
      (∀ ω p α, |(R j ω p).coeff α| ≤ c.Q j ^ N.K j) ∧ 0 < c.lg j ∧ c.lg j ≤ c.Q j := by
    filter_upwards [f.1, f.2 1, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j ⟨J, d, o⟩ l t
    exact ⟨JetTheory.indep_of_disjoint (fun _ _ z => funext fun y => co_eq (z _ (N.mem j y))) d o.symm, fun ω p u =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by simpa using (l ω p).1), fun ω p α => by simpa using (l ω p).2 α, t, Real.log_le_self (Nat.cast_nonneg _)⟩
  have lc : ∀ᶠ j in c.UU, Loc ((N.G + R) j) ∧ ∀ ω p u, ((N.G + R) j ω p).degreeOf u ≤ N.K j := h.mono fun j h =>
    ⟨JetTheory.Vars.loc₂ ⟨_, N.dep j⟩ h.1.2.1 (· + ·), fun ω p u => (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (U.pol_deg _ p u) (h.2.1 _ _ _))⟩
  refine ⟨⟨fun v hv => ⟨N.K, ?_⟩, fun y => ⟨fun j => c.Q j ^ (N.K j * (card V * N.K j + 1 - ∑ u, (y.2 u : ℕ))), ?_⟩⟩, fun ε e => ?_⟩
  · filter_upwards [h, lc, N.big (1 + card V + (2 * k + 1) + 4), hv.eventually_windowPower_bounds₂ (2 * k), c.Q_top.eventually_ge_atTop (card σ)] with j h lc z p q
    exact ⟨by omega, z.2.2.1, lc.1, lc.2, (U.taylorCoefficients_hat h.1 z.1 z.2.2.2.1 h.2.2.2.1 h.2.2.2.2 _ _ p.2.2 q z.2.1).imp fun _ a => ⟨U.unif_inst a.1, a.2⟩⟩
  · filter_upwards [h, N.big (8 * k + card V + 8), c.eventually_logScale_le₂, (c.τ_κ 1).le ((card V + 1) * 2)] with j h z g o
    have s : ∑ u, (y.2 u : ℕ) ≤ card V * N.K j := Finset.sum_le_card_nsmul _ _ _ fun u _ => by have := (y.2 u).2; omega
    refine ⟨Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right (N.K j) (by omega))), ?_, fun r hr =>
      U.admissible_taylorCoefficients h.1 z.1 z.2.2.2.1 h.2.2.2.1 h.2.2.2.2 h.2.1 h.2.2.1 (by omega) (y.1, fun u => (y.2 u).castLE (by omega))
        (fun u => show (y.2 u : ℕ) + 3 ≤ _ by have := (y.2 u).2; omega) hr⟩
    rw [Nat.cast_pow, Real.log_pow]
    refine (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans ?_
    have : card V * N.K j + 1 - ∑ u, (y.2 u : ℕ) ≤ (card V + 1) * c.κ j ^ c.E := (Nat.sub_le _ _).trans (by nlinarith [z.2.1, z.2.2.1])
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul z.2.2.1 this)).trans
      ((show _ = c.κ j ^ (2 * c.E) * ((card V + 1) * 2 * c.τ j ^ 1) by ring).trans_le (Nat.mul_le_mul_left _ o))
  · filter_upwards [lc, N.ad f.1, f.2 2, N.big (2 * (card V + 1)), N.thin e] with j lc a l z t
    refine ⟨Loc.variableMap₅ ⟨_, N.dep j⟩ _, lc.1, le_trans (le_trans (JetTheory.Vars.prob_mono₄ fun ω => not_imp_comm.1 fun n => ?_)
      (a.pr z.2.2.2.2 (pow_pos (by omega) _) fun ω y => ?_)) t⟩
    · simp only [not_exists, not_not] at n
      refine Eq.trans (congrArg U.pol (funext fun y => (n y).trans ?_)) (pol_eq (lc.2 ω))
      exact (congrArg (· + _) (U.pol_coeff (fun y => iv (coord (U.blockSide (c.Q j) y) (N.e j y)) ω) y).symm).trans (MvPolynomial.coeff_add _ _ _).symm
    · have u : ((c.Q j : ℤ) ^ (card V + 1)) ^ 2 ≤ c.Q j ^ N.K j := by rw [← pow_mul']; exact pow_le_pow_right₀ (by omega) z.2.1
      have w : (c.Q j : ℤ) ^ N.K j ≤ U.blockSide (c.Q j) y := by exact_mod_cast U.pow_le_blockSide (by omega) y
      rw [Nat.cast_pow]
      nlinarith [(l ω y.1).2 (mon y.2), sq_nonneg (|(R j ω y.1).coeff (mon y.2)| - c.Q j ^ (card V + 1))]
theorem lo : c.Lo (N.K ^ 3) N.G := fun C => (N.big ((card V + 1) * C + 1)).mono fun j z ω p => by
  have l : N.K j * (card V * N.K j + 1) * C ≤ N.K j ^ 3 := calc
    _ ≤ N.K j * (card V * N.K j + N.K j) * C := by gcongr; omega
    _ = N.K j ^ 2 * ((card V + 1) * C) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  refine ⟨le_trans (Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_finsetSum_le fun α _ => (MvPolynomial.totalDegree_monomial_le _ _).trans ?_).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))))) l, fun α => le_trans (pow_le_pow_left₀ (abs_nonneg _) (?_ : _ ≤ (c.Q j : ℤ) ^ (N.K j * (card V * N.K j + 1))) C)
      ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ (by omega) l))⟩
  · simpa [mon, Finsupp.sum_fintype] using U.sum_le α
  · by_cases m : ∀ v, α v < N.K j + 1
    · obtain ⟨a, rfl⟩ := Vl.ex_mon (e := fun _ => N.K j + 1) m
      refine (congrArg _ (U.pol_coeff _ (p, a))).trans_le ((abs_intValue_coord_le (pow_pos (by omega) _) _).trans ?_)
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · obtain ⟨v, m⟩ := not_forall.1 m
      rw [G, MvPolynomial.notMem_support_iff.1 (MvPolynomial.notMem_support_of_degreeOf_lt v ((U.pol_deg _ _ v).trans_lt (by omega))), abs_zero]; positivity
end PartialDegreeName
theorem BoxesWithCopies.not_mem (ξ : c.BoxesWithCopies σ) {i j a} : a ∉ ξ.I i j ↔ ∀ p, a ≠ nm (ξ.m j) (ξ.e j (i, p)) := by
  simp only [BoxesWithCopies.I, Finset.mem_image, Finset.mem_univ, true_and, not_exists, ne_eq, eq_comm]
theorem BoxesWithCopies.swap_renaming_fixes_and_permutes_coord (ξ : c.BoxesWithCopies σ) {j} (t : 2 ≤ ξ.m j) (i i') : (∀ ω, ∀ a ∉ ξ.I i j ∪ ξ.I i' j, (ξ.sw i i' j).1 ω a = ω a) ∧
    ∀ a p, variableMap₂ (ξ.sw i i' j) (coord (ξ.m j) (ξ.e j (a, p))) = coord (ξ.m j) (ξ.e j (Equiv.swap i i' a, p)) :=
  epsilon_spec (p := fun g : Ren => (∀ ω, ∀ a ∉ ξ.I i j ∪ ξ.I i' j, g.1 ω a = ω a) ∧
    ∀ a p, variableMap₂ g (coord (ξ.m j) (ξ.e j (a, p))) = coord (ξ.m j) (ξ.e j (Equiv.swap i i' a, p))) ((exists_renaming_swap_coord t (ξ.e j) i i').imp fun _ h =>
    ⟨fun ω a n => h.1 ω a fun p => ⟨ξ.not_mem.1 (Finset.notMem_union.1 n).1 p, ξ.not_mem.1 (Finset.notMem_union.1 n).2 p⟩, h.2⟩)
theorem nms [Nonempty V] : c.Nms V where
  gd N _ := N.gd
  good_map₂ G g h := ⟨fun v hv => (h.1 v hv).imp fun K a => a.mono fun j ⟨a₁, a₂, a₃, a₄, E, u, p⟩ => ⟨a₁, a₂, a₃.variableMap₅ _, fun _ => a₄ _, fun y => variableMap₂ (g j) (E y), uniform_rename_residue u _,
      (JetTheory.prob_renameVar (g j) (JetTheory.Vars.loc₂ u.1 a₃ fun E G => ∃ y, E y ≠ (G y.1).coeff (mon y.2))).trans_le p⟩,
    fun y => (h.2 y).imp fun β a => a.mono fun j a => ⟨a.1, a.2.1, fun s l => (a.2.2 s l).vmv (g j)⟩⟩
  lo N := ⟨N.lo, N.dep⟩
  add N R R' f f' := ⟨(N.ad f).mono fun j a ω n h => a.1 ω n (N.not_mem.1 h), by
    have s : c.Fr N.I (R + R') := (f.and f').mono fun j ⟨⟨J, d, o⟩, J', d', o'⟩ => ⟨J ∪ J', fun _ _ z => congrArg₂ (· + ·)
      (d fun n m => z n (by simp [Finset.mem_coe.1 m])) (d' fun n m => z n (by simp [Finset.mem_coe.1 m])), Finset.disjoint_union_left.2 ⟨o, o'⟩⟩
    filter_upwards [N.ad f, N.ad f', N.ad s, f', N.big 0] with j a a' s ⟨J, d, o⟩ z
    refine ⟨s.uniq z.2.2.2.2 ?_, fun J d => rn_of z.2.2.2.2 (fun y => Finset.mem_union_left _ (N.mem j y)) a.1 fun ω ω' e y => by
      simp only [a.2, co_eq (e _ (Finset.mem_union_left _ (N.mem j y))), d fun n m => e n (Finset.mem_union_right _ m)]⟩
    convert a.mul a' (J := J) (fun _ _ e => by simp only [d e]) fun y => Finset.disjoint_right.1 o (N.mem j y) using 1
    exact funext₂ fun _ _ => MvPolynomial.coeff_add _ _ _⟩
  wr N R f := (N.ad f).mono fun j a ω z => congrArg U.pol (funext fun y => congrArg (fun x : ZMod _ => (x.val : ℤ)) ((a.2 ω y).trans (by simp [z])))
  comm N R g f r := by
    have s : c.Fr N.I (vm g R) := (f.and r).mono fun j ⟨⟨J, d, o⟩, J', r, o'⟩ => ⟨_, dependsOn_rename_union r d, Finset.disjoint_union_left.2 ⟨o', o⟩⟩
    refine ⟨s, ?_⟩
    filter_upwards [N.ad f, N.ad s, r, N.big 0] with j a s ⟨J, r, o⟩ z
    exact mul_inv_eq_iff_eq_mul.1 ((a.conj r fun y => Finset.disjoint_right.1 o (N.mem j y)).uniq z.2.2.2.2 s)
  conj I g r a h := ⟨(a.and h).mono fun _ z => TN.conj z.1 z.2, a.mono fun _ z => (rn_iff.1 z).1⟩
  ex N N' e d := by
    obtain ⟨K, e', o⟩ := N'
    obtain rfl : N.K = K := e
    refine (Filter.skolem (α := fun _ => Ren) (P := fun j g => Renaming g.1 (N.I j ∪ PartialDegreeName.I ⟨N.K, e', o⟩ j) ∧
      variableMap₂ g (N.G j) = PartialDegreeName.G ⟨N.K, e', o⟩ j ∧ variableMap₂ g (PartialDegreeName.G ⟨N.K, e', o⟩ j) = N.G j)).1 ?_
    filter_upwards [d, N.big 0, o] with j d z o'
    have m := PartialDegreeName.mem ⟨N.K, e', o⟩ j
    obtain ⟨g, a, b⟩ := ex_eq (σ := Bool × U.Bk _ V (N.K j)) (β := fun y => U.blockSide (c.Q j) y.2) (e := fun y => cond y.1 (N.e j) (e' j) y.2) (J := ∅) (Y := fun _ => ())
      (fun y => z.2.2.2.2 _) (by
        rintro ⟨_ | _, y⟩ ⟨_ | _, y'⟩ h
        exacts [congrArg _ (o'.1 (congrArg Prod.snd h)), (Finset.disjoint_left.1 d (N.mem j y') (Eq.subst h (m y))).elim,
          (Finset.disjoint_left.1 d (N.mem j y) (Eq.subst h.symm (m y'))).elim, congrArg _ (z.1 (congrArg Prod.snd h))]) (fun _ _ _ => rfl) (by simp)
      fun _ => Function.Involutive.toPerm (fun X y => X (!y.1, y.2)) fun X => funext fun ⟨t, _⟩ => by cases t <;> rfl
    have u : ∀ y : Bool × U.Bk _ V (N.K j), nm (U.blockSide (c.Q j) y.2) (cond y.1 (N.e j) (e' j) y.2) ∈ N.I j ∪ PartialDegreeName.I ⟨N.K, e', o⟩ j := by
      rintro ⟨_ | _, y⟩
      exacts [Finset.mem_union_right _ (m y), Finset.mem_union_left _ (N.mem j y)]
    exact ⟨g, rn_of (fun y => z.2.2.2.2 _) u a fun ω ω' e y => by rw [b, b, funext fun y => co_eq (e _ (u y))],
      funext fun ω => congrArg U.pol (funext fun y => congrArg (fun x : ZMod _ => (x.val : ℤ)) (b ω (true, y))),
      funext fun ω => congrArg U.pol (funext fun y => congrArg (fun x : ZMod _ => (x.val : ℤ)) (b ω (false, y)))⟩
  tw N := by
    have : ∀ j s, ∃ g : Ren, Renaming g.1 (N.I j) ∧ ((N.e j).Injective ∧ N.K j < c.Q j ∧ card V + 2 + (card V + 1) ≤ N.K j ∧ (∀ u, s u ≤ c.Q j) →
        JetTheory.pr (fun ω => variableMap₂ g (N.G j) ω ≠ fun p => polynomialTranslation₂ s (N.G j ω p)) ≤ card (U.Bk _ V (N.K j)) * (2 / (c.Q j ^ (card V + 1) : ℕ))) := fun j s => by
      by_cases h : (N.e j).Injective ∧ N.K j < c.Q j ∧ card V + 2 + (card V + 1) ≤ N.K j ∧ ∀ u, s u ≤ c.Q j
      · exact (ex_tw h.1 h.2.1 h.2.2.1 h.2.2.2 (N.mem j)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
      · exact ⟨1, rn_iff.2 ⟨fun _ _ _ => rfl, fun _ _ => id⟩, fun a => (h a).elim⟩
    choose 𝒯 r a using this
    refine ⟨𝒯, fun s l ε e => ?_, r⟩
    filter_upwards [l, N.big _, N.thin e] with j l z t
    exact ⟨Loc.variableMap₅ ⟨_, N.dep j⟩ _, Loc.comp ⟨_, N.dep j⟩ fun G p => polynomialTranslation₂ (s j) (G p), (a j _ ⟨z.1, z.2.2.2.1, z.2.1, l⟩).trans t⟩
  new σ _ I := ⟨fun K h => by
    choose e a _ using fun j => U.fresh_names (U.Bk σ V (K j)) (U.blockSide (c.Q j)) (I j)
    exact ⟨⟨K, fun j => e j, h.mono fun j h => ⟨(e j).injective, h⟩⟩, rfl, .of_forall fun j => Finset.disjoint_right.2 fun n m =>
      (PartialDegreeName.not_mem _).2 fun y z => a j y (Eq.subst z m)⟩, fun ξ => by
    choose e a a' using fun j => ex_new (ξ.e j) j ((I j).sup (·.2))
    exact ⟨⟨ξ.m, e, ξ.ok⟩, rfl, fun i => .of_forall fun j => Finset.disjoint_right.2 fun n m => (BoxesWithCopies.not_mem _).2 fun p z =>
      (a j i p).not_ge ((congrArg Prod.snd z).ge.trans (Finset.le_sup (f := (·.2)) m)), fun i => ((eventually_ge_atTop i).filter_mono c.b.le).mono fun j => a' j i⟩⟩
  sw {σ} _ ξ i i' := ξ.ok.mono fun j t => by
    have s := ξ.swap_renaming_fixes_and_permutes_coord t
    have o : ∀ i i' ω n, (∀ y, n ≠ nm (ξ.m j) (ξ.e j y)) → (ξ.sw i i' j).1 ω n = ω n := fun i i' ω n h =>
      (s i i').1 ω n (Finset.notMem_union.2 ⟨ξ.not_mem.2 fun _ => h _, ξ.not_mem.2 fun _ => h _⟩)
    have u : ∀ y : Bool × σ, nm (ξ.m j) (ξ.e j (cond y.1 i i', y.2)) ∈ ξ.I i j ∪ ξ.I i' j := by
      rintro ⟨_ | _, y⟩ <;> simp only [BoxesWithCopies.I, cond, Finset.mem_union, Finset.mem_image_of_mem _ (Finset.mem_univ y), true_or, or_true]
    refine ⟨rn_of (fun _ => t) u (fun ω n h => (s i i').1 ω n (Finset.notMem_union.2 ⟨ξ.not_mem.2 fun p => h (true, p), ξ.not_mem.2 fun p => h (false, p)⟩))
      fun ω ω' e y => ?_, fun n a => funext₂ fun ω p => congrArg (fun X => MvPolynomial.C (n j * iv X ω)) ((s i i').2 a p), fun a a' =>
      TN.ext (β := fun _ => ξ.m j) (e := ξ.e j) (fun _ => t) (fun ω n h => (o _ _ _ n h).trans (o _ _ _ n h)) (fun ω n h => (o _ _ _ n h).trans (o _ _ _ n h)) fun ω y => ?_⟩
    · rw [(s i i').2, show Equiv.swap i i' (cond y.1 i i') = cond (!y.1) i i' by cases y.1 <;> simp]
      exact co_eq (e _ (u (!y.1, y.2)))
    · have m : ∀ (g g' : Ren) (X : NameSampleSpace → ZMod (ξ.m j)), variableMap₂ (g * g') X = variableMap₂ g (variableMap₂ g' X) := fun _ _ _ => rfl
      rw [m, m, (s _ _).2 y.1 y.2, (s _ _).2, (s _ _).2 y.1 y.2, (s _ _).2, (Equiv.swap i i').injective.swap_apply]
end Rc
theorem names_shifts_exchanges : VariableNamesStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => have := h.ne; Rc.nms

end TranscendenceDegreeOne.E
