import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.Finiteness
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.AxSenTate
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.LeadingTerm


noncomputable section

namespace ProPGrothendieck.SO.G
open Finset Filter Topology AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p)))
include o

omit o in
theorem sen_exists_fixed_norm_sub_lt_one_of_ne_two (p2 : ¬ p = 2) {G : Subgroup H} (C : Subgroup G) (z : PadicAlgCl p) (h : ∀ g ∈ C, ‖g • z - z‖ ≤ (p : ℝ)⁻¹) : ∃ y : PadicAlgCl p, (∀ g ∈ C, g • y = y) ∧ ‖z - y‖ < 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have i : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  obtain ⟨y, a, b⟩ := ax_sen_exists_fixed_near_of_three_le (Γ := C) hp.out (hp.out.two_le.lt_of_ne' p2) adm_norm_p (fun g => isom_bar _) _ z (((minpoly ℚ_[p] z).aroots (PadicAlgCl p)).toFinset.filter fun v => ∃ g : C, g • z = v) rfl
    (fun v => ⟨fun m => (mem_filter.1 m).2, fun ⟨g, e⟩ => mem_filter.2 ⟨Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero i, e ▸
      (Polynomial.aeval_algHom_apply g.1.1.1.1 z _).trans (by rw [minpoly.aeval, map_zero])⟩), g, e⟩⟩) _ fun g => h g.1 g.2
  refine ⟨y, fun g m => a ⟨g, m⟩, b.trans_lt ?_⟩
  rw [mul_inv_lt_iff₀ (by positivity), one_mul]
  refine (Real.rpow_lt_rpow_of_exponent_lt p1 ?_).trans_eq (Real.rpow_one _)
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axExponent, div_lt_one two_pos]
  exact sub_lt_self _ (by positivity)

omit o hp in
theorem eventually_eq_one_of_senOperator_zero_of_odd {p : ℕ} [Fact p.Prime] (hp : ¬ p = 2) {H : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p))) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) (c : Continuous ρ)
    (h : ProPGrothendieck.SurfaceGroupOuterActions.IsSenOperatorAtEveryPrime ρ 0) : ∀ᶠ s in 𝓝 1, ρ s = 1 := by
  have pp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have r1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  obtain ⟨G, oG, b, hz⟩ := sen_exists_approx_coboundary_of_senOperator_zero_atEveryPrime ρ pp.two_le o c h
  have op : ∀ k, IsOpen (sen_G ρ b k : Set H) := fun k => Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.and (oG.mem_nhds G.one_mem) (eventually_all.2 fun i => eventually_all.2 fun j =>
    ((show Continuous fun s => ‖(ρ s - 1) i j‖ by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp; positivity)).mono fun _ => le_of_lt))
  have mo : ∀ k, sen_G ρ b (k + 1) ≤ sen_G ρ b k := fun k s m => ⟨m.1, fun i j => (m.2 i j).trans (pow_le_pow_of_le_one (by positivity) r1.le k.le_succ)⟩
  choose φ f1 f2 using sen_exists_hom_norm_leading_term_dichotomy ρ b
  choose β hβ using fun k => sen_l1 o (φ k) (Subgroup.isOpen_mono (fun s m => ⟨⟨s, mo _ m⟩, (f1 k _).2 m, rfl⟩) (op (k + 2)))
  have nq : ∀ a : ℚ_[p], ‖algebraMap ℚ_[p] (PadicAlgCl p) a‖ = ‖a‖ := PadicAlgCl.norm_extends p
  have qs : ∀ l k s, p * sen_q ρ l (k + 1) s = sen_q ρ l k s := fun l k s => by
    have : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
    rw [sen_q, sen_q, pow_succ]; field_simp
  have n1 := sen_sq (β := β) (m := p ^ (Fintype.card (ι × ι) - 1)) (inv_pos.2 (by linarith)) (pow_pos pp.pos _) (fun k => adm_norm_p.symm.trans_le (hβ k).1) fun k lt => by
    obtain ⟨l, s, n, up⟩ := (hβ k).2.2.2.2 lt
    obtain ⟨z, hz⟩ := hz l (k + 1)
    replace hz := fun s : sen_G ρ b (k + 1) => hz s.1 s.2.1 s.2.2
    obtain ⟨y, y1, y2⟩ := sen_exists_fixed_norm_sub_lt_one_of_ne_two hp (MonoidHom.mk' (fun g => Multiplicative.ofAdd (sen_c (φ (k + 1)) l g)) (by simp [sen_c])).ker z fun g m => by
      have := adm_add_le (hz ⟨g, mo _ g.2⟩) ((nq _).trans_le ((f2 (k + 1) l g).1 m))
      rwa [sub_add_cancel] at this
    have ne : ∀ (a : PadicAlgCl p) (g : sen_G ρ b (k + 1)), g • a - a - algebraMap ℚ_[p] _ (sen_q ρ l (k + 2) g) = g • z - z - algebraMap ℚ_[p] _ (sen_q ρ l (k + 2) g) + (z - a) - g • (z - a) := fun a g => by
      rw [smul_sub]; ring
    obtain ⟨a, a1, a2⟩ := (hβ (k + 1)).2.2.2.1 l y y1 fun g m => by
      have : ‖g • y - y - algebraMap ℚ_[p] _ (sen_q ρ l (k + 2) g)‖ < 1 := (congrArg norm (ne y ⟨g, mo _ g.2⟩)).trans_lt <| adm_sub_lt (adm_add_lt ((hz ⟨g, mo _ g.2⟩).trans_lt r1) y2) ((isom_bar _ _).trans_lt y2)
      have e := (nq _).trans ((f2 (k + 1) l g).2 m)
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (this.trans_eq e.symm).ne
      rwa [sub_add_cancel, e, max_eq_right (le_of_lt ‹_›)] at this
    have za : ‖z - a‖ ≤ max 1 ‖y - a‖ := by simpa using adm_add_le (le_max_of_le_left y2.le) (le_max_right 1 ‖y - a‖)
    have ga : ∀ g : sen_G ρ b (k + 1), ‖g • a - a - algebraMap ℚ_[p] _ (sen_q ρ l (k + 2) g)‖ ≤ max 1 ‖y - a‖ := fun g =>
      ne a g ▸ adm_sub_le (adm_add_le (le_max_of_le_left ((hz g).trans r1.le)) za) ((isom_bar _ _).trans_le za)
    have := up a (mem_fixedField_iff_forall_smul_eq.2 fun g m => mem_fixedField_iff_forall_smul_eq.1 a1 ⟨g, (f1 k g).1 m⟩ trivial) _ (mem_fixedField_iff_forall_smul_eq.2 fun g _ => AlgEquiv.commutes _ _) _ (le_max_left _ _)
      (by rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_mul, nq, qs, (f2 k l s).2 n]) (fun g m => ?_) (ga s)
    · have cd : 0 < Fintype.card (ι × ι) := Fintype.card_pos_iff.2 (by_contra fun e => n (sum_eq_zero fun i _ => absurd ⟨i⟩ e))
      rw [← Nat.sub_add_cancel cd, pow_succ, Nat.add_sub_cancel] at this
      have b0 := fun k => (inv_pos.2 (by linarith : (0 : ℝ) < p)).trans_le (adm_norm_p.symm.trans_le (hβ k).1)
      refine pow_le_pow_succ_of_pow_bounds_of_three_le (b0 k) lt.le (b0 _).le (le_max_of_le_left zero_le_one) (pow_pos pp.pos _) (pp.two_le.lt_of_ne' hp) this ?_
      rcases le_total 1 ‖y - a‖ with e | e
      · rwa [max_eq_right e]
      · simpa [max_eq_left e] using (hβ _).2.1
    have q := (f2 k l g).1 m
    rw [← qs, norm_mul, Padic.norm_p, mul_le_iff_le_one_right (by positivity)] at q
    simpa using adm_add_le (ga g) (le_max_of_le_left ((nq _).trans_le q))
  have al : ∀ k, sen_G ρ b 1 ≤ sen_G ρ b (k + 1) := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i => exact fun s m => (f1 k ⟨s, i m⟩).1 (funext fun j => by_contra fun e => n1 k ((hβ k).2.2.1 (Pi.single j 1) ⟨s, i m⟩ (by rw [sen_c, single_one_dotProduct]; exact e)))
  refine mem_of_superset ((op 1).mem_nhds (one_mem _)) fun s m => sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1 ?_)
  exact ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r1).comp (tendsto_add_atTop_nat 1)) fun k => (al k m).2 i j

end ProPGrothendieck.SO.G
