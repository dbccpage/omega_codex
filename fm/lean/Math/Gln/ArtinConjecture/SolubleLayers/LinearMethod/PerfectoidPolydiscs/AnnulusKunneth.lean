import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.StalkResolution
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.FibreFunctions
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
namespace PerfectoidKunneth
variable {t : AddChar (PInvertedNaturals p) S} {k : ℤ} {a : ℚ} {ω : ℚ →₀ AlexanderSpanierDeRhamCochain p R} {y : Pt p S}

theorem exists_sec {φ} (c : (small r).Closed Z 0 φ) (r0 : 0 < r) : ∃ s, IsSec Z r s ∧ ∀ x ∈ Z, Rep x r φ (s x) := by
  refine ⟨fun x => Classical.epsilon (Rep x r φ), fun x m => ?_, fun x m => Classical.epsilon_spec (exists_rep c m)⟩
  obtain ⟨v, h⟩ := exists_rep c m
  obtain ⟨a, b, b0, l⟩ := x.exists_frac_near v r0
  obtain ⟨F, k⟩ := Val.frac (isCompact_singleton (x := x)) a (b := b) (by simpa)
  refine ⟨a, b, b0, ?_⟩
  filter_upwards [k x rfl, ((isSoft_small r0.le).isOpen_null 0 _ (sub_mem c.deg (AlexanderSpanierDeRhamCochain.deg_fn F))).mem_nhds
    (((h.sub (k x rfl).self_of_nhds.rep).null_iff r0).2 l)] with y u n
  have e : Rep y r φ _ := ⟨F, u, n⟩
  exact ((e.sub (Classical.epsilon_spec ⟨_, e⟩)).null_iff r0).1 (by rw [sub_self]; exact zero_mem _)

theorem vanishes_fibre (h : IsPerfDisc f t Z' Z) (r0 : 0 < r) {W} (l : W ⊆ above f Z' {x}) (c : IsCompact W) (k0 : k ≠ 0) : (small r).Vanishes W k := by
  refine acyclic (isSoft_small r0.le) (fun _ _ => vanishes_point) (fun U u V v c c' φ cl => ?_) c k0
  obtain ⟨s, sec, rep⟩ := exists_sec cl r0
  obtain ⟨a, b, a', b', n, n', H⟩ := sec.split h r0 (u.trans l) (v.trans l) c c'
  obtain ⟨F, e⟩ := Val.frac c a n
  obtain ⟨F', e'⟩ := Val.frac c' a' n'
  exact ⟨_, _, closed_fn c fun y m => (e y m).self_of_nhds.isAnalytic_of_value, closed_fn c' fun y m => (e' y m).self_of_nhds.isAnalytic_of_value,
    fun y m => ((((e y m.1).self_of_nhds.rep.add (e' y m.2).self_of_nhds.rep).sub (rep y m)).null_iff r0).2 (H y m)⟩

theorem sum_eq : sum t f ε ω = ∑ a ∈ ω.support, mono t ε a * AlexanderSpanierDeRhamCochain.map f (ω a) := rfl
theorem sum_of {I} (l : ω.support ⊆ I) : sum t f ε ω = ∑ a ∈ I, mono t ε a * AlexanderSpanierDeRhamCochain.map f (ω a) :=
  Finsupp.sum_of_support_subset ω l _ fun _ _ => map_zero _

theorem val_mono (m : a ∈ exps p ε) (l : ε ≤ y (t 1)) : ∃ F, mono t ε a = AlexanderSpanierDeRhamCochain.fn F ∧ Val y F (pw t y a) := by
  rcases exps_cases m with ⟨c, -⟩ | ⟨c, e0, m⟩ <;> simp only [mono, pw, c, ↓reduceIte]
  · exact ⟨_, rfl, .X _⟩
  refine ⟨_, rfl, .inv (by positivity) ((half_lt_self (by positivity)).trans_le ?_)⟩
  rw [val_char, coe_ex m, Rat.cast_neg]; exact Real.rpow_le_rpow e0.le l (by simpa using le_of_not_ge c)

theorem norm_pw_le_max_rpow (m : a ∈ exps p ρ) (l : y (t 1) ∈ Set.Icc ρ ρ') : ‖pw t y a‖ ≤ max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)) := by
  rw [norm_ratPow y m]
  rcases exps_cases m with ⟨c, -⟩ | ⟨c, e0, -⟩
  · exact le_max_of_le_right (Real.rpow_le_rpow (y.nonneg _) l.2 (by simpa))
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos e0 l.1 (by simpa using le_of_not_ge c))

theorem zero_rpow_le (l : 0 < ρ) (a : ℝ) : (0 : ℝ) ^ a ≤ ρ ^ a := by by_cases e : a = 0 <;> simp [e, Real.rpow_nonneg l.le]

theorem sum_deg (d : ∀ a, ω a ∈ deRhamComplex.deg k) : sum t f ε ω ∈ deRhamComplex.deg k := by
  rw [sum_eq, ← zero_add k]
  exact sum_mem fun a _ => AlexanderSpanierDeRhamCochain.deg_mul (by unfold mono; split_ifs <;> exact AlexanderSpanierDeRhamCochain.deg_fn _) (AlexanderSpanierDeRhamCochain.deg_map (d a))

theorem sum_change (r0 : 0 < r) (s : ↑ω.support ⊆ exps p ε) (g : ∀ a, ω a ∈ deRhamComplex.reg (y.comap f)) (l : ε ≤ ρ) (l' : ρ ≤ y (t 1)) :
    sum t f ρ ω - sum t f ε ω ∈ (small r).null y := by
  rw [sum_eq, sum_eq, ← Finset.sum_sub_distrib]
  refine sum_mem fun a m => ?_
  obtain ⟨F, e, v⟩ := val_mono (s m) (l.trans l')
  obtain ⟨F', e', v'⟩ := val_mono (a := a) ((s m).imp_right (And.imp_left l.trans_lt')) l'
  rw [e, e', ← sub_mul, ← map_sub]
  exact AlexanderSpanierDeRhamCochain.fn_mul_small (v'.sub v).isAnalytic_of_value (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using (v'.sub v).tendsto)) (AlexanderSpanierDeRhamCochain.reg_map (g a)) r0

variable (r ρ ρ') in
abbrev laurentCoeffComplex : Cx (Pt p R) (ℚ →₀ AlexanderSpanierDeRhamCochain p R) := directSumComplex deRhamComplex (fun a : ℚ => (small (r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)))).null) (exps p ρ)

theorem laurent_closed_iff : (laurentCoeffComplex r ρ ρ').Closed Z k ω ↔ ↑ω.support ⊆ exps p ρ ∧ ∀ a : ℚ, (small (r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)))).Closed Z k (ω a) := closed_sum
theorem laurent_exact_iff (s : ↑ω.support ⊆ exps p ρ) : (laurentCoeffComplex r ρ ρ').Exact Z k ω ↔ ∀ a : ℚ, (small (r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)))).Exact Z k (ω a) := exact_sum s

theorem isHom_sum (r0 : 0 < r) (l : 0 < ρ') : (laurentCoeffComplex r ρ ρ').IsHom (small r) (Pt.comap f) (ann t Z' ρ ρ') 0 (sum t f ρ).toAddMonoidHom := by
  refine ⟨Pt.continuous_comap f, fun k ω d => by rw [add_zero]; exact sum_deg d.2, ?_, ?_, ?_⟩ <;> intro k ω d y m g
  all_goals rw [LinearMap.toAddMonoidHom_coe, sum_eq (ω := ω)]
  on_goal 3 => rw [sum_of (ω := (laurentCoeffComplex r ρ ρ').d ω) (Finsupp.support_mapRange (hf := map_zero _)), map_sum, ← Finset.sum_sub_distrib]
  all_goals
    refine sum_mem fun a n => ?_
    obtain ⟨F, e, v⟩ := val_mono (d.1 n) m.2.1
    rw [e]
  exacts [AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_fn v.isAnalytic_of_value) (AlexanderSpanierDeRhamCochain.reg_map (g a)), v.mul_null r0 (by positivity) (norm_pw_le_max_rpow (d.1 n) m.2) (AlexanderSpanierDeRhamCochain.small_map (g a)),
    by rw [show (laurentCoeffComplex r ρ ρ').d ω a = AlexanderSpanierDeRhamCochain.D (ω a) from rfl, ← AlexanderSpanierDeRhamCochain.D_map]; exact D_fn_mul v.isAnalytic_of_value r0 (AlexanderSpanierDeRhamCochain.reg_map (g a))]

theorem bij_ann (h : IsPerfDisc f t Z' Z) (r0 : 0 < r) (l0 : 0 ≤ ρ) (l1 : ρ ≤ ρ') (l : ρ' ∈ Set.Ioo 0 1) (k) :
    (laurentCoeffComplex r ρ ρ').Bij (small r) (sum t f ρ) Z k (ann t Z' ρ ρ') k := by
  have w0 (a : ℚ) : 0 < max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)) := lt_max_of_lt_right (Real.rpow_pos_of_pos l.1 _)
  have P := proper_ann h ρ l
  have rep {x : Pt p R} {ω : ℚ →₀ AlexanderSpanierDeRhamCochain p R} {c : ℚ → x.H} {I} (s : ω.support ⊆ I) (i : ↑I ⊆ exps p ρ)
      (H : ∀ a : ℚ, Rep x (r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ))) (ω a) (c a)) (y : Fib f Z' x) (m : y.pt (t 1) ∈ Set.Icc ρ ρ') :
      Rep y.pt r (sum t f ρ ω) (∑ a ∈ I, pw t y.pt a * algebraMap _ _ (c a)) := by
    rw [sum_of s]; refine .sum fun a n => ?_
    obtain ⟨F, e, v⟩ := val_mono (i n) m.1
    rw [e]; exact ((H a).map y.eq).mul v r0 (w0 a) (norm_pw_le_max_rpow (i n) m)
  refine bij_proper (soft_sum fun a => isSoft_small (div_pos r0 (w0 a)).le) r0 h.base P (isHom_sum r0 l.1) (fun x m k k0 =>
    ⟨fun ω c => (laurent_exact_iff c.deg.1).2 fun a => vanishes_point k0 _ ((laurent_closed_iff.1 c).2 a),
      vanishes_fibre (x := x) h r0 (fun _ m => ⟨m.1.1, m.2⟩) (P.compact _ (by simpa) isCompact_singleton) k0⟩) (fun x m ω cl n a => ?_) (fun x m φ cl => ?_) k
  · by_cases ma : a ∈ ω.support
    swap; rw [Finsupp.notMem_support_iff.1 ma]; exact zero_mem _
    obtain ⟨s, cl⟩ := laurent_closed_iff.1 cl
    choose c H using fun a => exists_rep (cl a) (Set.mem_singleton x)
    obtain ⟨σ, s0, s1, e⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ∈ Set.Icc ρ ρ' ∧ max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)) = σ ^ (a : ℝ) := by
      by_cases c : ρ ^ (a : ℝ) ≤ ρ' ^ (a : ℝ)
      · exact ⟨ρ', l.1, ⟨l1, le_rfl⟩, max_eq_right c⟩
      · exact ⟨ρ, l0.lt_of_ne fun e => c (e ▸ zero_rpow_le l.1 _), ⟨le_rfl, l1⟩, max_eq_left (le_of_not_ge c)⟩
    obtain ⟨y, rfl, C⟩ := cauchy h m ⟨s0, s1.2.trans_lt l.2⟩ _ s c ma
    refine ((H a).null_iff (div_pos r0 (w0 a))).2 ?_
    rw [lt_div_iff₀ (w0 a), e]
    exact C.trans_lt (((rep le_rfl s H y s1).null_iff r0).1 (n _ ⟨⟨y.mem, s1⟩, y.eq⟩))
  · obtain ⟨s, sec, e⟩ := exists_sec cl r0
    obtain ⟨c, i, L⟩ := sec.laurent h r0 m l0 l
    obtain ⟨ω, sub, H⟩ := choose_fs c (P := fun a c (φ : AlexanderSpanierDeRhamCochain p R) => (∀ r, (small r).Closed {x} 0 φ) ∧ ∃ v, (∀ r, Rep x r φ v) ∧ ‖c - v‖ < r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)))
      (fun a => ⟨fun _ => .zero, 0, fun _ => .zero, by simpa using div_pos r0 (w0 a)⟩) fun a =>
        let ⟨F, w, v, l⟩ := Val.dense (c a) (div_pos r0 (w0 a)); ⟨AlexanderSpanierDeRhamCochain.fn F, fun _ => closed_fn isCompact_singleton (forall_eq.2 v.isAnalytic_of_value), w, fun _ => v.rep, l⟩
    choose H1 v H2 H3 using H
    refine ⟨ω, laurent_closed_iff.2 ⟨fun a m => i a (sub m), fun a => H1 a _⟩, fun y m => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ z : Fib f Z' x, z.pt = y := ⟨⟨y, m.1.1, m.2⟩, rfl⟩
    refine (((e _ m).sub (rep sub i (fun a => H2 a _) y m.1.2)).null_iff r0).2 ((near_iff ?_).2 (L y m.1.2))
    rw [sub_sub_sub_cancel_left, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine ultrametric_norm_sum_lt₅ r0 fun a n => ?_
    grw [← mul_sub, ← map_sub, norm_mul, norm_algebraMap', norm_pw_le_max_rpow (i a n) m.1.2, ← lt_div_iff₀' (w0 a)]; exact H3 a

end ArtinSoluble.L.BerkovichSpaces.PerfectoidKunneth
