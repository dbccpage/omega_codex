import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Basic

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers.Room

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Set
open Grand.Variety (ev od tens tens_subset mul_mem_tens finite_tens)
open Submodule (subset_span span_le)
open Real (exp)
open scoped ENNReal Pointwise

variable {R : Type} [OpField R] {M : Room R} {Y Z g g' : Set R} {k : ℕ} {H H' θ θ' ε ε' D l c c' t : ℝ}

theorem long_subset (A : Degrees M.root) (z : Z ⊆ A t) (ne : k ≠ 0) : M.long k Z ⊆ A t := (A.image ne).2 (A.pow z k)

theorem long_finite (h : Z.Finite) (k) : (M.long k Z).Finite := (pow_finite h k).image _

theorem long_unit (h : ∃ u ∈ Z, IsUnit u) (k) : ∃ u ∈ M.long k Z, IsUnit u := let ⟨_, m, u⟩ := pow_unit h k; ⟨_, mem_image_of_mem _ m, u.map _⟩

namespace Contacts

variable {C : M.Contacts}

theorem tot_poly : (C.tot H : Set R) ⊆ M.poly := let ⟨_, l⟩ := C.tot_le H; fun _ m => M.poly_mem (l m)

namespace Rel

theorem mono (h : C.Rel H θ ε g) (a : H ≤ H') (b : θ' ≤ θ) (c : ε ≤ ε') : C.Rel H' θ' ε' g := ⟨h.1, h.2.trans (C.tot.mono a), C.mono h.3 b c le_rfl⟩

theorem union (h : C.Rel H θ ε g) (k : C.Rel H θ ε' g') : C.Rel H θ (ε + ε') (g ∪ g') := ⟨h.1.union k.1, union_subset h.2 k.2, C.union h.3 k.3⟩

theorem moved (h : C.Rel H θ ε g) (J) : C.Rel H θ ε (move J '' g) := ⟨h.1.image _, image_subset_iff.2 fun _ m => C.tot.moved J (h.2 m), C.moved J h.3⟩

theorem root (ne : k ≠ 0) (h : C.Rel (k * H) (k * θ) ε g) : C.Rel H θ ε (M.root k '' g) := ⟨h.1.image _, (C.tot.image ne).2 h.2, (C.flow ne).2 h.3⟩

theorem near (h : C.Rel H θ ε g) : C.Near H θ ε g := ⟨g, h, subset_span⟩

theorem one : C.Rel 0 0 0 1 := ⟨finite_one, one_subset.2 (C.tot.one le_rfl), C.one⟩

end Rel

namespace Near

theorem mono (h : C.Near H θ ε Z) (a : H ≤ H') (b : θ' ≤ θ) (c : ε ≤ ε') : C.Near H' θ' ε' Z := h.imp fun _ => And.imp_left (·.mono a b c)

theorem span (h : C.Near H θ ε Z) (l : Y ⊆ M.span Z) : C.Near H θ ε Y := h.imp fun _ => And.imp_right fun k => l.trans (span_le.2 k)

theorem subset (h : C.Near H θ ε Z) (l : Y ⊆ Z) : C.Near H θ ε Y := h.span (l.trans subset_span)

theorem union : C.Near H θ ε Y → C.Near H θ ε' Z → C.Near H θ (ε + ε') (Y ∪ Z)
  | ⟨_, a, y⟩, ⟨_, b, z⟩ => ⟨_, a.union b, union_subset (y.trans (Submodule.span_mono subset_union_left)) (z.trans (Submodule.span_mono subset_union_right))⟩

theorem moved (J) : C.Near H θ ε Z → C.Near H θ ε (move J '' Z) | ⟨_, a, z⟩ => ⟨_, a.moved J, M.hom_span (moveHom J) (fun _ => M.copy_poly _) z⟩

theorem root (ne : k ≠ 0) : C.Near (k * H) (k * θ) ε Z → C.Near H θ ε (M.root k '' Z)
  | ⟨_, a, z⟩ => ⟨_, a.root ne, M.hom_span (M.root k).toRingHom (fun _ => (M.root_poly ne).2) z⟩

end Near

variable (C) in
def Deep (H l c : ℝ) (Z : Set R) : Prop := ∃ g, (∀ r, C.Rel H r (c * exp (l * r)) g) ∧ Z ⊆ M.span g

namespace Deep

theorem near (h : C.Deep H l c Z) (r) : C.Near H r (c * exp (l * r)) Z := h.imp fun _ => And.imp_left (· r)

theorem mono (h : C.Deep H l c Z) (a : H ≤ H') (b : c ≤ c') (k : Y ⊆ M.span Z) : C.Deep H' l c' Y :=
  h.imp fun _ h => ⟨fun r => (h.1 r).mono a le_rfl (by gcongr), k.trans (span_le.2 h.2)⟩

theorem union : C.Deep H l c Y → C.Deep H l c' Z → C.Deep H l (c + c') (Y ∪ Z)
  | ⟨_, a, y⟩, ⟨_, b, z⟩ => ⟨_, fun r => add_mul c c' _ ▸ (a r).union (b r),
    union_subset (y.trans (Submodule.span_mono subset_union_left)) (z.trans (Submodule.span_mono subset_union_right))⟩

theorem moved (J) : C.Deep H l c Z → C.Deep H l c (move J '' Z) | ⟨_, a, z⟩ => ⟨_, (a · |>.moved J), M.hom_span (moveHom J) (fun _ => M.copy_poly _) z⟩

theorem zero (p : 0 < c) : C.Deep H l c {0} := ⟨_, fun r => ⟨finite_singleton _, by simp, C.of_norm r (zero_mem (C.tot 0)) (by rw [norm_zero]; positivity)⟩, subset_span⟩

theorem one (p : 0 ≤ l) : C.Deep 0 l 2 1 := ⟨1, fun r => (le_total r 0).elim (Rel.one.mono le_rfl · (by positivity)) fun q =>
  ⟨finite_one, Rel.one.2, C.of_norm r (C.tot.one le_rfl) (by linarith [rank_le_one (1 : R), Real.one_le_exp (mul_nonneg p q)])⟩, subset_span⟩

theorem tens : C.Near H θ ε Y → C.Deep H' l c Z → C.Deep (H + H') l ((ε + exp (-(l * θ))) * c) (Grand.Variety.tens Y Z)
  | ⟨_, a, y⟩, ⟨_, b, z⟩ => ⟨_, fun r => ⟨finite_tens a.1 (b r).1, C.tot.tens a.2 (b r).2, C.mono (C.tens a.3 (b r).3 (b _).3) le_rfl
    (le_of_eq (by rw [mul_sub, sub_eq_add_neg, Real.exp_add]; ring)) le_rfl⟩, M.tens_span y z⟩

end Deep

theorem Near.deep (h : C.Near H θ ε Z) (p : 0 ≤ l) : ∀ k : ℕ, C.Deep (k * H) l ((ε + exp (-(l * θ))) ^ k * 2) (pow Z k)
  | 0 => by simpa [pow] using Deep.one p
  | k + 1 => (Deep.tens h (h.deep p k)).mono (by push_cast; linarith) (le_of_eq (by ring)) subset_span

theorem Near.pow (h : C.Near H θ ε Z) (p : 0 ≤ l) (k : ℕ) (r) : C.Near (k * H) (k * r) ((ε * exp (l * r) + exp (l * (r - θ))) ^ k * 2) (pow Z k) :=
  ((h.deep p k).near _).mono le_rfl le_rfl <| le_of_eq <| by
    rw [mul_left_comm l, Real.exp_nat_mul, mul_right_comm, ← mul_pow, add_mul, ← Real.exp_add]; ring_nf

variable (C)

theorem eventually_long (lt : θ' < θ) : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃H Z⦄, C.Near H (θ - ε) ε Z → ∀ δ > 0, ∀ᶠ m in atTop, C.Near H θ' δ (M.long m Z) := by
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds <| (Continuous.tendsto (f := fun ε => ε * exp (1 * θ') + exp (1 * (θ' - (θ - ε))))
    (by fun_prop) 0).eventually_lt_const (u := 1) (by simpa)] with ε (p : 0 < ε) small H Z h δ q
  filter_upwards [eventually_ne_atTop 0, ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).mul_const 2).eventually_le_const (u := δ) (by simpa)]
    with m ne l using ((h.pow zero_le_one m θ').root ne).mono le_rfl le_rfl l

theorem eventually_pow (ne : k ≠ 0) (θ) (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃H Z⦄, C.Near H (θ - δ) δ Z → C.Near (k * H) (k * (θ - ε)) ε (pow Z k) := by
  obtain ⟨l, small, q⟩ := (((((Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos p))).pow k).mul_const 2).eventually_lt_const
    (u := ε) (by simpa [ne])).and (eventually_ge_atTop 0)).exists
  filter_upwards [nhdsWithin_le_nhds <| (Continuous.tendsto (f := fun δ => (δ * exp (l * (θ - ε)) + exp (l * (θ - ε - (θ - δ)))) ^ k * 2)
    (by fun_prop) 0).eventually_le_const (u := ε) (by simpa using small)] with δ le H Z h using (h.pow q k _).mono le_rfl le_rfl le

theorem mult_mono : Monotone C.mult := fun _ _ l =>
  iInf_mono fun _ => iSup_mono fun _ => iSup₂_mono fun _ _ => biInf_mono fun _ h => h.mono le_rfl (by linarith) le_rfl

variable {C}

theorem exists_rel {r : ℝ≥0∞} (h : ⨆ t, C.least H θ t < r) (t) (p : 0 < ε) : ∃ g, C.Rel H (θ - ε) ε g ∧ M.G (M.Γ t) (M.ideal g) < r := by
  simpa only [iInf_lt_iff, exists_prop] using ((le_iSup₂ (f := fun ε (_ : ε > 0) => ⨅ (g) (_ : C.Rel H (θ - ε) ε g), M.G (M.Γ t) (M.ideal g)) ε p).trans
    (le_iSup (C.least H θ) t)).trans_lt h

theorem eventually_unit (h : M.Rules) (fin : C.mult 1 ≠ ∞) (lt : θ < 1) :
    ∃ H D, ∀ ε > 0, ∃ u ∈ M.sec D, IsUnit u ∧ C.Near H θ ε {u} := by
  obtain ⟨μ, -, l, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 fin.lt_top
  obtain ⟨H, l⟩ := iInf_lt_iff.1 l
  obtain ⟨ε, long, (p : 0 < ε)⟩ := ((C.eventually_long lt).and eventually_mem_nhdsWithin).exists
  obtain ⟨t, big, pos⟩ := (((((tendsto_pow_atTop M.dim).const_mul_atTop M.vol_pos).const_mul_atTop (half_pos p)).eventually_ge_atTop μ).and (eventually_gt_atTop 0)).exists
  obtain ⟨g, rel, l⟩ := exists_rel l t (half_pos p)
  obtain ⟨_, Z, f, z, sub, l⟩ := h.exists_row one_pos le_rfl (l.trans_le (ENNReal.ofReal_le_ofReal big))
  obtain ⟨τ, m, k, large⟩ := h.solve f z pos l
  obtain ⟨c, i, small, u⟩ := C.complete τ
  obtain ⟨D, le⟩ := C.tot_le 0
  have near : C.Near (max H 0) (1 - ε) (ε / 2 + ε / 2) {τ + c} := by
    refine ⟨_, (rel.mono le_sup_left (by linarith) le_rfl).union ⟨finite_singleton c, singleton_subset_iff.2 (C.tot.mono le_sup_right i), ?_⟩,
      singleton_subset_iff.2 (add_mem (Submodule.span_mono subset_union_left (span_le.2 sub k)) (subset_span (.inr rfl)))⟩
    exact C.of_norm _ i (by linarith)
  refine ⟨max H 0, max t D, fun δ q => ?_⟩
  obtain ⟨n, near, ne⟩ := ((long (near.mono le_rfl le_rfl (add_halves ε).le) δ q).and (eventually_ne_atTop 0)).exists
  obtain ⟨v, j, w⟩ := long_unit (M := M) (Z := {τ + c}) ⟨_, rfl, u⟩ n
  exact ⟨v, long_subset M.sec (singleton_subset_iff.2 (add_mem (M.sec.mono le_sup_left m) (M.sec.mono le_sup_right (le i)))) ne j, w, near.subset (by simpa)⟩

end Contacts

end FormsAsCovers.Summit.Diagonal.Layers.Room
