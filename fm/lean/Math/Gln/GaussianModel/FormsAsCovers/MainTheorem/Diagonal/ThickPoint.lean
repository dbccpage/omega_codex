import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.GenericFiniteRank

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Pairing

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {S : Pairing X} {C : S.Contacts} {D : P → ℝ} {t₀ ε δ : ℝ} {q : S.Rule}

theorem convex_majorant (n : ℕ) : IsConvex ((n : ℝ) • (majorant : P → ℝ)) := Divisors.smul_mem n.cast_nonneg Divisors.majorant_mem

theorem majorant_mono : Monotone fun n : ℕ => (n : ℝ) • (majorant : P → ℝ) := fun _ _ l => smul_le_smul_of_nonneg_right (mod_cast l) (majorant_pos · |>.le)

theorem eventually_le_majorant (c : IsConvex D) : ∀ᶠ n : ℕ in atTop, D ≤ (n : ℝ) • majorant := let ⟨M, k⟩ := Divisors.exists_le c
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop M).mono fun _ l p => (le_of_abs_le (k p)).trans (mul_le_mul_of_nonneg_right l (majorant_pos p).le)

theorem IsFree.ne_top (free : S.IsFree) (c : IsConvex D) (W) : Rk (S.gen D) W ≠ ∞ := ne_top_of_le_ne_top (free.finite c) (Rk.anti_right bot_le)

theorem Rule.exists_bottom (p : S.Rule) {W : Submodule S.Φᵐᵒᵖ S.U} {r} (fin : Rk W ⊥ ≠ ∞) (h : Rk W p.ker < r) :
    ∃ D, IsConvex D ∧ p.den.1 ∈ S.poly D D ∧ p.B ⊆ S.poly D D ∧ Rk (W.map (S.act p.den)) (S.image p.B (S.gen D)) < r := by
  let V (n : ℕ) := S.image p.B (S.gen ((n : ℝ) • majorant))
  have mono : Monotone V := fun _ _ l => image_mono le_rfl (gen_mono (majorant_mono l))
  have null : Rk (S.ideal p.B) (⨆ n, V n) = 0 := Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun m => (Rk.map_left ..).trans <| Rk_all.2 fun D c =>
    let ⟨n, l⟩ := (eventually_le_majorant c).exists; Rk.eq_zero fun u a => Submodule.mem_iSup_of_mem (p := V) n (le_image m ⟨u, gen_mono l a, rfl⟩)
  rw [← Rk.map_eq (injective_act p.den), p.map_ker] at h
  replace h := ((Rk.triangle ..).trans (add_le_of_nonpos_right null.le)).trans_lt h
  rw [Rk.iSup_right (i := 0) mono.directed_le (ne_top_of_le_ne_top fin ((Rk.map_left ..).trans_le (Rk.anti_right bot_le))), iInf_lt_iff] at h
  obtain ⟨⟨k, h⟩, D, c, a, b, sub⟩ := And.intro h p.deg
  obtain ⟨n, l, m⟩ := ((eventually_le_majorant c).and (eventually_ge_atTop k)).exists
  exact ⟨_, convex_majorant n, poly_mono l l (AddSubmonoid.subset_closure ⟨_, a, _, b, rfl⟩), sub.trans (poly_mono l l), (Rk.anti_right (mono m)).trans_lt h⟩

structure Contacts.State (_ : S.Contacts) where
  T : Set Site
  p : S.Rule
  δ : ℝ
  countable : T.Countable
  subset : T ⊆ .range odd
  on : p.RuleLiesOnSites T
  pos : 0 < δ

namespace Contacts.State
variable (s : C.State)

def Keeps (D : P → ℝ) (μ : ℝ≥0∞) (η : ℝ) : Prop := ∀ ⦃q : S.Rule⦄, q.RuleLiesOnSites s.Tᶜ → C.Slight (η + s.δ) q.B → μ ≤ Rk (S.gen D) (q * s.p).ker

def Spends (ζ : ℝ) : Prop := C.Slight (ζ - s.δ) s.p.B

instance : Preorder C.State where
  le s t := (s.T ⊆ t.T ∧ s.Spends ≤ t.Spends) ∧ s.p.ker ≤ t.p.ker ∧ ∀ ⦃D μ η⦄, s.Keeps D μ η → t.Keeps D μ η
  le_refl _ := ⟨⟨le_rfl, le_rfl⟩, le_rfl, fun _ _ _ => id⟩
  le_trans _ _ _ a b := ⟨⟨a.1.1.trans b.1.1, a.1.2.trans b.1.2⟩, a.2.1.trans b.2.1, fun _ _ _ h => b.2.2 (a.2.2 h)⟩

variable {s} in
theorem Keeps.le {μ η} (h : s.Keeps D μ η) (z : 0 ≤ η) : μ ≤ Rk (S.gen D) s.p.ker := one_mul s.p ▸ h .one (C.mono (add_nonneg z s.pos.le) le_rfl C.empty)

variable {s} in
theorem Keeps.mono {μ η ν} (h : s.Keeps D μ η) (l : ν ≤ η) : s.Keeps D μ ν := fun _ o k => h o (C.mono (by gcongr) le_rfl k)

variable (free : S.IsFree)
include free

theorem exists_mul (o : q.RuleLiesOnSites (.range odd \ s.T)) (h : C.Slight ε q.B) (pos : 0 < δ) (l : δ + ε ≤ s.δ) : ∃ t ≥ s, t.p = q * s.p ∧ t.δ = δ ∧ q.RuleLiesOnSites t.T := by
  obtain ⟨U, c, u⟩ := q.exists_on
  have k : q.RuleLiesOnSites (s.T ∪ U ∩ .range odd) := (u.inter o).mono (by grind)
  refine ⟨⟨_, q * s.p, δ, s.countable.union (c.mono Set.inter_subset_left), by simp [s.subset], k.mul (s.on.mono (by simp)), pos⟩,
    ⟨⟨by simp, fun ζ k => C.mono (by dsimp; linarith) le_rfl (C.union h k)⟩, Rule.le_ker_mul free o (s.on.mono (by grind)), fun D μ η keeps r a b => ?_⟩, rfl, rfl, k⟩
  exact mul_assoc r q _ ▸ keeps ((a.mono (by simp)).mul (o.mono (by grind))) (C.mono (by dsimp; linarith) le_rfl (C.union b h))

theorem exists_least (c : IsConvex D) {θ : ℝ≥0∞} (pos : θ ≠ 0) : ∃ t ≥ s, ∃ η > 0, ∃ μ, t.Keeps D μ η ∧ Rk (S.gen D) t.p.ker < μ + θ := by
  let f (q : {q : S.Rule // q.RuleLiesOnSites (.range odd \ s.T) ∧ ∃ ε < s.δ, C.Slight ε q.B}) := Rk (S.gen D) (q.1 * s.p).ker
  obtain ⟨⟨q, o, ε, l, h⟩, near⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (ne_top_of_le_ne_top (free.ne_top c _) (iInf_le f ⟨1, .one, 0, s.pos, C.empty⟩)) pos)
  have z : 0 < (s.δ - ε) / 3 := by linarith
  obtain ⟨t, le, e, rest, on⟩ := s.exists_mul free o h z (by linarith)
  refine ⟨t, le, _, z, iInf f, fun r a b => ?_, by rwa [e]⟩
  obtain ⟨U, c, u⟩ := r.exists_on
  obtain ⟨γ, fix, into⟩ := Near.Diagonal.exists_into t.countable c t.subset (Rule.infinite_odd t.countable)
  rw [← Rule.Rk_copy free γ, Rule.copy_mul t.on fix, e, ← mul_assoc]
  refine iInf_le f ⟨_, .mul (((a.inter u).copy γ).mono ?_) o, _, by linarith, C.union (C.copy γ b) h⟩
  exact Set.image_subset_iff.2 fun x m => ⟨into ⟨x, m.2, rfl⟩, fun n => m.1 (γ.injective (fix _ (le.1.1 n)) ▸ le.1.1 n)⟩

theorem exists_point (halves : C.Halves t₀) : ∃ J : C.Point t₀, s.p.rel ⊆ J.N ∧ ∀ μ, s.Keeps (t₀ • X.first) μ 0 → μ ≤ Rk S.all (S.ideal J.N) := by
  have c := convex_first X halves.pos.le
  have next (n : ℕ) (s : C.State) : ∃ t ≥ s, Rk (S.gen ((n : ℝ) • majorant)) t.p.ker ≤ Rk (S.gen (t₀ • X.first)) s.p.ker ∧
      ∃ η > 0, ∃ μ, t.Keeps (t₀ • X.first) μ η ∧ Rk (S.gen (t₀ • X.first)) t.p.ker < μ + (n : ℝ≥0∞)⁻¹ := by
    obtain ⟨q, o, h, rank⟩ := halves.exists_lowers free n s.countable (half_pos s.pos)
    obtain ⟨t, l, e, -⟩ := s.exists_mul free o h (half_pos s.pos) (add_halves _).le
    exact (t.exists_least free c (by simp)).imp fun _ k => ⟨l.trans k.1, (Rk.anti_right (e ▸ k.1.2.1)).trans (rank _ s.on), k.2⟩
  choose next le rank least using next
  let t (n : ℕ) : C.State := n.rec s next
  have mono : Monotone t := monotone_nat_of_le_succ fun n => le n _
  have kers : Monotone (t · |>.p.ker) := fun _ _ l => (mono l).2.1
  have inf := Rk.iSup_right (i := 0) kers.directed_le (free.ne_top c _)
  have spans : Rk S.all (S.gen (t₀ • X.first) ⊔ ⨆ n, (t n).p.ker) = 0 := Rk_all.2 fun D e => by
    refine nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (free.ne_top c _)).1 ((Rk.sup_left ..).ge.trans ?_))
    rw [add_zero, inf]
    refine le_iInf fun m => ?_
    obtain ⟨n, a, b, l⟩ := ((eventually_le_majorant c).and ((eventually_le_majorant e).and (eventually_ge_atTop m))).exists
    exact (Rk.mono (sup_le (gen_mono a) (gen_mono b)) (le_iSup (t · |>.p.ker) (n + 1))).trans ((rank n _).trans (Rk.anti_right (kers l)))
  refine ⟨⟨⋃ n, (t n).T, ⋃ n, (t n).p.rel, Set.countable_iUnion (t · |>.countable), Set.iUnion_subset (t · |>.subset),
    Set.iUnion_subset fun n f m => ((t n).on.rel f m).mono (Set.subset_iUnion (t · |>.T) n), by rwa [ideal_iUnion], fun {ε} pos => ?_⟩,
    Set.subset_iUnion (t · |>.p.rel) 0, fun μ k => ?_⟩ <;> rw [ideal_iUnion]
  swap; · exact le_trans (inf ▸ le_iInf fun n => ((mono n.zero_le).2.2 k).le le_rfl) (Rk.mono_left (gen_le_all c))
  obtain ⟨n, small⟩ := ENNReal.exists_inv_nat_lt (ENNReal.ofReal_pos.2 pos).ne'
  obtain ⟨η, z, μ, keeps, near⟩ := least n (t n)
  refine ⟨η, z, fun q o h => ?_⟩
  grw [Rk.triangle S.all (S.gen (t₀ • X.first) ⊔ ⨆ n, (t n).p.ker), spans, zero_add, Rk.sup_self, inf, iInf_le _ (n + 1), ← gen_le_all c, sup_iSup]
  refine near.le.trans (add_le_add ?_ small.le)
  rw [Rk.iSup_right (i := 0) (Y := fun n => S.ideal q.B ⊔ (t n).p.ker) (monotone_const.sup kers).directed_le
    ((Rk.map_left (S.act q.den) ..).trans_ne (free.ne_top c _))]
  refine le_iInf fun m => le_trans ?_ (Rk.anti_right (sup_le_sup_left (kers (le_max_left m (n + 1))) _))
  have sub := Set.subset_iUnion (t · |>.T) (max m (n + 1))
  exact ((mono (le_max_right m (n + 1))).2.2 keeps (o.mono (compl_le_compl sub)) (C.mono (le_add_of_nonneg_right (t _).pos.le) le_rfl h)).trans
    (Rule.Rk_mul_le free o ((t (max m (n + 1))).on.mono (by rwa [compl_compl])) _)

end Contacts.State

theorem Contacts.exists_keeps (free : S.IsFree) (h : C.EventuallyExchanges X.first 4⁻¹) (far : C.EventuallyExchanges majorant 1) : ∃ t₀, C.Halves t₀ ∧ ∃ μ₀ > 0, ∀ ε > 0, ∀ ζ > 0,
    ∃ μ ≥ μ₀, ∃ ν > 0, ∃ (p : S.Rule) (δ : _), C.Slight δ p.B ∧ Rk (S.gen (t₀ • X.first)) p.ker < .ofReal ((1 + ε) * μ) ∧
      ∃ η > δ, ∀ q : S.Rule, q.RuleLiesOnSites (.range odd) → C.Slight η q.B → ∃ s : C.State, s.p = q ∧ s.Spends ζ ∧ s.Keeps (t₀ • X.first) (.ofReal μ) ν := by
  obtain ⟨μ₀, pμ, t, thick⟩ := C.thick
  obtain ⟨t₀, trades, l, z⟩ := ((eventually_forall_ge_atTop.2 h).and ((eventually_ge_atTop t).and (eventually_gt_atTop 0))).exists
  refine ⟨t₀, ⟨z, trades, far⟩, μ₀, pμ, fun ε pos ζ pζ => ?_⟩
  obtain ⟨c, pc, small⟩ := exists_between (lt_min pμ pζ)
  rw [lt_min_iff] at small
  let A := {p : S.Rule // ∃ δ < c, C.Slight δ p.B}
  have : Nonempty A := ⟨1, 0, pc, C.empty⟩
  have fin := free.ne_top (convex_first X z.le)
  let f (p : A) := (Rk (S.gen (t₀ • X.first)) p.1.ker).toReal
  have low (p : A) : μ₀ ≤ f p := let ⟨_, a, b⟩ := p.2
    (ENNReal.ofReal_le_iff_le_toReal (fin _)).1 ((thick _ (C.mono (a.trans small.1).le le_rfl b)).trans (Rk.mono_left (gen_mono (first_mono X l))))
  have big := pμ.trans_le (le_ciInf low)
  obtain ⟨⟨p, δ, a, b⟩, k⟩ := exists_lt_of_ciInf_lt (lt_mul_of_one_lt_left big (lt_add_of_pos_right 1 pos))
  obtain ⟨η, x, y⟩ := exists_between a
  obtain ⟨θ, y, lt⟩ := exists_between (max_lt y pc)
  rw [max_lt_iff] at y
  refine ⟨_, le_ciInf low, _, half_pos (sub_pos.2 lt), p, δ, b, (ENNReal.lt_ofReal_iff_toReal_lt (fin _)).2 k, η, x, fun q o h => ?_⟩
  obtain ⟨s, le, e, -⟩ := State.exists_mul (C := C) ⟨∅, 1, θ, by simp, by simp, .one, y.2⟩ free (by simpa) h (sub_pos.2 y.1) (by simp)
  exact ⟨s, e.trans (mul_one q), le.1.2 ζ (C.mono (sub_nonneg.2 (lt.trans small.2).le) le_rfl C.empty),
    le.2.2 fun r _ h => (mul_one r).symm ▸ ENNReal.ofReal_le_of_le_toReal (ciInf_le ⟨μ₀, Set.forall_mem_range.2 low⟩ ⟨r, _, by dsimp; linarith, h⟩)⟩

namespace Contacts.Point
variable (J : C.Point t₀) (free : S.IsFree)

theorem rank_le : Rk S.all (S.ideal J.N) ≤ Rk (S.gen (t₀ • X.first)) (S.ideal J.N) := by
  grw [Rk.triangle _ (S.gen (t₀ • X.first) ⊔ S.ideal J.N), J.spans, zero_add, Rk.sup_self]

include free

theorem finite : Rk S.all (S.ideal J.N) ≠ ∞ :=
  ne_top_of_le_ne_top (free.ne_top (convex_first X (abs_nonneg t₀)) _) (J.rank_le.trans (Rk.mono_left (gen_mono (first_mono X (le_abs_self _)))))

theorem map_le {f} (m : f ∈ S.ring) (l : Lies J.Tᶜ f) : (S.ideal J.N).map (S.act f) ≤ S.ideal J.N := map_ideal m fun a h => (commute_of_lies (J.lies a h) l).symm

theorem exists_ker_le (pos : 0 < ε) : ∃ δ > 0, ∀ p : S.Rule, p.RuleLiesOnSites J.Tᶜ → C.Slight δ p.B →
    Rk (S.all ⊓ (S.ideal p.B ⊔ S.ideal J.N).comap (S.act p.den)) (S.ideal J.N) ≤ .ofReal ε := by
  refine (J.modulus pos).imp fun δ h => ⟨h.1, fun p o s => ?_⟩
  have e := Rk.map_add_comap (S.act p.den) (Y' := S.ideal p.B ⊔ _) (Submodule.map_le_iff_le_comap.1 (le_sup_of_le_right (J.map_le free (free.den_mem p) o.den))) S.all
  exact (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.1 (e ▸ J.finite free)).1).1 (e.trans_le (h.2 p o s))

theorem ideal_le {g : Set S.E} (m : ∀ f ∈ g, f ∈ S.ring ∧ Lies J.Tᶜ f) : Rk (S.ideal g) (S.image g (S.gen (t₀ • X.first)) ⊔ S.ideal J.N) = 0 :=
  Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun a => nonpos_iff_eq_zero.1 <| (Rk.anti_right ((Submodule.map_sup ..).trans_le
    (sup_le_sup (le_image a) (J.map_le free (m f a).1 (m f a).2)))).trans ((Rk.map_le (S.act f) ..).trans J.spans.le)

end Contacts.Point

end FormsAsCovers.Summit.Diagonal.Pairing
