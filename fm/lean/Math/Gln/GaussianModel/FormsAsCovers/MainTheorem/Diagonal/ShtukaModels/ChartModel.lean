import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section

namespace FormsAsCovers.Summit.Chart

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} [NeZero d] (A : Chart K F E d)
  {Q Q' : Val E → ℝ} {δ : ℚ}

def Sphere : Type := {G : Val E // A.H G = 1}

theorem vol_add_le (q : IsPolytope Q) (z : 0 ≤ δ) (l : δ ≤ 1) :
    Volume.vol A.numbers (Q + (δ : ℝ) • A.H) ≤ Volume.vol A.numbers Q + δ * Volume.vol A.numbers (Q + A.H) := by
  simp only [Volume.vol, ← mul_div_assoc, ← add_div, Chow.of_add q.toric A.polytope.toric, Chow.of_add q.toric (A.polytope.ratCast_smul z).toric]
  rw [Rat.cast_smul_eq_qsmul, Chow.of_smul A.polytope.toric]
  gcongr
  have pos (k) := Powers.num_pow_mul_pow_nonneg A.numbers q A.polytope (i := k) (j := d - k) (by have := NeZero.pos d; omega)
  simp only [add_pow, map_sum, ← nsmul_eq_mul', map_nsmul, smul_pow, mul_smul_comm, map_smul, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_range_succ_comm, Finset.sum_range_succ]
  refine add_le_add (by simp) (le_add_of_le_of_nonneg (Finset.sum_le_sum fun k m => ?_) (by have := pos d; positivity))
  gcongr; exacts [pos k, pow_le_of_le_one (by positivity) (mod_cast l) (by grind)]

theorem le_of_sphere (q : IsPolytope Q) (q' : IsPolytope Q') (h : ∀ G : A.Sphere, Q G.1 ≤ Q' G.1) : Q ≤ Q' := fun G => by
  obtain e | p := (A.variety.H_nonneg G).eq_or_lt'
  · have (φ : E) : G φ ≤ 0 := let ⟨c, _, l⟩ := A.absorbs φ; (l G).trans_eq (mul_eq_zero_of_right c e)
    rw [show G = 0 from AddMonoidHom.ext fun φ => (this φ).antisymm (by simpa using this (-φ)), q.toric.map_zero, q'.toric.map_zero]
  have z : 0 < (A.H G)⁻¹ := inv_pos.2 p
  exact le_of_mul_le_mul_left (by simpa only [q.map_smul z.le, q'.map_smul z.le] using h ⟨(A.H G)⁻¹ • G, by rw [A.polytope.map_smul z.le, inv_mul_cancel₀ p.ne']⟩) z

theorem exists_lipschitz (M : ℝ) : ∃ C : ℝ, ∀ {Q Q' : Val E → ℝ} {δ : ℚ}, IsPolytope Q → IsPolytope Q' → 0 ≤ δ → δ ≤ 1 → (∀ G : A.Sphere, Q G.1 ≤ M ∧ Q' G.1 ≤ Q G.1 + δ) →
    Volume.vol A.numbers Q' ≤ Volume.vol A.numbers Q + δ * C := by
  have h := A.polytope.ratCast_smul (⌈M + 1⌉₊.cast_nonneg)
  refine ⟨_, fun {Q Q' δ} q q' z l le => (Volume.vol_mono _ q' (q.add (A.polytope.ratCast_smul z)) (A.le_of_sphere q' (q.add (A.polytope.ratCast_smul z))
    fun G => by simp [G.2, le])).trans ((A.vol_add_le q z l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Volume.vol_mono _ (q.add A.polytope) h
      (A.le_of_sphere (q.add A.polytope) h fun G => ?_)) (by positivity))))⟩
  simpa [G.2] using (add_le_add_left (le G).1 1).trans (Nat.le_ceil _)

def IsLimit (u : A.Sphere → ℝ) : Prop := ∀ ε > 0, ∃ Q, IsPolytope Q ∧ ∀ G, |Q G.1 - u G| ≤ ε

variable {A} {u v : A.Sphere → ℝ}

theorem isLimit (q : IsPolytope Q) : A.IsLimit (Q ·.1) := fun _ z => ⟨Q, q, by simp [z.le]⟩

theorem IsLimit.add (a : A.IsLimit u) (b : A.IsLimit v) : A.IsLimit (u + v) := fun _ z => let ⟨_, p, a⟩ := a _ (half_pos z); let ⟨_, q, b⟩ := b _ (half_pos z)
  ⟨_, p.add q, fun G => by grw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, abs_add_le, a, b, add_halves]⟩

theorem IsLimit.bounded (a : A.IsLimit u) : ∃ M, ∀ G, |u G| ≤ M := by
  obtain ⟨_, ⟨s, ne, rfl⟩, near⟩ := a 1 one_pos
  choose c z l using A.absorbs
  refine ⟨∑ φ ∈ s, (c φ + c (-φ)) + 1, fun G => ?_⟩
  obtain ⟨φ, m, e⟩ := s.exists_mem_eq_sup' ne G.1
  have := And.intro (near G) (And.intro (l φ G.1) (l (-φ) G.1))
  simp only [e, G.2, map_neg, abs_le] at this ⊢
  constructor <;> linarith [s.single_le_sum (fun φ _ => (add_pos (z φ) (z (-φ))).le) m, z φ, z (-φ)]

theorem IsLimit.lim (h : ∀ ε > 0, ∃ v, A.IsLimit v ∧ ∀ G, |u G - v G| ≤ ε * 1) : A.IsLimit u := fun _ z => let ⟨v, k, a⟩ := h _ (half_pos z)
  (k _ (half_pos z)).imp fun _ => .imp_right fun b G => by grw [abs_sub_le _ (v G), b, abs_sub_comm, a, mul_one, add_halves]

theorem IsLimit.smul {c : ℝ} (z : 0 ≤ c) (a : A.IsLimit u) : A.IsLimit (c • u) := .lim fun ε p => by
  obtain ⟨M, le⟩ := a.bounded
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p M
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right c η0)
  have r0 := z.trans_lt lo
  refine ⟨(r : ℝ) • u, fun ε p => let ⟨_, q, l⟩ := a _ (div_pos p r0); ⟨_, q.ratCast_smul (Rat.cast_nonneg.1 r0.le), fun G => ?_⟩, fun G => ?_⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← sub_mul, abs_mul]
  · grw [l, abs_of_pos r0, mul_div_cancel₀ _ r0.ne']
  grw [show |c - r| ≤ η from abs_le.2 ⟨by linarith, by linarith⟩, le]; linarith

instance : Divisors A.Sphere where
  majorant _ := 1
  units := .span ℝ (.range fun φ G => G.1 φ)
  cone := {u | A.IsLimit u}
  nonempty := by_contra fun no => A.variety.vol_pos.not_ge <| (A.vol_eq A.polytope).trans_le <|
    (Volume.vol_mono _ A.polytope .zero (A.le_of_sphere A.polytope .zero fun G => (no ⟨G⟩).elim)).trans (by simp [Volume.vol, NeZero.ne d])
  majorant_pos _ := one_pos
  majorant_mem _ z := ⟨_, A.polytope, fun G => by simp [G.2, z.le]⟩
  unit_mem m := Submodule.closure_induction (p := fun u _ => A.IsLimit u) (isLimit .zero) (fun _ _ _ _ => .add) (fun c => Set.forall_mem_range.2 fun φ => (le_total 0 c).elim
    (.smul · (isLimit (isPolytope_unit φ))) fun z => by simpa [Pi.smul_def, Pi.neg_def] using (isLimit (A := A) (isPolytope_unit (-φ))).smul (neg_nonneg.2 z)) m
  exists_le m := by simpa using IsLimit.bounded m
  add_mem := IsLimit.add
  smul_mem := IsLimit.smul
  sup_mem a b _ z := let ⟨_, p, a⟩ := a _ z; let ⟨_, q, b⟩ := b _ z; ⟨_, p.sup q, fun G => (abs_max_sub_max_le_max ..).trans (max_le (a G) (b G))⟩
  limit_mem := IsLimit.lim

theorem IsLimit.exists_vol (a : A.IsLimit u) : ∃ r, ∀ ε > 0, ∃ η > 0, ∀ Q, IsPolytope Q → (∀ G, |Q G.1 - u G| ≤ η) → |Volume.vol A.numbers Q - r| ≤ ε := by
  obtain ⟨M, le⟩ := a.bounded
  obtain ⟨C, lip⟩ := A.exists_lipschitz (M + 1)
  have near (ε) (p : 0 < ε) : ∃ η > 0, ∀ {Q Q'}, IsPolytope Q → IsPolytope Q' → (∀ G, |Q G.1 - u G| ≤ η) → (∀ G, |Q' G.1 - u G| ≤ η) →
      Volume.vol A.numbers Q' - Volume.vol A.numbers Q < ε := by
    obtain ⟨δ, z, l⟩ := exists_pos_rat_lt (lt_min one_pos (div_pos p (show 0 < |C| + 1 by positivity)))
    rw [lt_min_iff, lt_div_iff₀ (by positivity)] at l
    have : (0 : ℝ) < δ := mod_cast z
    refine ⟨δ / 2, by positivity, fun q q' x y => sub_left_lt_of_lt_add ((lip q q' z.le (mod_cast l.1.le) fun G => ?_).trans_lt (by nlinarith [le_abs_self C]))⟩
    constructor <;> linarith [abs_le.1 (x G), abs_le.1 (y G), abs_le.1 (le G)]
  choose Q q h using fun n : ℕ => a _ (Nat.one_div_pos_of_nat (n := n))
  have late {η} (p : 0 < η) : ∀ᶠ n in atTop, ∀ G, |Q n G.1 - u G| ≤ η := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n l G => (h n G).trans l
  obtain ⟨r, lim⟩ := cauchySeq_tendsto_of_complete (u := (Volume.vol A.numbers <| Q ·)) <| Metric.cauchySeq_iff.2 fun ε p => let ⟨_, z, near⟩ := near ε p
    (eventually_atTop.1 (late z)).imp fun _ h m a n b => abs_sub_lt_iff.2 ⟨near (q n) (q m) (h n b) (h m a), near (q m) (q n) (h m a) (h n b)⟩
  exact ⟨r, fun ε p => let ⟨η, z, near⟩ := near ε p; ⟨η, z, fun _ p a => le_of_tendsto (lim.const_sub _).abs
    ((late z).mono fun n b => (abs_sub_lt_iff.2 ⟨near (q n) p b a, near p (q n) a b⟩).le)⟩⟩

variable (A) in
theorem exists_limitVol : ∃ r : (A.Sphere → ℝ) → ℝ, (∀ {Q}, IsPolytope Q → A.variety.vol Q = r (Q ·.1)) ∧
    ∀ {u}, A.IsLimit u → ∀ ε > 0, ∃ η > 0, ∀ v, A.IsLimit v → (∀ G, |v G - u G| ≤ η * 1) → |r v - r u| ≤ ε := by
  choose! r h using fun u => IsLimit.exists_vol (A := A) (u := u)
  refine ⟨r, fun q => (A.vol_eq q).trans (eq_of_forall_dist_le fun ε p => let ⟨_, z, h⟩ := h _ (isLimit q) ε p; h _ q (by simp [z.le])), fun {u} a ε p => ?_⟩
  obtain ⟨η, z, one⟩ := h u a _ (half_pos p)
  refine ⟨_, half_pos z, fun v b l => ?_⟩
  obtain ⟨θ, o, two⟩ := h v b _ (half_pos p)
  obtain ⟨Q, q, near⟩ := b _ (lt_min o (half_pos z))
  grw [abs_sub_le _ (Volume.vol A.numbers Q), abs_sub_comm, two Q q (near · |>.trans (min_le_left ..)),
    one Q q fun G => by grw [abs_sub_le _ (v G), near, l, min_le_right, mul_one, add_halves], add_halves]

variable (A) in
abbrev alone : Model A.Sphere d where
  k := K
  F := F
  E _ := E
  chart _ := A
  val _ G := G.1
  unit _ φ := Submodule.subset_span ⟨φ, rfl⟩
  mono _ := ⟨.id E, ⟨fun _ => rfl, by simpa using A.axioms.narrow⟩, fun _ => rfl⟩
  weak _ := 1
  le_weak _ := le_rfl
  dense c ε z := ⟨0, by simpa using c ε z⟩
  vol := A.exists_limitVol.choose
  vol_eq := A.exists_limitVol.choose_spec.1
  vol_near := A.exists_limitVol.choose_spec.2

end FormsAsCovers.Summit.Chart
