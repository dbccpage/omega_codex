import Gln.GaussianModel.AllRanks.Descent.StepCoordinates
import Gln.GaussianModel.AllRanks.ShtukaField.Invariant

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Descent Filter Topology
open Maass.Line (Problem sol count excess MarksOn Unmarked)

variable {k₀ k k' : Lin} [Tensor k₀] [Tensor k] [Complete k] [Tensor k'] [Complete k'] {G : HaarGroup} {P B Λ I : Type} [MulAction G P] [Points G P]

@[reducible] def solFormula [Fintype I] (b : B) (l : I → Λ) (X : I → k₀.Sub Unit) : Formula k₀ B Λ Unit :=
  ⟨⟨I, Unit, fun _ => (), fun _ => b, l⟩, (directSumSub₂ X).comap (.pull (fun _ => .inr ()) - .fst)⟩

theorem eval_solFormula [Fintype I] (b : B) (l : I → Λ) (X : I → k₀.Sub Unit) (j : SitedFieldEmbedding k₀ k) (T g) :
    (solFormula b l X).eval j T g = Finset.univ.inf fun i => perm (g ()) (T b (l i)) ⊔ j (X i) := by
  ext y
  simp only [Formula.eval, Hom.map_comap, map_directSumSub, mem_relImage, Lin.Sub.Rel, spread, mem_directSumSub₂, Lin.Sub.mem_comap, mem_finsetInf, Finset.mem_univ, true_imp_iff, Lin.Sub.mem_sup]
  refine ⟨fun ⟨x, a, b⟩ i => ⟨_, a i, _, b i, by ext; simp⟩, fun h => ?_⟩
  choose a ha c hc e using h
  exact ⟨(a · ()), ha, fun i => by simpa [← e i] using hc i⟩

@[reducible] def jetFormula [Fintype I] (b : B) (l : I → Λ) (X : I → k₀.Sub Unit) (c : Λ) : Formula k₀ B Λ Unit :=
  ⟨⟨Option I, Unit, fun _ => (), fun _ => b, (·.elim c l)⟩, (directSumSub₂ X).comap (.pull (fun _ => .inr ()) - .pull (fun _ => .inl none) - .pull fun i => .inl (some i))⟩

theorem eval_jetFormula [Fintype I] (b : B) (l : I → Λ) (X : I → k₀.Sub Unit) (c) (j : SitedFieldEmbedding k₀ k) (T g) :
    (jetFormula b l X c).eval j T g = (Finset.univ.inf fun i => perm (g ()) (T b (l i)) ⊔ j (X i)) ⊔ perm (g ()) (T b c) := by
  ext y
  simp only [Formula.eval, Hom.map_comap, map_directSumSub, mem_relImage, Lin.Sub.Rel, spread, mem_directSumSub₂, Lin.Sub.mem_comap, mem_finsetInf, Finset.mem_univ, true_imp_iff,
    Lin.Sub.mem_sup]
  refine ⟨fun ⟨x, a, b⟩ => ⟨y - fun _ => x none, fun i => ⟨_, a i, _, b i, by ext; simp⟩, _, a none, by simp⟩, ?_⟩
  rintro ⟨y, h, z, m, rfl⟩
  choose a ha c hc e using h
  exact ⟨(·.elim z a ()), (·.rec m ha), fun i => by simpa [← e i] using hc i⟩

@[reducible] def copies (e : Formula k₀ B Λ Unit) : ℕ → Formula k₀ B Λ Unit
  | 0 => .const ⊤
  | n + 1 => (copies e n).inf e

theorem gap_copies {e : Formula k₀ B Λ Unit} {j : SitedFieldEmbedding k₀ k} {T X} {r η : ℝ} (p : 0 ≤ r) (l : r ≤ 1)
    (h : ∀ S : Set Site, S.Countable → ∀ᶠ g in fresh e.Frames, ∃ Q, On Sᶜ Q ∧ rk Q = r ∧ dist (e.eval j T g) (Q ⊔ X) ≤ η) (n : ℕ) :
    (copies e n).gap j T X ≤ r ^ n + 2 * n * η := by
  suffices (copies e n).gap j T X + rk X - (copies e n).rank j T ≤ 2 * (n * η) ∧ (copies e n).gap j T X - rk X + (copies e n).rank j T ≤ 2 * (r ^ n + n * η) by linarith
  induction n with
  | zero =>
    obtain ⟨g, r⟩ := ((copies e 0).eventually_rank j T).exists
    rw [← r]; simp [dist_of_le le_top]; linarith [rk_nonneg X]
  | succ n ih =>
    rw [copies]; generalize copies e n = f at ih
    obtain ⟨g, ⟨a, b⟩, c⟩ := (((f.eventually_gap j T X).and (f.eventually_rank j T)).and
      (((f.inf e).eventually_gap j T X).and ((f.inf e).eventually_rank j T)).fresh_curry).exists
    obtain ⟨S, s, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on (f.eval j T g)))
    obtain ⟨g', ⟨c, d⟩, Q, o, rfl, near⟩ := (c.and (h S s)).exists
    rw [← a, ← b] at ih
    rw [← c, ← d, Formula.eval_inf]
    simp only [Sum.elim_inl, Sum.elim_inr]
    generalize f.eval j T g = Y at *
    generalize e.eval j T g' = Z at *
    have z : 0 ≤ η := dist_nonneg.trans near
    have h₁ : exc X (Y ⊓ Z) ≤ exc X Y + η := by grw [excess_inf_le₂, ← near, dist_comm, ← excess_le_dist₂]; gcongr; simp
    have h₂ : exc (Y ⊓ Z) X ≤ η + rk Q * exc Y X := by
      refine (excess_triangle₄ _ (X ⊔ (Y ⊔ X) ⊓ Q) _).trans (add_le_add ?_ ?_)
      · rw [sup_comm X, inf_sup_assoc_of_le _ le_sup_right]
        grw [excess_inf_inf, excess_eq_zero₂.2 le_sup_left, zero_add, excess_le_dist₂, near]
      have := rk_sup_inf_pow (On.indep_compl ((On _).sup y x) o) (On.indep_compl x o) le_sup_right
      rw [pow_unit] at this
      rw [excess_of_ge₂ le_sup_left, this, exc]; simp
    rw [dist_eq_two_mul_excess] at ih ⊢
    rw [excess_eq_rank_sub_rank_inf₂ Y, inf_comm Y X, excess_eq_rank_sub_rank_inf₂ (Y ⊓ Z), inf_comm _ X] at h₂
    simp only [excess_eq_rank_sub_rank_inf₂ X] at ih h₁ ⊢
    push_cast; rw [pow_succ]
    exact ⟨by linarith, by nlinarith [mul_nonneg n.cast_nonneg z]⟩

def IsModel (C : Curve k G P) (T : {w : ℝ // 0 < w} → Divisor G P → k.Sub Unit) : Prop := ∀ w, ∃ U ∈ C.frames, U.width = w.1 ∧ U.K 0 = ⊤ ∧ U.K = T w

variable {C : Curve k G P} {D : Curve k' G P} {T : {w : ℝ // 0 < w} → Divisor G P → k.Sub Unit} {T' : {w : ℝ // 0 < w} → Divisor G P → k'.Sub Unit}
  {j : SitedFieldEmbedding k₀ k} {j' : SitedFieldEmbedding k₀ k'}

omit [Complete k] in
theorem unit_of_top {U : Frame k G P} (p : 0 < U.width) (e : U.K 0 = ⊤) : U.unit = U.width⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [e, p.le] using (U.rk_K 0).symm)

variable [IsRich k] [IsRich k']

theorem IsModel.count_eq (h : IsModel C T) [Fintype I] (E : I → Divisor G P) (X : I → k₀.Sub Unit) (j : SitedFieldEmbedding k₀ k) (w : {w : ℝ // 0 < w}) :
    count C (.range fun i => (E i, j (X i))) w = w * (solFormula w E X).rank j T := by
  obtain ⟨U, m, e, top, K⟩ := h w
  obtain ⟨S, c, o⟩ := exists_on_family X
  obtain ⟨g, r, f⟩ := (((solFormula w E X).eventually_rank j T).and (eventually_isFresh (c.union U.countable))).exists
  have := Line.rk_sol (M := .range fun i => (E i, j (X i))) (C.move_mem m (g ()))
    (Line.marksOn_range.2 fun i => On.compl (j.on (o i)) ((f.disjoint ()).mono Set.subset_union_left (Set.image_mono Set.subset_union_right)).symm)
  simp only [Line.sol_range, Frame.move_K, top, Lax.map_top, top_inf_eq, Frame.move_unit, Frame.move_width, unit_of_top (e ▸ w.2) top, e] at this
  rw [← r, eval_solFormula, ← K, this, mul_inv_cancel_left₀ w.2.ne']

theorem IsModel.rescales (h : IsModel C T) (h' : IsModel D T') {t : {w : ℝ // 0 < w}} (s : SameCounts j T j' fun w E => T' (t * w) (t.1 • E)) :
    Rescales C j D j' t := fun M _ w => by
  obtain p | p := le_or_gt w 0
  · rw [Line.count_of_nonpos p, Line.count_of_nonpos (mul_nonpos_of_nonneg_of_nonpos t.2.le p), mul_zero]
  have := Fintype.ofFinite M
  simp only [scaled, Set.image_eq_range]
  refine (h'.count_eq (fun m : M => t.1 • m.1.1) (·.1.2) j' (t * ⟨w, p⟩)).trans (.trans ?_ (congrArg _ (h.count_eq (fun m : M => m.1.1) (·.1.2) j ⟨w, p⟩).symm))
  rw [← s.rank]; exact mul_assoc ..

theorem IsModel.rescales_one (h : IsModel C T) (h' : IsModel D T') (s : SameCounts j T j' T') : Rescales C j D j' 1 :=
  h.rescales h' (t := 1) (by simpa [show ∀ E : Divisor G P, (1 : ℝ) • E = E from fun E => by ext; simp])

theorem IsModel.exists_copies (h : IsModel C T) {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ w : {w : ℝ // 0 < w}, ∀ a ∈ Set.Ioc 0 w.1, ∃ n, ∀ [Fintype I] (m : Λ → Divisor G P)
    (l : I → Λ) (X : I → k₀.Sub Unit) (c Y), (m c).mass = a → gap C (.range fun i => (m (l i), j (X i))) w (m c) Y ≤ η * a →
      (copies (jetFormula w l X c) n).gap j (fun w l => T w (m l)) Y < ε := by
  obtain ⟨η, pη, hη⟩ : ∃ η > 0, (2 / ε + 1) * η = ε / 4 := ⟨ε / 4 / (2 / ε + 1), by positivity, by field_simp⟩
  refine ⟨η, pη, fun w a ⟨pos, le⟩ => ?_⟩
  obtain ⟨U, u, e, top, K⟩ := h w
  have unit := e ▸ unit_of_top (e ▸ w.2) top
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = U.unit * a := ⟨_, rfl⟩
  have pμ : 0 < μ := hμ ▸ mul_pos U.unit_pos pos
  have one : μ ≤ 1 := by rwa [hμ, unit, inv_mul_le_one₀ w.2]
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 2 / ε ≤ n * μ ∧ n * μ ≤ 2 / ε + 1 := ⟨⌈2 / ε / μ⌉₊, (div_le_iff₀ pμ).1 (Nat.le_ceil _),
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le pμ.le).trans (by rwa [add_mul, div_mul_cancel₀ _ pμ.ne', one_mul, add_le_add_iff_left])⟩
  refine ⟨n, fun m l X c Y mass near => (gap_copies (r := 1 - μ) (η := μ * η) (by linarith) (by linarith) (fun S s => ?_) n).trans_lt ?_⟩
  · obtain ⟨R, r, x, y⟩ := Site.exists_large ((eventually_all.2 fun i => eventually_on (X i)).and (eventually_on Y))
    filter_upwards [eventually_isFresh ((s.union r).union U.countable)] with g f
    have d : Disjoint (U.move (g ())).sites (S ∪ R) := ((f.disjoint ()).mono Set.subset_union_left (Set.image_mono Set.subset_union_right)).symm
    rw [Set.disjoint_union_right] at d
    have := dist_sol (M := .range fun i => (m (l i), j (X i))) (E := m c) (C.move_mem u (g ())) (Line.marksOn_range.2 fun i => On.compl (j.on (x i)) d.2)
      (On.compl y d.2) (by simpa [e, mass])
    simp only [mark_unit, Line.sol_range, Frame.move_K, top, Lax.map_top, inf_top_eq, top_inf_eq, Frame.move_width, Frame.move_unit, e] at this
    refine ⟨_, On.compl ((U.move (g ())).on_K (m c)) d.1.symm, by simp [U.rk_K, e, mass, le, hμ, mul_sub, unit, w.2.ne'], ?_⟩
    rw [eval_jetFormula, ← K, Frame.move_K, this, hμ]; nlinarith [U.unit_pos]
  have : (1 - μ) ^ n * (1 + n * μ) ≤ 1 := (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)).trans
    (mul_pow (1 - μ) _ n ▸ pow_le_one₀ (by nlinarith) (by nlinarith))
  rw [div_le_iff₀ p] at lo
  have : (1 - μ) ^ n < ε / 2 := lt_of_mul_lt_mul_right (a := 1 + n * μ) (by linarith) (by positivity)
  nlinarith

theorem IsModel.invariants_of_isValue (h : IsModel C T) {M : Problem k₀ G P} [Finite M] {y X} {w : ℝ} (p : 0 < w)
    (v : IsValue C (Prod.map id (j ·) '' M) w y X) : invariants j T X := fun ε e => by
  have := Fintype.ofFinite M
  obtain ⟨η, q, h⟩ := h.exists_copies (j := j) (I := M) (Λ := Divisor G P) e
  obtain ⟨α, near, mass⟩ := ((v η q).and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const p))).exists
  obtain ⟨n, h⟩ := h ⟨w, p⟩ _ mass
  rw [Set.image_eq_range] at near
  exact ⟨_, h id (·.1.1) (·.1.2) (α.about y) X (by simp) near⟩

theorem IsModel.exists_frobenius (h : IsModel C T) (s : ∀ t : {w : ℝ // 0 < w}, SameCounts j T j fun w E => T (t * w) (t.1 • E)) :
    ∃ φ : Frobenius (invariants j T).lin, ∀ n, Rescales C (invariants j T).incl C ((invariants j T).incl.comp (φ.pow n)) (φ.q ^ n) := by
  let t (n : ℤ) : {w : ℝ // 0 < w} := ⟨2 ^ n, by positivity⟩
  let σ n := (s (t n)).emb.toSitedFieldEmbedding.codRestrict (invariants j T) fun _ _ X =>
    invariants_relabel_le (t n * ·) (fun _ E => (t n).1 • E) ((s (t n)).emb_mem (SubField.incl_mem _ X))
  have e n {ι : Type} [Finite ι] (X : (invariants j T).lin.Sub ι) : (invariants j T).incl (σ n X) = (s (t n)).emb ((invariants j T).incl X) :=
    SitedFieldEmbedding.incl_codRestrict ..
  refine ⟨⟨σ, fun X => (invariants j T).incl.eq_iff.1 ?_, fun m n X => (invariants j T).incl.eq_iff.1 ?_, 2, one_lt_two⟩, fun n => ?_⟩
  · rw [e]
    exact (s _).emb_eq_of_le (SubField.incl_mem ..) fun f => le_of_eq (by congr 1 with w E : 2; congr 1 <;> ext <;> simp [t])
  · rw [e]
    refine (s _).emb_eq_of_le (SubField.incl_mem ..) fun f => le_of_eq ?_
    rw [← (s (t n)).gap_emb (SubField.incl_mem ..), ← e, ← f.gap_relabel j (t n * ·) (fun _ E => (t n).1 • E) T, ← (s (t m)).gap_emb (SubField.incl_mem ..),
      ← e, f.gap_relabel]
    congr 1 with w E : 2; congr 1 <;> ext <;> simp [t, zpow_add₀, mul_assoc, zpow_nonneg, show (0 : ℝ) ≤ 2 ^ m * 2 ^ n by positivity]
  rw [show (invariants j T).incl.comp (σ n) = (s (t n)).emb.toSitedFieldEmbedding from SitedFieldEmbedding.ext fun _ _ => e n]
  exact h.rescales h (s (t n)).over

end Grand.Descent
