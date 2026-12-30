import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.PolynomialRatio

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Grand FormsAsCovers.Powers FormsAsCovers.Powers.Bands

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {D E : Triple L' Z} {s t δ ε : ℝ} {X Y : Copy L' L → InvertibleMatrixClass (CoverField.of N).Sq} {e : Eqn R.curve}

local notation "𝔽" => CoverField.of N

theorem _root_.FormsAsCovers.Powers.Bands.Eqn.formula_first (e : Eqn R.curve) (y) : e.formula.first y = e.slice 1 1 y := by simp only [Eqn.slice, R.curve.tr_one]; rfl

theorem _root_.FormsAsCovers.Powers.Bands.Eqn.formula_second (e : Eqn R.curve) (y : R.curve.Point) : e.formula.second y = e.swap.slice 1 1 y := by
  simp only [Eqn.formula, Formula.eval, y.map_const e.const.2, y.map_const e.const.1, Eqn.slice, R.curve.tr_one]
  rw [sup_comm]; rfl

theorem _root_.FormsAsCovers.Powers.Bands.Eqn.copy_formula (e : Eqn R.curve) (p) : e.formula.copy p = e.copy 1 1 p := by simp only [Eqn.copy, R.curve.tr_one]; rfl

theorem _root_.FormsAsCovers.Powers.Bands.Eqn.formula_copy (e : Eqn R.curve) : ∀ᶠ p in R.ext.copies, e.formula.copy p = e.copy 1 1 p := .of_forall e.copy_formula

theorem _root_.FormsAsCovers.Powers.Bands.Eqn.IsFor.has {θ} (h : e.IsFor θ ε) : e.formula.Has (θ, 0, 0) ε := by
  filter_upwards [h.1 1 1, h.2 1 1] with y a b
  simpa only [e.formula_first, e.formula_second, Triple.slice, Triple.flip, add_zero, carry_one, Flow.exp_one, one_mul] using And.intro a.1 (And.intro a.2 b.2)

namespace Eqns

variable (R) in
def Shows (X : Copy L' L → InvertibleMatrixClass (𝔽).Sq) (D : Triple L' Z) (ε : ℝ) : Prop := ∃ A B s, Tied R A B s ∧
  (∀ᶠ y : R.curve.Point in R.curve.generic, HasDiv (D.slice y) (A y) ε) ∧ ∀ᶠ p in R.ext.copies, ∃ a, matrixClass a = X p ∧ dist (B p) a.1.graph ≤ ε

theorem Shows.mono (h : Shows R X D δ) (l : δ ≤ ε) : Shows R X D ε :=
  let ⟨A, B, s, t, a, b⟩ := h; ⟨A, B, s, t, a.mono fun _ h => h.mono l, b.mono fun _ h => h.imp fun _ h => ⟨h.1, h.2.trans l⟩⟩

theorem Shows.inv (h : Shows R X D δ) : Shows R (fun p => (X p)⁻¹) (-D) δ := by
  obtain ⟨A, B, s, t, a, b⟩ := h
  exact ⟨_, _, s, t.relSymm, a.mono fun y h => (Triple.linear_slice y).map_neg D ▸ h.relSymm,
    b.mono fun p ⟨a, e, l⟩ => ⟨a⁻¹, by simp [e], Auto.graph_inv a ▸ (dist_comap_le ..).trans l⟩⟩

theorem Shows.mul (h : Shows R X D δ) (k : Shows R Y E ε) : Shows R (fun p => X p * Y p) (D + E) (δ + ε) := by
  obtain ⟨A, B, s, t, a, b⟩ := h
  obtain ⟨A', B', s', t', a', b'⟩ := k
  obtain ⟨S, c, -, o⟩ := t.exists_on
  obtain ⟨T, c', -, o'⟩ := t'.exists_on
  obtain ⟨g, -, d⟩ := GaussianFoundations.exists_copy Set.countable_empty c' c (by simp)
  refine ⟨_, _, _, t.relComp (t'.perm g), ?_, ?_⟩
  · filter_upwards [a, a'] with y u v using (Triple.linear_slice y).map_add D E ▸ u.relComp (v.perm g)
  filter_upwards [b, b', o, o'] with p ⟨u, e, l⟩ ⟨v, e', l'⟩ o o'
  obtain ⟨i, fix, off⟩ := exists_perm_off (c'.image g) (On.mono o d.subset_compl_right) u.1.graph
  obtain ⟨U, sub, cU, oU⟩ := On.exists_countable off
  obtain ⟨j, fix', off'⟩ := exists_perm_off cU (On.mono (On.image o' g) (Set.subset_compl_comm.1 sub)) (perm g v.1.graph)
  refine ⟨Auto.copy i u * Auto.copy j (Auto.copy g v), ?_, ?_⟩
  · rw [matrixClass_mul_of_indep (by simp only [Auto.graph_copy]; exact ⟨U, oU, off'⟩)]; simp [e, e']
  · rw [Auto.graph_mul, ← fix, ← fix']
    exact (dist_relComp ..).trans (add_le_add (by rwa [Auto.graph_copy, Emb.dist_eq]) (by rwa [Auto.graph_copy, Auto.graph_copy, Emb.dist_eq, Emb.dist_eq]))

variable (R) in
def ShowsBoth (X : Copy L' L → InvertibleMatrixClass (𝔽).Sq) (D : Triple L' Z) (ε : ℝ) : Prop := Shows R X D ε ∧ Shows R (fun p => InvertibleMatrixClass.emb (𝔽).swap (X p)) D.flip ε

theorem ShowsBoth.mono (h : ShowsBoth R X D δ) (l : δ ≤ ε) : ShowsBoth R X D ε := ⟨h.1.mono l, h.2.mono l⟩

theorem ShowsBoth.mul (h : ShowsBoth R X D δ) (k : ShowsBoth R Y E ε) : ShowsBoth R (fun p => X p * Y p) (D + E) (δ + ε) :=
  ⟨h.1.mul k.1, by simpa only [map_mul, Triple.linear_flip.map_add] using h.2.mul k.2⟩

theorem sizes_of_swap {X : InvertibleMatrixClass (𝔽).Sq} (a : (𝔽).height₁.matrixSizes X s δ) (h : (𝔽).height₁.matrixSizes (InvertibleMatrixClass.emb (𝔽).swap X) s δ) : ∀ h ∈ (𝔽).sqSizes, h.matrixSizes X s δ := by
  obtain ⟨x, rfl⟩ := X.exists_rep
  rw [InvertibleMatrixClass.emb_matrixClass, Maass.Height.matrixSizes_matrixClass_iff, Auto.graph_hom] at h
  exact (𝔽).forall_sqSizes.2 ⟨a, (Maass.Height.matrixSizes_matrixClass_iff _).2 h⟩

theorem Shows.div (h : Shows R X D δ) (k : Shows R Y D δ) : Stands R (fun p => X p / Y p) 0 (δ + δ) := by
  simpa [Shows, Stands, Triple.slice, div_eq_mul_inv] using h.mul k.inv

theorem eventually_agree (rich : (consts R.curve).Rich) {J : Type*} [Countable J] (X Y : J → Copy L' L → InvertibleMatrixClass (𝔽).Sq) : ∀ᶠ p in R.ext.copies, ∀ ε > 0, ∃ δ > 0,
    ∀ j D, ShowsBoth R (X j) D δ → ShowsBoth R (Y j) D δ → ∀ h ∈ (𝔽).sqSizes, h.matrixSizes (X j p / Y j p) ε ε := by
  filter_upwards [Stands.small rich fun j p => X j p / Y j p, Stands.small rich fun j p => InvertibleMatrixClass.emb (𝔽).swap (X j p) / InvertibleMatrixClass.emb (𝔽).swap (Y j p)] with p a b ε q
  obtain ⟨⟨δ, _, a⟩, δ', _, b⟩ := And.intro (a ε q) (b ε q)
  exact ⟨min δ δ' / 2, by positivity, fun j D u v => sizes_of_swap (a j ((u.1.div v.1).mono (by simp))) (by rw [emb_div]; exact b j ((u.2.div v.2).mono (by simp)))⟩

theorem _root_.FormsAsCovers.Cover.Formula.Has.shows {f : Formula R.curve _} (h : f.Has D ε) (x : ∀ᶠ p in R.ext.copies, ∃ a, matrixClass a = X p ∧ dist (f.copy p) a.1.graph ≤ ε) :
    ShowsBoth R X D ε := by
  obtain ⟨s, a, b⟩ := f.tied
  exact ⟨⟨_, _, s, a, Eventually.mono h fun _ h => h.2.1, x⟩, _, _, s, b, Eventually.mono h fun _ h => h.2.2,
    x.mono fun p ⟨a, e, l⟩ => ⟨_, (InvertibleMatrixClass.emb_matrixClass _ a).symm.trans (congrArg _ e), by rwa [Auto.graph_hom, Emb.dist_eq]⟩⟩

theorem _root_.FormsAsCovers.Cover.Formula.Has.shows_of_completes {f : Formula R.curve _} (h : f.Has D ε) (x : ∀ᶠ p in R.ext.copies, Completes (X p) (f.copy p)) :
    ShowsBoth R X D (5 * ε) := by
  have l : ε ≤ 5 * ε := by linarith [(rk_nonneg _).trans (Eventually.exists h).choose_spec.1.2.1]
  exact Formula.Has.shows (f := f) (Eventually.mono h fun _ h => ⟨h.1.mono l, h.2.1.mono l, h.2.2.mono l⟩)
    ((x.and (f.tied.choose_spec.1.nearIso (Eventually.mono h fun _ => And.left))).mono fun _ h => h.1.near h.2)

namespace Solves
variable (h : Solves e D s ε)
include h

theorem nearIso (t) : 0 ≤ ε ∧ ∀ᶠ p in R.ext.copies, NearIso (e.copy (flowAt N t) (flowAt N t) p) ε :=
  ⟨(rk_nonneg _).trans (h.slice t).exists.choose_spec.1.2.1, (e.tied _ _).choose_spec.nearIso ((h.slice t).mono fun _ h => h.1)⟩

theorem add (k : ∀ y : R.curve.Point, y.Fine → MeasureTheory.Integrable (E.slice y) ∧ ∫ v, |E.slice y v| ≤ δ) : Solves e (D + E) s (ε + δ) := by
  refine ⟨fun t => ?_, h.size⟩
  filter_upwards [h.slice t, Curve.fine] with y ⟨a, b⟩ f
  obtain ⟨i, l⟩ := k y f
  rw [(Triple.linear_slice y).map_add, smul_add]
  refine ⟨a.mono (le_add_of_nonneg_right (l.trans' (by positivity))), (b.change (b.2.1.add (i.smul _))).mono ?_⟩
  simpa [MeasureTheory.integral_const_mul, mul_add, Real.exp_pos] using l

variable (x : ∀ᶠ p in R.ext.copies, Completes (X p) (e.copy 1 1 p))
include x

theorem shows (q : 0 < t) : Shows R (fun p => InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (X p)) (t • D) ((5 + t) * ε) := by
  obtain ⟨ε0, n⟩ := h.nearIso t.log
  refine ⟨_, _, _, (e.tied (flowAt N t.log) (flowAt N t.log)).choose_spec, (h.slice t.log).mono fun y h => ?_, ?_⟩
  · rw [Real.exp_log q] at h; rw [(Triple.linear_slice y).map_smul]; exact h.2.mono (by linarith)
  filter_upwards [x, n, e.flows_copy fun {_ _ _} => act_flowAt t.log] with p x n f
  exact ((x.emb ((𝔽).flows t.log t.log)).near (f ▸ n)).imp fun _ h => ⟨h.1, f ▸ h.2.trans (by linarith [mul_nonneg q.le ε0])⟩

theorem sizes : ∀ᶠ p in R.ext.copies, (𝔽).height₁.matrixSizes (X p) s (0 + 5 * ε) := by
  filter_upwards [x, (h.nearIso 0).2, h.size] with p x n s
  rw [flowAt_zero] at n
  obtain ⟨a, e, d⟩ := x.near n
  exact e ▸ (Maass.Height.matrixSizes_matrixClass_iff _).2 ⟨trivial, s.move (((𝔽).sight.dist_eq ..).trans_le d)⟩

end Solves

def SolvesBoth (e : Eqn R.curve) (D : Triple L' Z) (s ε : ℝ) : Prop := Solves e D s ε ∧ Solves e.swap D.flip s ε

theorem completes_swap (e : Eqn R.curve) : ∀ᶠ p in R.ext.copies, Completes (InvertibleMatrixClass.emb (𝔽).swap (e.matrix p)) (e.swap.copy 1 1 p) :=
  e.swap_copy.mono fun p k => k ▸ (e.completes p).emb _

theorem SolvesBoth.has (h : SolvesBoth e D s ε) : e.formula.Has D ε := by
  filter_upwards [h.1.slice 0, h.2.slice 0] with y a b
  simpa only [e.formula_first, e.formula_second, flowAt_zero, Real.exp_zero, one_smul, one_mul] using And.intro a.1 (And.intro a.2 b.2)

theorem SolvesBoth.shows (h : SolvesBoth e D s ε) (q : 0 < t) : ShowsBoth R (fun p => InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (e.matrix p)) (t • D) ((5 + t) * ε) := by
  have comm (X : InvertibleMatrixClass (𝔽).Sq) : InvertibleMatrixClass.emb (𝔽).swap (InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) X) = InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) (InvertibleMatrixClass.emb (𝔽).swap X) := by
    obtain ⟨a, rfl⟩ := X.exists_rep
    simp only [InvertibleMatrixClass.emb_matrixClass]; congr 1; rw [← Auto.graph_inj]; simp only [Auto.graph_hom]; exact (𝔽).swap_flows ..
  exact ⟨h.1.shows (.of_forall e.completes) q, by simpa only [comm, Triple.linear_flip.map_smul] using h.2.shows (completes_swap e) q⟩

theorem exists_countable (rich : (consts R.curve).Rich) (D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (mem : ∀ χ, Admissible R (D χ)) :
    ∃ e : ℕ → Eqn R.curve, ∀ χ (s : ℕ), Sized R (D χ) s → ∀ ε > 0, ∃ j, SolvesBoth (e j) (D χ) (s + 1 + 2) ε := by
  let Q : (ℕ →₀ ℚ) →+ Triple L' Z := D.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (Rat.castHom ℝ))
  have zero : Sized R 0 0 := by simpa using (exists_sized (mem 0)).choose_spec.smul 0
  have dense (χ) : ∀ δ > 0, ∃ q, Sized R (Q q - D χ) δ := by
    induction χ using Finsupp.induction_linear with intro δ p
    | zero => exact ⟨0, by simpa using zero.mono p.le⟩
    | add _ _ h k =>
      obtain ⟨⟨q, a⟩, r, b⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
      exact ⟨q + r, by simpa [add_sub_add_comm] using a.add b⟩
    | single i x =>
      obtain ⟨s, h⟩ := exists_sized (mem (.single i 1))
      obtain ⟨η, η0, l⟩ := exists_pos_mul_lt p s
      obtain ⟨q, near⟩ := exists_rat_near x η0
      refine ⟨.single i q, ?_⟩
      convert (h.smul (q - x)).mono (t := δ) (by rw [abs_sub_comm]; nlinarith [h.nonneg])
      simp [Q, ← map_smul]
  let J := {x : (ℕ →₀ ℚ) × ℕ // Sized R (Q x.1) (x.2 + 1)} × ℕ
  have : Nonempty J := ⟨⟨0, by simpa using zero.mono zero_le_one⟩, 0⟩
  choose e h using fun j : J => j.1.2.exists_eqn rich (Nat.one_div_pos_of_nat (n := j.2))
  obtain ⟨f, onto⟩ := exists_surjective_nat J
  refine ⟨e ∘ f, fun χ s k ε p => ?_⟩
  obtain ⟨⟨q, a⟩, n, l⟩ := And.intro (dense χ (min 1 (ε / 4)) (by positivity)) (exists_nat_one_div_lt (half_pos p))
  obtain ⟨j, eq⟩ := onto (⟨(q, s), by simpa using k.add (a.mono inf_le_left)⟩, n)
  have b : Sized R (D χ - Q q) ((ε - 1 / (n + 1)) / 2) := by simpa using (a.mono (t := (ε - 1 / (n + 1)) / 2) (inf_le_right.trans (by linarith))).smul (-1)
  have u := (h (f j)).1.add fun _ f => b.slice f _ (.inl rfl); have v := (h (f j)).2.add fun _ f => b.slice f _ (.inr rfl)
  rw [← Triple.linear_flip.map_add] at v
  exact ⟨j, by simpa [eq, mul_div_cancel₀] using u, by simpa [eq, mul_div_cancel₀] using v⟩

theorem eventually_small (C : ℝ) (p : 0 < δ) : ∀ᶠ i : ℕ in atTop, C * (1 / (i + 1)) ≤ δ :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).eventually_le_const (by simpa)

end Eqns

open Eqns

theorem exists_equations (rich : (consts R.curve).Rich) (D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (mem : ∀ χ, Admissible R (D χ)) : ∃ u, AreEquations R D u ∧
    ∀ᶠ p in R.ext.copies, (Volume.IsUnits (𝔽).sqScaling (𝔽).sqSizes (hyperfilter ℕ) (u p) ∧
      ∀ h ∈ (𝔽).sqSizes, ∀ χ, h.matrixSizes.Agree ((hyperfilter ℕ).toFilter ×ˢ (hyperfilter ℕ).toFilter) (u p χ ·.1) (u p χ ·.2)) ∧
        ∀ i, ∃ s ≥ 0, ∀ t, |t| ≤ 1 → ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Within (hyperfilter ℕ) (u p (.single i t)) s := by
  classical
  obtain ⟨e, all⟩ := exists_countable rich D mem
  have ex (χ) : ∃ s : ℕ, Sized R (D χ) s := let ⟨s, h⟩ := exists_sized (mem χ); ⟨_, h.mono (Nat.le_ceil s)⟩
  choose j k using fun χ (i : ℕ) => all χ _ (Nat.find_spec (ex χ)) _ (Nat.one_div_pos_of_nat (n := i))
  have small (C : ℝ) {δ} (p : 0 < δ) := Nat.hyperfilter_le_atTop (eventually_small C p)
  have flow (χ) {t δ : ℝ} (q : 0 < t) (p : 0 < δ) : ∀ᶠ i in hyperfilter ℕ, ShowsBoth R (fun p => InvertibleMatrixClass.emb ((𝔽).sqScaling.emb t) ((e (j χ i)).matrix p)) (t • D χ) δ :=
    mem_of_superset (small _ p) fun i => ((k χ i).shows q).mono
  have one (χ) {δ} (p : 0 < δ) : ∀ᶠ i in hyperfilter ℕ, ShowsBoth R (e (j χ i)).matrix (D χ) δ := by simpa only [emb_one, one_smul] using flow χ one_pos p
  have size (x : ℕ × ℕ × ℕ) : ∀ᶠ p in R.ext.copies, (∃ D, SolvesBoth (e x.1) D (x.2.1 + 1 + 2) (1 / (x.2.2 + 1))) →
      ∀ h ∈ (𝔽).sqSizes, h.matrixSizes ((e x.1).matrix p) (x.2.1 + 1 + 2) (0 + 5 * (1 / (x.2.2 + 1))) :=
    eventually_imp_distrib_left.2 fun ⟨_, a, b⟩ => ((a.sizes (.of_forall (e _).completes)).and (b.sizes (completes_swap _))).mono fun _ h => sizes_of_swap h.1 h.2
  refine ⟨fun p χ i => (e (j χ i)).matrix p, ⟨fun j => (e j).formula, fun χ i => ⟨_, (k χ i).has, ?_⟩⟩, ?_⟩
  · exact fun p => (e _).copy_formula p ▸ (e _).completes p
  filter_upwards [eventually_countable_forall.2 size,
    eventually_agree rich (fun x : ℕ × ℕ × ℕ => (e x.1).matrix) fun x p => (e x.2.1).matrix p * (e x.2.2).matrix p,
    eventually_agree rich (fun x : ℕ × ℕ × ℚ => (e x.1).matrix) fun x p => InvertibleMatrixClass.emb ((𝔽).sqScaling.emb x.2.2) ((e x.2.1).matrix p)] with p size mul scale
  have within {χ} {s : ℕ} (l : Sized R (D χ) s) {h} (m : h ∈ (𝔽).sqSizes) : h.matrixSizes.Within (hyperfilter ℕ) (fun i => (e (j χ i)).matrix p) (s + 3) := fun ε q => by
    filter_upwards [small 5 q] with i u
    exact Sizes.mono _ (size (j χ i, Nat.find (ex χ), i) ⟨_, k χ i⟩ h m) (by dsimp only; grw [Nat.find_le l]; linarith) (by simpa using u)
  refine ⟨⟨⟨fun {h} m χ => ⟨_, within (ex χ).choose_spec m⟩, fun {h} m ψ χ ε q => ?_, fun {h} m χ t z ε q => ?_⟩, fun h m χ ε q => ?_⟩, fun i => ?_⟩
  · obtain ⟨δ, d, l⟩ := mul ε q
    filter_upwards [one (ψ + χ) d, one ψ (half_pos d), one χ (half_pos d)] with i a b c using l (_, _, _) _ a (by simpa using b.mul c) h m
  · obtain ⟨δ, d, l⟩ := scale ε q
    filter_upwards [one (t • χ) d, flow χ (Rat.cast_pos.2 z) d] with i a b using l (_, _, t) _ a (by rwa [← map_smul, Rat.cast_smul_eq_qsmul] at b) h m
  · obtain ⟨δ, d, l⟩ := scale ε q
    filter_upwards [(one χ d).prod_mk (flow χ one_pos d)] with i ⟨a, b⟩
    simpa only [Rat.cast_one, emb_one] using l (_, j χ i.2, 1) _ a (by simpa using b) h m
  · obtain ⟨s, l⟩ := ex (.single i 1)
    exact ⟨s + 3, by positivity, fun t u h => within (by simpa [← map_smul] using (l.smul t).mono (mul_le_of_le_one_left s.cast_nonneg u))⟩

theorem AreEquations.agree_of_shows {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) (χ) {X : Copy L' L → ℕ → InvertibleMatrixClass (𝔽).Sq}
    (k : ∀ δ > 0, ∀ᶠ i in atTop, ShowsBoth R (X · i) (D χ) δ) : ∀ᶠ p in R.ext.copies, ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Agree atTop (u p χ) (X p) := by
  filter_upwards [eventually_agree rich (fun i p => u p χ i) fun i p => X p i] with p l H m ε q
  obtain ⟨δ, d, l⟩ := l ε q
  filter_upwards [k δ d, eventually_small 5 d] with i a small
  obtain ⟨j, has, c⟩ := h.choose_spec χ i
  exact l i _ ((has.shows_of_completes (.of_forall c)).mono small) a H m

theorem AreEquations.agree {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) (χ) {e : ℕ → Formula R.curve (Unit ⊕ Unit)} {X : Copy L' L → ℕ → InvertibleMatrixClass (𝔽).Sq}
    {ε : ℕ → ℝ} (zero : Tendsto ε atTop (𝓝 0))
    (has : ∀ᶠ i in atTop, (e i).Has (D χ) (ε i) ∧ ∀ᶠ p in R.ext.copies, ∃ a, matrixClass a = X p i ∧ dist ((e i).copy p) a.1.graph ≤ ε i) :
    ∀ᶠ p in R.ext.copies, ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Agree atTop (u p χ) (X p) :=
  h.agree_of_shows rich χ fun _ d => (has.and (zero.eventually_le_const d)).mono fun _ k => (k.1.1.shows k.1.2).mono k.2

end FormsAsCovers.Cover
