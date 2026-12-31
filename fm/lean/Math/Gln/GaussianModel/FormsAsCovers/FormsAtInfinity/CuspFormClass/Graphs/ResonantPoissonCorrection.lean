import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.TaylorLengths
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TailPotential

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Setup Same Jet jet)
open Capelli (extend Weights Mat leafForms)
open Tail (commute_apply)
open ResonantSeries (DecaysGeometrically ratio ratio_pos Derived Scheme Serves PreservesBounded Flows Sinks Short Affords Tamed Tends inputs derived_inputs)
open scoped MatrixGroups

noncomputable section

variable {P : Type} {Y : Tests.Space P} {F : Setup Y} {n m e N : ℕ} {A : Atlas (m + 2) F.toFibre} {y₀ θ u : ℝ} {ht : Mat (m + 2) → ℝ} {f : Weights (m + 2)}
  {U : Forms (m + 2)} {D : FormOperator (m + 2)} (π : Scheme (m + 2)) (j : ℕ)

def lifted : FormOperator (m + 2) := potential * π.op j

def rounded : FormOperator (m + 2) := π.op j + d₁ * d₂ * lifted π j

theorem firm_lifted : PreservesBounded (lifted π j) := .of (mul_mem ResonantSeries.potential_mem_firm (π.mem j)) fun γ => .mul_right (LinearMap.ext (right_potential γ)) ((π.fine j).right γ)

theorem firm_rounded : PreservesBounded (rounded π j) := .of (add_mem (π.mem j) (mul_mem (ResonantSeries.diffOps_le_firm (ops_le IsDifferentialOfDegree.both.mem)) (mul_mem ResonantSeries.potential_mem_firm (π.mem j))))
  fun γ => ((π.fine j).right γ).add_right ((right_ops γ IsDifferentialOfDegree.both.mem).mul_right ((firm_lifted π j).right γ))

theorem lifted_leaf (U) : lifted π j U ∈ leafForms _ (2 * m) := by
  rw [lifted, Module.End.mul_apply, potential_apply, primitive]; exact (solve_projective _).leaf (etaPow_leaf m)

theorem rounded_apply (U) : rounded π j U = π.op j U + d₁ (d₂ (lifted π j U)) := rfl

theorem rounded_round (f) {b} (z : b ≠ 0) : rounded π j (extend b (W f)) ∈ round _ := mem_round ((π.fine j).extend (W_nice.leaf f) z)

attribute [irreducible] lifted rounded

theorem _root_.FormsAsCovers.Infinity.True.ResonantSeries.PreservesBounded.tamed {B} (h : PreservesBounded B) (v : Derived f U) (mod : IsModerate N ht) (bdd : BoundedBy ht f)
    (leaf : ∀ b ≠ 0, B (extend b U) ∈ leafForms _ (2 * (m + 1))) : Tamed ht f (diag B U) ∧ ∀ b ≠ 0, Tamed ht f (B (extend b U)) := by
  refine ⟨⟨ResonantSeries.diag_leaf h.fam leaf, fun z => ResonantSeries.diag_fixed h.fam (h.right _) (v.fixed z), v.tame h mod bdd⟩,
    fun b z => ⟨leaf b z, fun z => by rw [commute_apply (h.right _), commute_apply (Capelli.right_extend ..), v.fixed z], ?_⟩⟩
  obtain ⟨⟨r, inside⟩, bdd⟩ := v.bdd h mod bdd (isCompact_singleton (x := b)) (by simpa)
  exact mod.tame (fun _ => inside b rfl) (bdd.reindex fun i : Unit × _ => (i.2, ⟨b, rfl⟩))

structure Ample (u : ℝ) (ht : Mat (m + 2) → ℝ) (f : Weights (m + 2)) : Prop where
  serves : Serves π u ht f
  pot {e : ℕ} {D : FormOperator (m + 2)} {U : Forms (m + 2)} : IsDifferentialOfDegree e D → Derived f U → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) → DecaysGeometrically 1 u (2 * (m + 1) + 1)
    fun j (a : SL(m + 2, ℂ) × L) => (ht (a.1 · ·) : ℂ)⁻¹ • right a.1 (D (lifted π (j + 1) (extend a.2 U) - lifted π j (extend a.2 U)))

theorem eventually_ample (m) : ∀ᶠ r in atTop, ∀ {π : Scheme (m + 2)} {u ht f}, Serves π u ht f r → Ample π u ht f := by
  have w {e D} (is : IsDifferentialOfDegree e D) := ResonantSeries.wanes_potential (k := m) 1 is.mem
  filter_upwards [eventually_ge_atTop 1, w .id, w .one, w .two, w .both] with r one w₀ w₁ w₂ w₃ π u ht f h
  refine ⟨fun v L c z => (h v L c z).mono one, fun {e D U} is v L c z => ?_⟩
  have {κ d X} (s : DecaysGeometrically (κ := κ) r u d X) : DecaysGeometrically 1 u (2 * (m + 1) + 1) fun j i => D (potential (X j i)) := by cases is; exacts [w₀ s _, w₁ s _, w₂ s _, w₃ s _]
  simpa only [lifted, Module.End.mul_apply, commute_apply (right_ops _ is.mem), map_sub, map_smul, smul_sub, right_potential] using this (h v L c z).step

namespace Ample

variable {π} (h : Ample π u ht f) (fix : ∀ γ ∈ A.Γ, Fixes γ f)
include h fix

theorem flows (v : Derived f U) : Flows A (fun γ => ht (γ · ·)) u fun j b => rounded π j (extend b U) := by
  refine ⟨fun j b z => rounded_apply π .. ▸ add_mem ((π.fine j).extend v.leaf z) (d_one_d_two_mem_leafForms (lifted_leaf ..)),
    fun j b γ m => by rw [commute_apply ((firm_rounded π j).right γ), commute_apply (Capelli.right_extend ..), v.fixed (fix γ m)], fun L c z => ?_⟩
  simp only [rounded_apply, map_add, smul_add, right_comm_second_differential]
  refine (h.serves v L c z).add ⟨by simpa only [Module.End.mul_apply, map_sub, smul_sub, right_comm_second_differential] using! h.pot .both v L c z, ?_, ?_, ?_, ?_⟩ <;>
    exact fun _ _ _ _ => ⟨0, by simp [d₂_d₁_apply]⟩

variable (r : Affords y₀ u A fun γ => ht (γ · ·))
include r

theorem exists_limit (is : IsDifferentialOfDegree e D) (le : e ≤ 1) (v : Derived f U) : ∃ w : Point _ → _, Short A (ratio u) (2 * m + e) 0 fun j x => w x - D (lifted π j (extend (detAt x) U)) x :=
  have ⟨a, b⟩ := Sinks.short (d := 2 * m + e) (X := fun j b => D (lifted π (j + 1) (extend b U) - lifted π j (extend b U))) r
    ⟨fun _ _ _ => is.hor (sub_mem (lifted_leaf ..) (lifted_leaf ..)), fun j b γ m => by
      simp only [commute_apply (right_ops _ is.mem), map_sub, commute_apply ((firm_lifted π _).right γ), commute_apply (Capelli.right_extend ..), v.fixed (fix γ m)],
      h.pot is v⟩ (by omega)
  a.exists_limit ratio_pos r.ratio.2 b (by simp)

variable (mod : IsModerate N ht) (bdd : BoundedBy ht f)
include mod bdd

theorem hasDecayingCoefs_rounded_extend (v : Derived f U) {L : Set ℂ} (c : IsCompact L) (z : ∀ b ∈ L, b ≠ 0) :
    HasDecayingCoefs (fun γ => ht (γ · ·)) ((2 * (m + 1) + 1 : ℕ) + (2⁻¹ - u)) fun i : ℕ × L => rounded π i.1 (extend i.2 U) := by
  obtain ⟨⟨ρ, inside⟩, b⟩ := v.bdd (firm_rounded π 0) mod bdd c z
  refine damped_sums (X := fun j (b : L) => rounded π j (extend b U)) r.ratio r.pos (ResonantSeries.decaysGeometrically_of_boundedUpToOrder (ρ := ρ) ?_ (fun j i => Submodule.smul_mem _ _ fun x m l => ?_) _)
    ((h.flows fix v).step.tails L c z)
  · simpa only [fun γ => div_mul_cancel₀ (b := ht (γ · ·)) (h := (r.pos γ).ne')] using! (b.reindex (Prod.snd (α := ℕ))).scale (fun a => ratio u ^ a.1 / ht (a.2.1 · ·)) 0
  rw [right_apply, inside _ i.2.2 _ ((rightAt_mem ..).2 m) (by simpa [Newton.rho] using l), map_zero]

set_option maxHeartbeats 400000 in
theorem exists_tends : ∃ (C : ℕ → Forms _) (w a : _),
    Tends A (ratio u) ht f (fun j => diag (rounded π j) (W f) - d₁ (d₂ (C j))) (fun i j => diag (rounded π j) (inputs f i)) w a := by
  have fam j := (firm_rounded π j).fam; have pam j := (firm_lifted π j).fam
  have tamed {U} (v : Derived f U) (j) := ((firm_rounded π j).tamed v mod bdd ((h.flows fix v).leaf j)).1
  obtain ⟨w, value⟩ : ∃ w : Point _ → _, Short A (ratio u) (2 * (m + 1)) 1 fun j x => w x - (diag (rounded π j) (W f) - d₁ (d₂ (diag (lifted π j) (W f)))) x := by
    obtain ⟨⟨w, value⟩, a, s₀⟩ := And.intro (ResonantSeries.exists_value h.serves fix r) (h.exists_limit fix r .two le_rfl (derived_inputs f 0))
    obtain ⟨⟨b, s₁⟩, c, s₂⟩ := And.intro (h.exists_limit fix r .one le_rfl (derived_inputs f 1)) (h.exists_limit fix r .id zero_le_one (derived_inputs f 2))
    refine ⟨fun x => w x - by₁ (dyCovector true x) (a x) + by₁ (dyCovector false x) (b x + by₁ (dyCovector true x) (c x)), ((value.add ratio_pos (s₀.dy ratio_pos r.fit true).neg).add ratio_pos
      ((s₁.add ratio_pos ((s₂.dy ratio_pos r.fit true).weaken ratio_pos (Nat.zero_le _))).dy ratio_pos r.fit false)).congr fun j x => ?_⟩
    have p₁ := ResonantSeries.ops_fam d₁_mem (pam j); have p₂ := ResonantSeries.ops_fam d₂_mem (pam j)
    simp only [ResonantSeries.d₂_diag (pam j), map_add, ResonantSeries.d₁_diag p₂, ResonantSeries.first_differential_wedgeDy, ResonantSeries.d₁_diag (pam j)]
    simp [dY_eq_dyCovector, inputs, diag_apply (fam j), diag_apply (pam j), diag_apply p₁, diag_apply p₂, diag_apply (ResonantSeries.ops_fam d₁_mem p₂), diag_apply (ResonantSeries.total_fam π j),
      rounded_apply]; abel
  choose a factor using fun i => (h.flows fix (derived_inputs f i)).exists_limit r
  simp only [← diag_apply (fam _)] at factor
  refine ⟨_, w, a, fun j => (tamed .self j).sub ⟨d_one_d_two_mem_leafForms (ResonantSeries.diag_leaf (pam j) fun _ _ => lifted_leaf ..),
    fun z => by rw [right_comm_second_differential, ResonantSeries.diag_fixed (pam j) ((firm_lifted π j).right _) (z.right W_nice)], tame_op (Derived.self.tame (firm_lifted π j) mod bdd) IsDifferentialOfDegree.both.mem⟩,
    fun i => tamed (derived_inputs f i) 0, fun j b z => ?_, value, factor, ResonantSeries.short_jet r.fit fam (fun v is => ((h.flows fix v).null r is).congr fun j _ =>
      diag_apply (ResonantSeries.ops_fam is.mem (fam j)) ..) value factor⟩
  have same {B} (m : B ∈ Thom.fam (m + 2)) := mem_of_zero (U := diag B (W f) - B (extend b (W f))) z fun x e => by simp [diag_apply m, e]
  convert sub_mem (add_mem (ResonantSeries.total_graph π j f z) (same (fam j))) (d₁_ideal (d₂_ideal (same (pam j)))) using 1
  simp only [rounded_apply, map_sub]; abel

end Ample

theorem vary_swap {b} (ne : b ≠ 0) (U : Forms n) : extend b (vary true (vary false U)) = extend b (vary false (vary true U)) := Forms.ext fun x hx => by
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t.exp = b := ⟨_, Complex.exp_log ne⟩
  have s := ((smoothFam_extend U).contDiff hx).contDiffAt (x := t)
  have key (e f) : extend t.exp (vary f (vary e U)) x = wirtingerSecondDeriv f e (fun t : ℂ => extend t.exp U x) t 1 1 := by
    refine (der_extend f (vary e U) t x hx).symm.trans ?_
    rw [← funext (der_extend e U · x hx), wirtinger_wirtinger s (differentiableAt_const _)]; simp [wirtingerDeriv]
  rw [key, key, wirtingerSecondDeriv_symm s]

theorem continuousOn_flows {ht X} (h : Flows A ht u X) (r : Affords y₀ u A ht) {β : Point (m + 2) → ℂ} (c : Continuous β) (ne : ∀ x ∈ dom _, β x ≠ 0) {V : ℕ → Forms (m + 2)}
    (eq : ∀ j x, V j x = X j (β x) x) {w : Point _ → _} (lim : ∀ x, Tendsto (X · (β x) x) atTop (𝓝 (w x))) : ContinuousOn w (dom _) := by
  refine ((continuousOn_series (U := fun j => V (j + 1) - V j) (w := fun x => w x - V 0 x) r.ratio (fun x _ => ((lim x).sub_const _).congr fun j =>
    eq j x ▸ (Finset.sum_range_sub (V · x) j).symm) fun K sub compact => ?_).add fun x m => ((V 0).smooth x m).continuousAt.continuousWithinAt).congr fun _ _ => by simp
  obtain ⟨C, -, le⟩ := (h.step.tails _ (compact.image c) (Set.forall_mem_image.2 fun x m => ne x (sub m))).boundedUpToOrder₂.base.le K compact sub
  refine ⟨ht 1 * C, fun j x m => ?_⟩
  simpa [norm_smul, right_apply, ResonantSeries.rightF_one, show rightAt 1 x = x by simp [Polar.rightAt_eq], abs_of_pos (r.pos 1), inv_mul_le_iff₀ (r.pos 1), eq, mul_assoc,
    abs_of_pos ratio_pos] using le (j, 1, ⟨_, x, m, rfl⟩) x m

theorem polar_dy_eq_dyAt (x : Point n) (e) : Polar.dy x e = dyCovector e x := by
  cases e <;> ext ((_ | _) | (_ | _)) <;> simp [Polar.dy, Thom.dyCovector, Polar.slopeY, idx, Pi.single_apply, βC_apply, Matrix.mulVec, dotProduct]

theorem approaches_of_short [Grand.Limit.Divisors P] {L : Polar.Labels (m + 2) P} {κ} (atlas : L.IsAtlas A N κ y₀) (even : IsUniform A) (hθ : θ ∈ Set.Ioo 0 1)
    {Z} {η : Point (m + 2) → Jet _} {V : ℕ → Forms (m + 2)} {β : Point _ → ℂ}
    (leaf : ∀ j, V j ∈ leafForms _ (2 * (m + 1))) (fixed : ∀ j, ∀ γ ∈ A.Γ, right γ (V j) = V j) (one : ∀ x, ‖β x‖ ≤ 1) (central : Central A Z)
    (each : ∀ j, Approaches A Z (m + 1) fun x => β x • jetOf x (V j))
    (short : ∀ p, Short A θ (2 * (m + 1) + partDeg p) 0 fun j x => part p (η x) - partOp p (V j) x) : Approaches A Z (m + 1) fun x => β x • η x := fun ε pε => by
  obtain ⟨b, le⟩ := (eventually_all.2 fun p => (short p).le).exists
  obtain ⟨k, base⟩ := atlas.base
  obtain ⟨K, two, big⟩ := exists_ge_ge (2 : ℝ) (3 ^ k)
  obtain ⟨j, late⟩ := eventually_atTop.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul (K ^ b)).eventually_le_const (u := ε / 8) (by linarith))
  refine (each j _ (half_pos pε)).imp fun G => .imp_right fun h x mem => (h x mem).imp fun v => .imp_right fun ⟨s₀, s₁, s₂, s₃⟩ => ?_
  have hx : x ∈ dom _ := ⟨(A.ne mem.1).1, (A.ne mem.1).2.2⟩
  obtain ⟨y, same, -, unit⟩ := exists_unit hx (one_mem A.Γ)
  obtain ⟨c₁, c₂, c₃⟩ := same.base.1 ▸ same.base.2 ▸ central x mem
  have on : y ∈ A.Ω := by
    obtain ⟨-, α, det, small⟩ : x ∈ Polar.domain _ y₀ := atlas.domain ▸ mem.1
    refine atlas.crude.mem (norm_pos_iff.1 (unit ▸ one_pos)) ?_ (same.base.1 ▸ det) (same.base.2 ▸ small)
    obtain ⟨γ, -, c, d, e, rfl⟩ := same
    exact smul_ne_zero (right_ne_zero_of_mul (norm_pos_iff.1 (one_pos.trans_eq e.symm))) (mt (Matrix.eq_zero_of_vecMul_eq_zero (γ.2.trans_ne one_ne_zero)) α)
  have s : ResonantSeries.Spot A y 1 K := ⟨on, by unfold size; rw [unit]; linarith, one_pos, le_rfl, c₃,
    .inr fun e => polar_dy_eq_dyAt y e ▸ (base 3 (by norm_num) y on c₂ c₁ e).of_le (by linarith), unit, two, .inr even⟩
  have near (p i) : Size (A.short x) (2 * (m + 1) + partDeg p) (part p (jet ⇑(V (i + j) - V j) x)) (ε / 4) := by
    have all (p) : Size (A.short y) (2 * (m + 1) + partDeg p) (part p (jet ⇑(V (i + j) - V j) y)) (ε / 4) := by
      convert ((le p s j).sub (le p s (i + j))).of_le (d := ε / 4) (by linarith [late j le_rfl, late (i + j) (by simp)]) using 1
      rw [part_jet s.inDom .rfl]; simp
    have k := Atlas.Small.same ⟨all 0, all 1, all 2, all 3⟩ same (sub_mem (leaf _) (leaf _)).1
      (fun γ m => fixedBy_of fun x => by rw [← right_apply, map_sub, fixed _ γ m, fixed _ γ m]) (Norm.exists_global (isOpen_dom.mem_nhds s.inDom) (Forms.smooth _))
    fin_cases p; exacts [k.1, k.2, k.3, k.4]
  have all (p) (k : Size (A.short x) (2 * (m + 1) + partDeg p) (β x • partOp p (V j) x - part p (jet v x)) (ε / 2)) :
      Size (A.short x) (2 * (m + 1) + partDeg p) (β x • part p (η x) - part p (jet v x)) ε := by
    have := Polar.size_limit (c' := ε / 2) (((((short p).null x).comp (tendsto_add_atTop_nat j)).const_sub (part p (η x) - partOp p (V j) x)).congr fun i => by
      rw [part_jet hx .rfl]; simp) (near p) (by linarith)
    simpa [smul_sub] using (this.smul (β x)).add k (by grw [one x]; linarith)
  exact ⟨all 0 s₀, all 1 s₁, all 2 s₂, all 3 s₃⟩

end

end FormsAsCovers.Infinity.True.Single
