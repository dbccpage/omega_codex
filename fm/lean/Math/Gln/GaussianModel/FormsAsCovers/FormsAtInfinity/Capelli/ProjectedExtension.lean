import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.ExtensionOffGraph
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.RightTranslations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedLimit
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Limits
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HadamardLemma

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Newton Set
open Thom (Bdd Bdd₀)
open scoped ContDiff ComplexConjugate Matrix MatrixGroups

variable {n : ℕ} {b : ℂ}

theorem right_extend (γ : SL(n, ℂ)) (b) : Commute (right γ) (extend b) := by
  refine .mul_right (FormOperator.ext fun W x hx => ?_) (right_ops γ strip_mem)
  have : retract b (rightAt γ x) = rightAt γ (retract b x) := retract_rightBy hx γ.2
  simp [right_apply, retracted_apply b _ hx, retracted_apply b _ ((rightAt_mem γ x).2 hx), jac_apply, this]

theorem extend_sub_mem [NeZero n] (z : b ≠ 0) (W : Forms n) : extend b W - W ∈ ideal n b 0 := by
  refine Thom.mem_ideal z fun x hx d y => ?_
  have e : extend b W x = strip W x := by
    rw [extend_apply b W hx, retract_self hx d y, jac_apply, ← d, div_self hx.2]; simp
  have s := congrArg (fun B : FormOperator n => B W x) dy_mul_dy_mul_strip
  simp only [Module.End.mul_apply, dy_eq_wedgeOp, wedgeOp_apply] at s
  rw [map_sub]
  simp only [Thom.value_apply, Thom.wedgeDy, wedgeOp_apply, e, s, sub_self]

theorem Q_graph [NeZero n] (W : Weights n →ₗ[ℂ] Forms n) (N : Submodule ℂ (Weights n →ₗ[ℂ] Forms n))
    (l : ∀ e i j, ∀ η ∈ N, leftFormDerivation e i j ∘ₗ η ∈ N) (r : ∀ e i j, ∀ η ∈ N, η ∘ₗ leftFunDerivation e i j ∈ N)
    (h : ∀ e i j, ∃ η ∈ N, ∀ f, ∀ b ≠ 0, leftFormDerivation e i j (W f) - W (leftFunDerivation e i j f) - d₁ (d₂ (η f)) ∈ ideal n b 0)
    {μ : Bool → Fin n → ℂ} {k} (res : ∀ e, NonResonant (μ e) (k + 2 * n ^ 2)) :
    ∃ η ∈ N, ∀ f, HasCharacter μ f → ∀ b ≠ 0, Q μ k (extend b (W f)) - W f - d₁ (d₂ (η f)) ∈ ideal n b 0 := by
  let A : Subalgebra ℂ (FormOperator n) := keeper (FormOperator n) N ⊓ .centralizer ℂ {d₁ * d₂} ⊓ ⨅ b, keeper (FormOperator n) (ideal n b 0)
  let S : Subalgebra ℂ (FormOperator n × Module.End ℂ (Weights n)) :=
    { carrier := {B | B.1 ∈ A ∧ (∀ η ∈ N, η ∘ₗ B.2 ∈ N) ∧
        ∃ η ∈ N, ∀ f, ∀ b ≠ 0, B.1 (W f) - W (B.2 f) - d₁ (d₂ (η f)) ∈ ideal n b 0}
      mul_mem' := fun {B C} ⟨a, p, η, m, e⟩ ⟨a', p', η', m', e'⟩ => ⟨A.mul_mem a a', fun η m => p' _ (p η m),
        B.1 ∘ₗ η' + η ∘ₗ C.2, N.add_mem (a.1.1 η' m') (p' η m), fun f b z => by
          have c : d₁ (d₂ (B.1 (η' f))) = B.1 (d₁ (d₂ (η' f))) := LinearMap.congr_fun (a.1.2 _ rfl) _
          convert add_mem (Algebra.mem_iInf.1 a.2 b _ (e' f b z)) (e (C.2 f) b z) using 1
          simp [c]; abel⟩
      add_mem' := fun {B C} ⟨a, p, η, m, e⟩ ⟨a', p', η', m', e'⟩ => ⟨A.add_mem a a',
        fun η m => by simpa [LinearMap.comp_add] using N.add_mem (p η m) (p' η m), η + η', N.add_mem m m',
        fun f b z => by convert add_mem (e f b z) (e' f b z) using 1; simp; abel⟩
      algebraMap_mem' := fun c => ⟨A.algebraMap_mem c,
        fun η m => by convert N.smul_mem c m using 1; exact LinearMap.ext (η.map_smul c), 0, N.zero_mem, by simp⟩ }
  obtain ⟨a, -, η, m, e⟩ := Q_pair (S := S) (fun e i j => ⟨⟨⟨l e i j,
    mem_centralizer_singleton.2 ((commute_d1_leftFormDerivation e i j).mul_left (commute_d2_leftFormDerivation e i j))⟩, Algebra.mem_iInf.2 fun b => leftFormDerivation_mem_keeper e b 0 i j⟩,
    r e i j, h e i j⟩) μ k
  refine ⟨η, m, fun f c b z => ?_⟩
  convert add_mem (Algebra.mem_iInf.1 a.2 b _ (extend_sub_mem z (W f))) (e f b z) using 1
  simp [c.fixed res]; abel

variable {ι : Type} {w : ι → ℝ} {W : ι → Forms n}

theorem bdd_local {B : FormOperator n} (m : B ∈ localOps n) (h : Bdd (dom n) w fun i => ⇑(W i)) :
    Bdd (dom n) w fun i => ⇑(B (W i)) := by
  induction m using Algebra.adjoin_induction generalizing W with
  | algebraMap c => exact (Bdd.const isOpen_dom fun _ _ => contDiffAt_const (c := c)).smul h
  | add _ _ _ _ a b => exact (a h).add (b h)
  | mul _ _ _ _ a b => exact a (b h)
  | mem B m =>
    obtain ⟨c, rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨e, X, rfl⟩ := m
    · exact (Bdd.const isOpen_dom c.smooth).smul h
    · exact h.clm ((wedge a).restrictScalars ℝ)
    · exact h.clm ((contract a).restrictScalars ℝ)
    have c (c : ℂ) : Bdd (dom n) (1 : ι → ℝ) fun _ _ => c := .const isOpen_dom fun _ _ => contDiffAt_const
    exact ((c 2⁻¹).smul ((h.along (.const isOpen_dom X.smooth)).sub ((c (tw e .I)).smul
      (h.along (.const isOpen_dom fun x hx => (X.smooth x hx).const_smul Complex.I))))).congr
      fun i x hx => wd_apply hx e X _

lemma bdd_joint (h : Bdd (dom n) w fun i => ⇑(W i)) :
    Bdd ({b : ℂ | b ≠ 0} ×ˢ dom n) w fun i z => extend z.1 (W i) z.2 := by
  have o : IsOpen ({b : ℂ | b ≠ 0} ×ˢ dom n) := isOpen_ne.prod isOpen_dom
  have j : Bdd ({b : ℂ | b ≠ 0} ×ˢ dom n) (1 : ι → ℝ) fun _ z => jac z.1 z.2 := .const o fun z m => by
    have d : ContDiffAt ℝ ∞ (fun z : ℂ × Point n => detAt z.2) z := (contDiff_detAt.comp contDiff_snd).contDiffAt
    have := contDiffAt_fst.mul (d.inv m.2.2)
    simp only [jac_apply, div_eq_mul_inv]
    exact (this.mul ((contDiff_tw true).contDiffAt.comp z this)).pow _
  have r := (bdd_local (ops_le_local strip_mem) h).pull (Φ := fun z : ℂ × Point n => retract z.1 z.2) o
    (fun z m => contDiffAt_retract m.2) fun z m => retract_mem m.2 m.1
  exact (j.smul r).congr fun i z m => extend_apply _ _ m.2

variable {L : Set ℂ} {s t : ι → ℂ}

theorem bdd_extend (h : Bdd (dom n) w fun i => ⇑(W i)) (c : IsCompact L) (z : ∀ b ∈ L, b ≠ 0) (m : ∀ i, t i ∈ L) :
    Bdd (dom n) w fun i => ⇑(extend (t i) (W i)) := (bdd_joint h).slice isOpen_dom c z m

theorem bdd_extend_sub (h : Bdd (dom n) w fun i => ⇑(W i)) (c : IsCompact L) (v : Convex ℝ L) (z : ∀ b ∈ L, b ≠ 0)
    (ms : ∀ i, s i ∈ L) (mt : ∀ i, t i ∈ L) :
    Bdd (dom n) (fun i => ‖s i - t i‖ * w i) fun i => ⇑(extend (s i) (W i) - extend (t i) (W i)) := by
  refine Bdd.coind (α := {F : ι → ℂ × Point n → ExteriorFockSpace (Idx n) // Bdd ({b : ℂ | b ≠ 0} ×ˢ dom n) w F})
    (fun F i x => F.1 i (s i, x) - F.1 i (t i, x)) (fun ⟨F, f⟩ => ⟨isOpen_dom, ?_, fun K k l => ?_⟩)
    (fun ⟨F, f⟩ u => ⟨⟨_, f.der (0, u)⟩, fun i x hx => ?_⟩) ⟨_, bdd_joint h⟩
  · exact ((f.slice isOpen_dom c z ms).sub (f.slice isOpen_dom c z mt)).base.smooth
  · obtain ⟨C, d⟩ := f.fderiv_le (c.prod k) (prod_mono z l)
    refine ⟨|C|, abs_nonneg C, fun i x hx => ?_⟩
    have sub : L ×ˢ {x} ⊆ L ×ˢ K := prod_mono le_rfl (singleton_subset_iff.2 hx)
    refine ((v.prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le (f := F i)
      (fun y m => f.base.diff i (prod_mono z l (sub m))) (fun y m => d i y (sub m)) (x := (t i, x)) (y := (s i, x))
      ⟨mt i, rfl⟩ ⟨ms i, rfl⟩).trans ?_
    grw [le_abs_self C]
    simp [abs_mul, mul_assoc, mul_comm]
  have d {b} (m : b ∈ L) := (f.base.diff i (x := (b, x)) ⟨z b m, hx⟩).hasFDerivAt.comp x (hasFDerivAt_prodMk_right b x)
  exact congrArg (· u) ((d (ms i)).sub (d (mt i))).fderiv

lemma βC_retract {x : Point n} (hx : x ∈ dom n) (z : b ≠ 0) (i) : βC i (retract b x) = βC i x - yAt x * qC i x := by
  refine Thom.βC_of (s := fun i => βC i x - yAt x * qC i x) (retract_mem hx z) ?_ i
  have o : (fun i => βC i x - yAt x * qC i x) ⬝ᵥ x.2.1 = 0 := Thom.drop_dot hx
  rw [retract, scaleLatticeAlong_g, ← Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.vecMul_vecMulVec, dotProduct_smul]
  simp only [addRow, o, smul_zero, zero_smul, add_zero, Matrix.vecMul_one]
  ext k
  simp [scaleLatticeAlong, Matrix.vecMul, dotProduct, sub_mul, sum_βC_mul hx, qRow, Finset.mul_sum, mul_assoc, ← sub_eq_add_neg]

theorem extend_support {V : Forms n} {x : Point n} (hx : x ∈ dom n) (h : V (retract b x) = 0) : extend b V x = 0 := by
  simp [extend_apply b V hx, strip, ιq, dy_eq_wedgeOp, wedgeOp_apply, contractOp_apply, h]

end FormsAsCovers.Infinity.Capelli
