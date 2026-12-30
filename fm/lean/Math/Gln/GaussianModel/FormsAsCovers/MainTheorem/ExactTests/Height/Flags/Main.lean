import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.SingleTube
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.TubeEdge
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.AnalysisAtInfinity

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology NumberField Grand FormsAsCovers.Infinity FormsAsCovers.Summit.Exact
open FormsAsCovers.Graph (IsGauss)
open FormsAsCovers.Near.Copy (Unimodular toComplex)
open FormsAsCovers.Infinity.True.Tubes (frameComplexMatrix)
open FormsAsCovers.Tests.Flat (Label std)
open Grand.Limit (Divisors)
variable {P : Type} [Divisors P] {n k : ℕ}

theorem rename_thom {A B : Type} (φ : A → B) (u : Thom.Slot k → A) :
    MvPolynomial.rename φ (Thom.thomPoly (Thom.slots fun s => .X (u s)) : MvPolynomial A ℝ) = Thom.thomPoly (Thom.slots fun s => .X (φ (u s))) := by
  simp [Thom.thomPoly, Thom.chern, map_complete, Thom.slots]

def matOf (K : Patch.Complexify n k) : Label n →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ toComplex K ∘ₗ (Matrix.ofLinearEquiv ℝ ≪≫ₗ Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap

theorem matOf_eq {K : Patch.Complexify n k} {g : Label n} {m : Matrix (Fin k) (Fin k) ℂ} (h : ∀ v, K.e ((Matrix.of g).transpose.mulVec v) = m.mulVec (K.e v)) : matOf K g = m := by
  ext; simp [matOf, toComplex, h]

theorem eventually_isUnit (K : Patch.Complexify n k) : ∀ᶠ g in 𝓝 std, IsUnit (matOf K g) := by
  have one : matOf K std = 1 := matOf_eq fun v => by rw [show Matrix.of (std (n := n)) = 1 by ext; simp [std, Matrix.one_apply, Pi.single_apply, eq_comm]]; simp
  simpa [Matrix.isUnit_iff_isUnit_det] using ((matOf K).continuous_of_finiteDimensional.matrix_det.tendsto std).eventually_ne (b₂ := 0) (by simp [one])

variable [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {pr : P → Graph.Pair n} {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
  {K : Patch.Complexify n (frank n)} {t l} (bases : Near.Copy.IsBases i K t l)
include hi two bases

theorem norm_det_fore_eq_one (h : Unimodular n) : ‖(frameComplexMatrix K h).det‖ = 1 := by
  have _ := two
  have eq : (Matrix.toLin' (frameComplexMatrix K h)).restrictScalars ℝ = K.e.toLinearMap ∘ₗ Matrix.toLin' h.1.1.1.1 ∘ₗ K.e.symm.toLinearMap :=
    LinearMap.ext (Near.Copy.toComplex_mulVec K (Near.Copy.commute_frame K hi bases.rot h.1.2))
  have := congr(|LinearMap.det $eq|)
  rw [LinearMap.det_restrictScalars, LinearMap.det_conj, LinearMap.det_toLin', LinearMap.det_toLin', Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _), ← Complex.sq_norm] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (this.trans h.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem eventually_flags (family : True.IsFamily pr) : ∃ c, ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, (∀ g ∈ Metric.closedBall std ε, IsUnit (matOf K g)) ∧
    ∀ A : TubeFamily N pr ε, A.K = K → ∀ (f : Near.Copy.Parts n A.δ) (i) {Y : Type} [Divisors Y] {ρ : Y → P}, Pulls ρ →
      (∀ y, 0 < (A.patches f).G i (ρ y) → dist (A.tubes.data.g (f.h i, ρ y)) std ≤ ε / 2) ∧
      HasFlags c (fun y => (pr (ρ y)).chain.z) (A.W ∘ ρ) {y | 0 < ((A.patches f).G i ∘ ρ) y} (fun y => frameComplexMatrix K (f.h i) * matOf K (A.tubes.data.g (f.h i, ρ y)))
        (MvPolynomial.rename (· ∘ ρ) ((A.patches f).Θ i)) fun b y => (A.u (.inl b)).1 (f.h i, ρ y) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  have U : Tests.Flat.IsUnits fun p => (pr p).chain := ⟨family.chains.2, family.chains.3⟩
  obtain ⟨⟨j, V⟩, _, py, good⟩ := And.intro (Near.Copy.Many.isUnits U).exists family.good
  have R : True.Tubes.Planar K pr := ⟨⟨i, hi, bases.rot⟩, U, fun p => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good p)).planar⟩
  refine ⟨2 * lag, (eventually_leaf K (.mk V.1 V.2)).mono fun N leaf => ?_⟩
  filter_upwards [leaf, eventually_all.2 fun a => exists_times V (bases.pair.ne_zero a).1 (bases.pair.ne_zero a).2, Tests.Flat.eventually_fine (n := n), Tests.Flat.eventually_small n (r := 5⁻¹),
    Pole.eventually_unique V, Deep.eventually_deep (n := n) 1, Tests.Flat.eventually_near (eventually_isUnit K), self_mem_nhdsWithin] with ε leaf times fine small unique deep unit (pε : 0 < ε)
  refine ⟨fun _ m => unit m, fun A eK f a Y _ ρ pull => ?_⟩
  subst eK
  obtain ⟨rfl, rfl⟩ : A.t = t ∧ A.l = l := ⟨funext₂ fun a b => by simpa [Tests.Flat.int_apply] using congrFun (A.K.e.injective ((A.bases.pair.left a).trans (bases.pair.left a).symm)) b,
    funext₂ fun a b => by simpa [Tests.Flat.int_apply] using (A.bases.pair.right a (Pi.single b 1)).trans (bases.pair.right a _).symm⟩
  have half := half_le_self pε.le
  let σ y : Near.Copy.Many n P j := (f.h a, ρ y)
  let c y := Tube.view ((σ y).pair pr).chain 1
  let Z := {y | 0 < ((A.patches f).G a ∘ ρ) y}
  have pulls : Pulls σ := fun _ c => pull (c.2 _)
  have ez y : (c y).z = (pr (ρ y)).chain.z := Tube.view_z.trans (Chain.smul_z ..)
  have inside {y} (m : y ∈ Z) : 0 < A.tubes.e (f.h a, ρ y) ∧ 0 < A.tubes.data.m (f.h a, ρ y) := lt_min_iff.1 m
  have label {y} (m : y ∈ Z) : letI g := A.tubes.data.g (f.h a, ρ y)
      (∃ A B E, Deep.Sits (c y) (ε / 2) g A B E) ∧ ∀ b, Patch.InPatch (c y) ε b → g = Deep.labelOf b ∧ Patch.HasCells b N fun i => 𝔸.finite (Tube.diag (Pi.single i 1)) := by
    have := A.tubes.data.labelled _ (inside m).1
    generalize A.tubes.data.g (f.h a, ρ y) = g at this
    obtain ⟨z, d, s, -, -⟩ | ⟨h, cells, -⟩ := this
    exacts [⟨⟨_, _, _, .sharp z d s⟩, fun _ h => absurd z h.1.z_pos.ne'⟩, ⟨⟨_, _, _, .blurred h⟩, fun _ k => by cases (h.mono half).unique k small; exact ⟨rfl, cells⟩⟩]
  have close y (m : y ∈ Z) : dist (A.tubes.data.g (f.h a, ρ y)) std ≤ ε / 2 := let ⟨_, _, _, s⟩ := (label m).1; s.dist_le
  have ball y (m : y ∈ Z) (z : 0 < (c y).z) : ∃ x b, Patch.InPatch (c y) ε b ∧ Patch.Represents A.K b.toBallForms x ∧ A.W (ρ y) ≤ (c y).z * -Real.log (Patch.rho b) ∧
      ((c y).z < A.W (ρ y) → ‖yAt x‖ ≤ Patch.rho b * Real.exp (-(2 * (A.W (ρ y) / (c y).z)))) := by
    obtain ⟨e, -⟩ | ⟨h, r, le, edge⟩ := A.timed.edge _ (inside m).1
    exacts [absurd e z.ne', ⟨_, _, h, r, (max_le_iff.1 le).2, by simp only [inv_one, one_mul, one_add_one_eq_two] at edge; exact edge (inside m).2⟩]
  choose! pt ball using ball
  choose Y₁ X₁ Y₂ X₂ convex times using times
  obtain ⟨logs, leaf⟩ := leaf pulls Z (A.W ∘ ρ) pt fun y m z => (ball y m z).imp fun b h => ⟨h.1, ((label m).2 b h.1).2, h.2.1⟩
  obtain ⟨⟨L, near⟩, L', infinite⟩ := And.intro A.real.close A.tubes.data.infinite
  have rim : IsRim A.K A.t A.l c (A.W ∘ ρ) Z (fun y => frameComplexMatrix A.K (f.h a) * matOf A.K (A.tubes.data.g (f.h a, ρ y))) (frameComplexMatrix A.K (f.h a)) (fun s y => (A.u s).1 (f.h a, ρ y)) pt ε (L * (f.h a).size ^ A.j + L') := by
    replace near y := max_le_iff.1 (near (f.h a, ρ y))
    simp only [← ez] at near
    refine ⟨fun m => ?_, fun {y} m z => ?_, fun {y} m z => ?_, fun {y} m z => ?_, fun s => let ⟨C, le⟩ := A.timed.small s; ⟨C * (f.h a).size ^ A.j, fun y => by rw [ez, mul_assoc]; exact le _⟩⟩
    · obtain ⟨_, _, -, e⟩ := A.tubes.finds
      have := e ▸ (inside m).1
      simp [Pole.cutOff] at this; exact this.2
    · obtain ⟨-, d, s, le, x, x', twice⟩ | ⟨h, -⟩ := A.timed.edge _ (inside m).1
      swap; exact absurd z h.1.z_pos.ne'
      obtain ⟨_, _, _, sits⟩ := (label m).1
      have time := (unique (p := σ y) (sits.mono half) (.sharp z d s)).1 ▸ A.timed.times _ (inside m).1 z
      have := near y
      simp only [z, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [this.1, this.2] at time
      exact ⟨_, _, _, _, .sharp z d s, (max_le_iff.1 le).2, time.1, time.2, x, x', twice (inside m).2⟩
    all_goals obtain ⟨b, h, r, le, edge⟩ := ball y m z
    · have := infinite (f.h a, ρ y) b h
      rw [show (Near.Copy.Many.pair (j := A.j) pr (f.h a, ρ y)).chain.z = (c y).z from Tube.view_z.symm] at this
      refine ⟨b, h, r, max_le le (by simpa using (deep (.blurred h)).le), edge, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [abs_le.1 this.1, abs_le.1 this.2, abs_le.1 (near y).1, abs_le.1 (near y).2]
    · exact ⟨by rw [((label m).2 b h).1, matOf_eq (g := Deep.labelOf b) r.pos], fun s => ez y ▸ A.real.values s _ _ b _ ⟨h, ((label m).2 b h).2, r⟩⟩
  have frame : IsUnit (frameComplexMatrix A.K (f.h a)) := .of_mul_eq_one_right _ R.back_mul_fore_eq_one
  obtain ⟨C, clock⟩ := rim.exists_hasLocalFlagEstimates_edge (Y := (Y₁ · ∘ σ)) (X := (X₁ · ∘ σ)) (Y' := (Y₂ · ∘ σ)) (X' := (X₂ · ∘ σ)) bases.pair fine (fun y m => frame.mul (unit ((close y m).trans half)))
    fun i => (times i).mono fun _ h _ _ _ _ _ s => h s
  have copy : Pulls (P := Near.Copy.Many n P A.j) fun y => (f.h a, ρ y) := fun _ c => pull (c.2 _)
  have flags := clock.nonempty ((pull (Near.Copy.convex_z U)).congr fun y => (ez y).symm) (fun _ => Chain.z_nonneg _)
    (fun s => divisor_pull copy (Near.Copy.isWhole.div.1 (A.u s).2))
    (fun i => ⟨pulls (convex i).1, pulls (convex i).2.1, pulls (convex i).2.2.1, pulls (convex i).2.2.2⟩) (fun a b s => by
      obtain ⟨V, d, e⟩ := logs (a, b, s)
      refine ⟨_, d.const_mul (2 : ℕ), fun y ⟨m, z⟩ => ?_⟩
      obtain ⟨_, h, r, -⟩ := ball y m z
      rw [e y m z, mul_div_assoc, mul_div_cancel_left₀ _ z.ne', Real.exp_nat_mul, Real.exp_log (norm_pos_iff.2 ((r.tame h.1).alpha_ne _ (probe_ne_zero₂ _))), Patch.Sheet.alphaAt_test_vector])
    ⟨pt, leaf, _, frame, fun _ => ⟨rfl, rfl⟩⟩
  rw [funext ez] at flags
  refine ⟨close, ?_⟩
  convert flags using 1
  exact (MvPolynomial.rename_rename ..).trans (rename_thom ..)

end FormsAsCovers.Summit.Height
