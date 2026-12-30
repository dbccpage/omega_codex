import Gln.GaussianModel.Cohomology.Window.Point
import Gln.GaussianModel.Cohomology.Window.Complete.Signs
import Gln.GaussianModel.Cohomology.Window.Complete.Corner
import Gln.GaussianModel.Cohomology.Window.Complete.Commutant
import Gln.GaussianModel.Cohomology.Variety.Ample

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function Filter GaussianFoundations.Laurent
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {B : Type} [Ring B] [Algebra k B]

theorem allRanks (R : Type) [OpField R] : AllRanks R := fun _ h => let ⟨e, _, q⟩ := GaussianFoundations.Laurent.exists_idempotent (R := R) h.1 h.2; ⟨e, q⟩

structure Full (R : Type) [Ring R] [Norm R] [Neumann R] : Prop where
  allRanks : AllRanks R
  pairing (k : Type) [Field k] [Algebra k R] : ∃ P : Pairing k R R R, ∀ (X : Variety k) [X.Projective] (x : ClassSpace X R), ClassSpace.map P.right x = x

theorem full (R : Type) [OpField R] : Full R := ⟨allRanks R, fun k _ _ => ⟨.sites k R, fun _ _ => ClassSpace.map_sites_right⟩⟩

theorem exists_difference (W : Window X B) (ε : B →ₐ[k] k) : ∃ W' : Window X (Fin 3 → B), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], AllRanks R →
    ∀ x y : ClassSpace X R, W.Reach 2⁻¹ x → W.Reach 2⁻¹ y → ∃ ρ : _ →ₐ[k] R, W'.Regular ρ 1 ∧ W'.cl ρ 1 = x - y := by
  have ex (i : Fin 3) : ∃ ψ : B →ₙₐ[k] Fin 3 → B, ∀ b, ψ b = Pi.single i b :=
    ⟨{ LinearMap.single k (fun _ : Fin 3 => B) i with map_zero' := Pi.single_zero i, map_mul' := Pi.single_mul (α := fun _ => B) i }, fun _ => rfl⟩
  choose ψ val using ex
  let d := (Piece.test (ψ 0) W.test).add (Piece.test (ψ 1) W.test)
  refine ⟨⟨d, W.terms ⊕ W.terms, Sum.elim W.weight (-W.weight), Sum.elim W.twist W.twist, Sum.elim (fun j => Piece.matrix (ψ 0) (W.kernel j)) fun j => Piece.matrix (ψ 1) (W.kernel j),
    Sum.rec (fun j => Piece.isKernel (fun _ _ _ _ r => (Test.regular_add.1 r).1) (W.isKernel j)) fun j => Piece.isKernel (fun _ _ _ _ r => (Test.regular_add.1 r).2) (W.isKernel j)⟩, ?_⟩
  rintro R _ _ _ _ all _ _ ⟨U, _, _, reg, l, rfl⟩ ⟨U', _, _, reg', l', rfl⟩
  obtain ⟨e, he⟩ := all (1 - (rdim R U + rdim R U')) ⟨by linarith, sub_le_self _ (add_nonneg realModuleDim_nonneg realModuleDim_nonneg)⟩
  obtain ⟨O, _, _, dim⟩ : ∃ (O : WindowAlgebraModule k R B) (_ : Module.Finite R O) (_ : Module.Projective R O), rdim R O = ‖e‖ :=
    ⟨.ideal ((Algebra.ofId k R).comp ε) e fun _ => (Algebra.commutes ..).symm, inferInstance, inferInstance, realDim_span_singleton e⟩
  obtain ⟨V, fin, proj, rfl, rfl, rfl⟩ : ∃ V : Fin 3 → WindowAlgebraModule k R B, (∀ i, Module.Finite R (V i)) ∧ (∀ i, Module.Projective R (V i)) ∧ V 0 = U ∧ V 1 = U' ∧ V 2 = O :=
    ⟨![U, U', O], fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption, rfl, rfl, rfl⟩
  obtain ⟨T, _, _, one, piece⟩ : ∃ (T : WindowAlgebraModule k R (Fin 3 → B)) (_ : Module.Finite R T) (_ : Module.Projective R T), rdim R T = 1 ∧ ∀ j, ∃ i p, Piece.IsCornerOf (ψ j) T (V j) i p := by
    have fin : Module.Finite R (∀ i, V i) := inferInstance
    have proj : Module.Projective R (∀ i, V i) := inferInstance
    let a (b : Fin 3 → B) : (∀ i, V i) →ₗ[R] ∀ i, V i := .pi fun i => (V i).act (b i) ∘ₗ .proj i
    refine ⟨⟨∀ i, V i, ⟨⟨a, fun _ _ => by ext; simp [a]⟩, fun _ _ => by ext; simp [a]⟩, fun _ => funext fun i => (V i).act_one _, fun _ _ _ => funext fun i => (V i).act_mul ..⟩,
      fin, proj, (realModuleDim_pi (V ·)).trans (by rw [Fin.sum_univ_three]; linarith),
      fun j => ⟨.single R (V ·) j, LinearMap.proj (φ := (V ·)) j, Pi.single_eq_same (M := (V ·)) j, fun b v => funext fun i => ?_⟩⟩
    change (V i).act (ψ j b i) (v i) = Pi.single (M := (V ·)) j ((V j).act b (v j)) i
    obtain rfl | n := eq_or_ne i j
    exacts [by simp [val], by simp [val, n]]
  choose i p h using piece
  obtain ⟨ρ, t, c, idem, f, hom, bij⟩ := T.exists_ideal one.le (ε.comp (Pi.evalAlgHom k _ 0))
  obtain rfl : 1 = t := sub_eq_zero.1 (Neumann.eq_zero (by rw [Neumann.one_sub idem, ← realDim_span_singleton t, realModuleDim_congr (.ofBijective f bij), one, sub_self]))
  refine ⟨ρ, ⟨c, (Test.regular_congr hom bij).2 (Test.regular_add.2 ⟨(h 0).regular.2 reg, (h 1).regular.2 reg'⟩)⟩, ?_⟩
  have cl (j) (u : FormMatrixWithCoefficients X B) : ((Piece.matrix (ψ j) u).rep T).cl = (u.rep (V j)).cl := let ⟨F, b⟩ := (h j).exists_hom u; (Rep.like_of_bijective F b).cl.symm
  rw [cl_def _ c, clMod_congr hom bij, sub_eq_add_neg]
  refine (Fintype.sum_sum_type _).trans (congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_neg_distrib ..)))
  · exact congrArg (fun z => W.weight j • ClassSpace.twist (W.twist j) z) (cl 0 _)
  · exact (neg_smul (W.weight j) _).trans (congrArg (fun z => -(W.weight j • ClassSpace.twist (W.twist j) z)) (cl 1 _))

variable [X.IsSmooth]

theorem Long.exists_rep {σ : Type} [Fintype σ] [LinearOrder σ] {S : X.System σ} {n : ℕ} (L : Long S n) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], Full R → ∀ x : ClassSpace X R, ‖x‖ ≤ ε →
      ∃ (ρ : Ray.Alg S n →ₐ[k] R) (t : R), t * t = t ∧ L.window.Regular ρ t ∧ L.window.cl ρ t = c • 1 + x := by
  obtain ⟨c, p, ε, q, h⟩ := L.exists_reach
  refine ⟨c, p, ε, q, fun R _ _ _ _ full x l => ?_⟩
  obtain ⟨P, e⟩ := full.pairing k
  obtain ⟨V, _, _, reg, l, cl⟩ := h R R R P full.allRanks x l
  obtain ⟨ρ, t, c, idem, f, hom, bij⟩ := V.exists_ideal (by linarith) (Ray.nonempty_scalar L.pos).some
  exact ⟨ρ, t, idem, ⟨c, (Test.regular_congr hom bij).2 reg⟩, by rw [cl_def _ c, clMod_congr hom bij, cl, e]⟩

variable (X)

theorem exists_wild_complete : ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (W : Window X B), ∃ ε > (0 : ℝ),
    ∀ (F R N : Type) [Ring F] [Algebra k F] [Norm F] [Neumann F] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k F R N),
      AllRanks F → ∀ x : ClassSpace X R, ‖x‖ ≤ ε → ∃ ρ : B →ₐ[k] N, W.Regular ρ 1 ∧ W.cl ρ 1 = ClassSpace.map P.right x := by
  obtain ⟨h, very⟩ := X.exists_veryAmple
  obtain ⟨m, s, span⟩ := X.exists_span_deg h
  obtain ⟨_, T, rfl⟩ := very.generated.exists_fin
  let S : X.System (Fin m) := ⟨T.deg, s, fun i => span.le (Submodule.subset_span ⟨i, rfl⟩),
    T.irr_le.trans (Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.span_le_restrictScalars k X.A _ (span.ge (T.mem i)))))⟩
  obtain ⟨n, L⟩ := (eventually_long (S := S) very span).exists
  obtain ⟨c, -, ε, pos, reach⟩ := L.exists_reach
  obtain ⟨W, h⟩ := L.window.exists_difference (Ray.nonempty_scalar L.pos).some
  exact ⟨_, _, _, inferInstance, W, ε, pos, fun F R N _ _ _ _ _ _ _ _ _ _ _ _ P all x l => by
    simpa using h N (all.map P.left) _ _ (reach F R N P all x l) (reach F R N P all 0 (by simpa using pos.le))⟩

theorem exists_complete : ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B) (W : Window X B), ∃ ε > (0 : ℝ),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], Full R → ∀ x : ClassSpace X R, ‖x‖ ≤ ε → ∃ ρ : B →ₐ[k] R, W.Regular ρ 1 ∧ W.cl ρ 1 = x :=
  let ⟨B, _, _, f, W, ε, pos, h⟩ := exists_wild_complete X
  ⟨B, _, _, f, W, ε, pos, fun R _ _ _ _ full x l => let ⟨P, e⟩ := full.pairing k; by simpa only [e] using h R R R P full.allRanks x l⟩

end GaussianCohomology.Window
