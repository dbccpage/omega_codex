import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise Matrix
theorem exists_independent_coeffs_avoiding_hypersurfaces {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {N n : ℕ} (T : Finset ℂ_[p]) (M : Fin N → Fin n → Qb p)
    (su : ∀ b : Fin n → Qb p, ∃ a : Fin N → Qb p, (fun j => ∑ i, a i * M i j) = b) {F : Set (MvPolynomial (Fin n) (Qb p))} (c : F.Countable) (z : 0 ∉ F) :
    ∃ a : Fin N → Qb p, LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧ ∀ f ∈ F, MvPolynomial.eval (fun j => ∑ i, a i * M i j) f ≠ 0 := by
  obtain ⟨θ, li, -⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds hp ht N T Set.finite_empty
  have θ0 : ∀ i, θ i ≠ 0 := fun i z => li.ne_zero i (by rw [z, coe_Qb_eq_algebraMap, map_zero])
  let β : MvPolynomial (Fin n) (Qb p) →ₐ[Qb p] MvPolynomial (Fin N) (Qb p) := MvPolynomial.aeval fun j => ∑ i, .X i * .C (θ i) * .C (M i j)
  have e : ∀ (w : Fin N → Qb p) f, MvPolynomial.eval w (β f) = MvPolynomial.eval (fun j => ∑ i, w i * θ i * M i j) f := fun w f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [β]
    | add f g a b => simp only [map_add, a, b]
    | mul_X f j a => rw [map_mul, map_mul, map_mul, a]; simp [β]
  obtain ⟨h, k⟩ := frequently_rational_eval_ne_zero_on_line ((c.image β).union (Set.countable_range MvPolynomial.X)) (by
    rintro (⟨f, m, o⟩ | ⟨i, o⟩)
    · refine z (MvPolynomial.funext (p := f) (q := 0) (fun b => ?_) ▸ m)
      obtain ⟨a, rfl⟩ := su b
      have := e (fun i => a i / θ i) f
      simp only [div_mul_cancel₀ _ (θ0 _)] at this
      rw [← this, o, map_zero, map_zero]
    · exact MvPolynomial.X_ne_zero i o) 0
  obtain ⟨_, ⟨s, rfl⟩, k⟩ := k.exists
  obtain ⟨v, hv⟩ : ∃ v : Fin N → ℚ_[p], (0 + algebraMap ℚ_[p] (Qb p) s • (algebraMap ℚ_[p] (Qb p) ∘ h)) = fun i => algebraMap ℚ_[p] (Qb p) (v i) :=
    ⟨fun i => s * h i, funext fun i => by rw [zero_add, map_mul]; rfl⟩
  rw [hv] at k
  have v0 : ∀ i, v i ≠ 0 := fun i o => k _ (.inr ⟨i, rfl⟩) (by rw [MvPolynomial.eval_X, o, map_zero])
  refine ⟨fun i => algebraMap _ _ (v i) * θ i, ?_, fun f m => (e _ f).symm.trans_ne (k _ (.inl ⟨f, m, rfl⟩))⟩
  convert li.units_smul fun i => Units.mk0 _ ((map_ne_zero (algebraMap ℚ_[p] _)).2 (v0 i)) using 1
  funext i
  exact coe_Qb_mul _ _
theorem admissibleCurveCondition_holds : AdmissibleCurveCondition := by
  classical
  rintro p _ X hp Q _ _ _ _ _ _ A ⟨tg, ⟨rg, bf, nh, -⟩, rk⟩
  refine formInjectivity_statement_holds p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg ?_
  obtain ⟨n, -, g, -, n6, li, sp, -⟩ := u5_b hp tg tg (u := id) ⟨fun l z => ⟨z, id, fun _ _ _ => rfl⟩, ∅, Set.finite_empty, fun s _ μ κ a b l _ =>
    ⟨by rw [(galoisActionAndLayers_holds p X hp _ A tg).2.1 s μ κ a b]; rfl, rfl⟩⟩ rk
  replace bf := eval_basis_ne_zero_of_basePointFree sp bf
  rintro N G T S ⟨Y, hY, hS⟩ sG
  replace sG : ∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range G) := sG
  have lg : ∀ i, A.Lw ⊤ (g i) := fun i => (sp _).2 (subset_span ⟨i, rfl⟩)
  have ls : ∀ b : Fin n → Qb p, A.Lw ⊤ (∑ i, b i • g i) := fun b => (sp _).2 ((mem_span_range_iff_exists_fun _).2 ⟨b, rfl⟩)
  choose M hM using fun i => (mem_span_range_iff_exists_fun (Qb p)).1 ((sp (G i)).1 ((sG _).2 (subset_span ⟨i, rfl⟩)))
  have cm : ∀ a : Fin N → Qb p, ∑ i, a i • G i = ∑ j, (∑ i, a i * M i j) • g j := fun a => by
    simp only [← hM, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  obtain ⟨C, fC, bt⟩ := simple_zeros_off_base_points_of_free_member hp A isOpen_univ li ⟨0, by omega⟩ (fun f => (sp f).2) (fun V _ => (rg V).imp fun _ o => ⟨(sp _).1 o.1, o.2⟩) hY
  obtain ⟨F, c1, c2, fr⟩ := exists_countable_hypersurfaces_derivationValuesFree n fC.countable
  obtain ⟨F', c3, c4, gp⟩ := genericZerosParallelPair_holds p X hp n g g n6 li li
  obtain ⟨a, la, ge⟩ := exists_independent_coeffs_avoiding_hypersurfaces hp A.mp.rc.1 T M (fun b => by
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun (Qb p)).1 ((sG _).1 (ls b))
    refine ⟨a, funext fun j => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun j => ∑ i, a i * M i j - b j) ?_ j)⟩
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← cm, ha, sub_self]) (c1.union c3) fun o => o.elim c2 c4
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Qb p, b = fun j => ∑ i, a i * M i j := ⟨_, rfl⟩
  have ab : ∑ i, a i • G i = ∑ j, b j • g j := hb ▸ cm a
  rw [← hb] at ge
  obtain ⟨⟨m, V, v⟩, y⟩ := bt b (fr b fun f m => ge f (.inl m))
  have ev : ∀ (W : A.P) (h : Fin n → Qb p), X.ev W (∑ i, h i • g i) = ∑ i, h i * X.ev W (g i) := fun W h => (eval_sum_smul_of_mem W.2.1 h fun i => (lg i).2.1 W).2
  have z0 : ∀ j, X.ev (V j) (∑ i, b i • g i) = 0 := fun j => (v.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  refine ⟨a, m, V, la, ab ▸ ⟨good_form_of_zerosSimpleOrLeastOrder v bf, v.2⟩, fun j => ?_, fun j i ji => ?_⟩
  · obtain ⟨i, o⟩ := Function.ne_iff.1 (bf (V j))
    exact hS (y _ (z0 j) i o)
  have ns : (fun k => X.ev (V j) (g k)) ∉ span (Qb p) (Set.range fun (r : Fin 3) k => X.ev (V (i r)) (g k)) := fun o => by
    obtain ⟨r, c, q⟩ := gp b (fun f m => ge f (.inr m)) (fun r => (V (Fin.cons (α := fun _ => Fin m) j i r)).1) (fun _ => g)
      (fun r => ⟨(V _).2.1, .inl rfl, fun k => (lg k).2.1 _, (ev _ b).symm.trans (z0 _)⟩) o
    exact ji ⟨r, (v.2.1 _ _ (conjugate_of_eval_kernel_eq nh sp (pointHyperplane_eq_of_proportional q (bf (V j))))).symm⟩
  obtain ⟨h, -, h1, h2⟩ := exists_rational_dotProduct_of_notMem_span ⊤ (fun _ _ _ => trivial) ns
  exact ⟨_, ls h, (ev _ h).trans_ne h1, fun r => (ev _ h).trans (h2 _ ⟨r, rfl⟩)⟩
end ProPGrothendieck.HyperbolicCurves
