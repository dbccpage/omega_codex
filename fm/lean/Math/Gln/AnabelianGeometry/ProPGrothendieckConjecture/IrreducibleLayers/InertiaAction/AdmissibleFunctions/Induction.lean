import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ]
theorem exists_openNormalSubgroup_subset_of_mem_nhds_one {s : Set Γ} (h : s ∈ 𝓝 1) : ∃ V : OpenNormalSubgroup Γ, (V : Set Γ) ⊆ s :=
  let ⟨_, a, b, c⟩ := mem_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c).imp fun _ o => o.trans a
theorem k1_ind {W : Type} [Zero W] [TopologicalSpace W] (U : OpenSubgroup Γ) {f : Γ → W} (h : ContinuousOn f U) : Continuous ((U : Set Γ).indicator f) := continuous_iff_continuousAt.2 fun x => by
  by_cases o : x ∈ (U : Set Γ)
  · exact (h.continuousAt (U.isOpen.mem_nhds o)).congr (eventually_of_mem (U.isOpen.mem_nhds o) fun y m => (Set.indicator_of_mem m _).symm)
  · exact continuousAt_const.congr (eventually_of_mem (U.isClosed.isOpen_compl.mem_nhds o) fun y m => (Set.indicator_of_notMem m _).symm)
theorem k1_rep {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℚ_[p] W] [T2Space W] (S : Submodule ℚ_[p] (Γ → W)) [FiniteDimensional ℚ_[p] S]
    (c : ∀ F ∈ S, Continuous F) (t : ∀ x, ∀ F ∈ S, (F <| · * x) ∈ S) : ∃ (n : ℕ) (b : Basis (Fin n) ℚ_[p] S) (τ : Γ →* End ℚ_[p] S) (r : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]), Continuous r ∧
      ∀ x, r x = LinearMap.toMatrix b b (τ x) ∧ ∀ F y, (τ x F).1 y = F.1 (y * x) := by
  let b := finBasis ℚ_[p] S
  let τ : Γ →* End ℚ_[p] S := ⟨⟨fun x => (LinearMap.funLeft _ _ (· * x)).restrict (t x), by ext; simp⟩, fun x y => by ext F z; exact congrArg F.1 (mul_assoc ..).symm⟩
  refine ⟨_, b, τ, (LinearMap.toMatrixAlgEquiv b : _ →* _).comp τ, continuous_matrix fun i k => ?_, fun x => ⟨rfl, fun _ _ => rfl⟩⟩
  have := (b.coord i).continuous_of_finiteDimensional.comp (f := fun x => τ x (b k)) ((continuous_pi fun y => (c _ (b k).2).comp (continuous_const_mul y)).subtype_mk _)
  exact this.congr fun x => (LinearMap.toMatrixAlgEquiv_apply b _ _ _).symm
omit [Pf Γ] in
theorem k1_co {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Γ → Matrix ι ι ℚ_[p]} (g : IsOpenSubgroupRepresentation ρ) (i k : ι) {f : Γ → ℂ_[p]} (e : f =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)) : f ∈ MatrixCoefficientGerms p Γ := by
  obtain ⟨U, a, b, c⟩ := g
  let E := Fintype.equivFin ι
  exact Submodule.subset_span ⟨_, fun e => reindex E E (ρ e), E i, E k, ⟨U, (continuous_id.matrix_reindex E E).comp_continuousOn a, by simp [b], fun x m y o => by simp [c x m y o]⟩, by simpa using e⟩
omit [Pf Γ] in
theorem k1_g1 (m : ℕ) : IsOpenSubgroupRepresentation fun _ : Γ => (1 : Matrix (Fin m) (Fin m) ℚ_[p]) := ⟨⊤, continuousOn_const, rfl, by simp⟩
theorem k1_alg : 1 ∈ MatrixCoefficientGerms p Γ ∧ ∀ f ∈ MatrixCoefficientGerms p Γ, (f ·⁻¹) ∈ MatrixCoefficientGerms p Γ ∧ (∀ h, h =ᶠ[𝓝 1] f → h ∈ MatrixCoefficientGerms p Γ) ∧ ∀ h ∈ MatrixCoefficientGerms p Γ, f * h ∈ MatrixCoefficientGerms p Γ := by
  refine ⟨k1_co (k1_g1 1) 0 0 (.of_forall fun _ => by simp), fun f m => ⟨?_, fun h e => ?_, fun h o => ?_⟩⟩
  · refine (Submodule.span_le (p := (MatrixCoefficientGerms p Γ).comap (LinearMap.funLeft _ _ (·⁻¹)))).2 ?_ m
    rintro f ⟨n, ρ, i, k, ⟨U, a, b, c⟩, e⟩
    exact k1_co (ρ := fun x => (ρ x⁻¹)ᵀ) ⟨U, continuous_id.matrix_transpose.comp_continuousOn (a.comp continuous_inv.continuousOn fun x => inv_mem), by simp [b],
      fun x m y o => by simp [c _ (inv_mem o) _ (inv_mem m)]⟩ k i ((continuous_inv.tendsto' 1 1 inv_one).eventually e)
  · simpa using add_mem (k1_co (k1_g1 2) 0 1 (f := h - f) (e.mono fun x o => by simp [o])) m
  · refine (Submodule.span_le (p := MatrixCoefficientGerms p Γ)).2 ?_ ((Submodule.span_mul_span (R := ℂ_[p]) (A := Γ → ℂ_[p]) _ _).le (Submodule.mul_mem_mul m o))
    rintro _ ⟨f, ⟨n, ρ, i, k, ⟨U, a, b, c⟩, e⟩, f', ⟨n', ρ', i', k', ⟨U', a', b', c'⟩, e'⟩, rfl⟩
    refine k1_co (ρ := fun x => ρ x ⊗ₖ ρ' x) ⟨U ⊓ U', continuousOn_pi.2 fun s => continuousOn_pi.2 fun t => ?_, by simp [b, b'],
      fun x m y o => by simp only [c _ m.1 _ o.1, c' _ m.2 _ o.2, mul_kronecker_mul]⟩ (i, i') (k, k') ((e.and e').mono fun x o => by simp [o.1, o.2])
    exact ((continuousOn_pi.1 (continuousOn_pi.1 a s.1) t.1).mono fun _ m => m.1).mul ((continuousOn_pi.1 (continuousOn_pi.1 a' s.2) t.2).mono fun _ m => m.2)
theorem k1_fin {f : Γ → ℂ_[p]} (m : f ∈ MatrixCoefficientGerms p Γ) : ∃ (U : OpenSubgroup Γ) (S : Submodule ℚ_[p] (Γ → ℂ_[p])), FiniteDimensional ℚ_[p] S ∧ ContinuousOn f U ∧ ∀ u ∈ U, ∃ h ∈ S, ∀ y ∈ U, f (y * u) = h y := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨n, ρ, i, k, ⟨U, a, b, c⟩, e⟩ := m
    obtain ⟨V, w⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one (e.and U.mem_nhds_one)
    refine ⟨V.1, .span _ (Set.range fun l y => algebraMap ℚ_[p] ℂ_[p] (ρ y i l)), .span_of_finite _ (Set.finite_range _),
      ((continuous_algebraMap _ _).comp_continuousOn ((continuousOn_pi.1 (continuousOn_pi.1 a i) k).mono fun _ o => (w o).2)).congr fun _ o => (w o).1,
      fun u o => ⟨_, sum_mem (t := Finset.univ) fun l _ => Submodule.smul_mem _ (ρ u l k) (Submodule.subset_span ⟨l, rfl⟩), fun y s => ?_⟩⟩
    simp [(w (mul_mem s o)).1, c _ (w s).2 _ (w o).2, mul_apply, Algebra.smul_def, mul_comm]
  | zero => exact ⟨⊤, ⊥, inferInstance, continuousOn_const, fun _ _ => ⟨0, rfl, fun _ _ => rfl⟩⟩
  | add f g _ _ i j =>
    obtain ⟨U, S, _, a, b⟩ := i
    obtain ⟨U', S', _, a', b'⟩ := j
    refine ⟨U ⊓ U', S ⊔ S', inferInstance, (a.mono fun _ m => m.1).add (a'.mono fun _ m => m.2), fun u o => ?_⟩
    obtain ⟨h, c, d⟩ := b u o.1
    obtain ⟨h', c', d'⟩ := b' u o.2
    exact ⟨_, Submodule.add_mem_sup c c', fun y s => congrArg₂ (· + ·) (d y s.1) (d' y s.2)⟩
  | smul z f _ i =>
    obtain ⟨U, S, _, a, b⟩ := i
    refine ⟨U, S.map (z • LinearMap.id), inferInstance, a.const_smul z, fun u o => ?_⟩
    obtain ⟨h, c, d⟩ := b u o
    exact ⟨_, ⟨h, c, rfl⟩, fun y s => congrArg (z • ·) (d y s)⟩
theorem k1_fd {V : OpenSubgroup Γ} {S : Submodule ℚ_[p] (Γ → ℂ_[p])} [FiniteDimensional ℚ_[p] S] {f F : Γ → ℂ_[p]} (b : ∀ u ∈ V, ∃ h ∈ S, ∀ y ∈ V, f (y * u) = h y) (F1 : ∀ y ∈ V, F y = f y) (F0 : ∀ y ∉ V, F y = 0) :
    FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range fun g y => F (y * g))) := by
  classical
  let I : Γ → End ℚ_[p] (Γ → ℂ_[p]) := fun t => .pi fun y => if y * t ∈ V then .proj (y * t) else 0
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ c : Γ ⧸ V.toSubgroup, S.map (I c.out)) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
  obtain ⟨h, c, d⟩ := b _ (inv_mem u.2)
  refine Submodule.mem_iSup_of_mem (g : Γ ⧸ V.toSubgroup) ⟨h, c, funext fun y => ?_⟩
  simp only [e, I, LinearMap.pi_apply, ← mul_assoc]
  split_ifs with o
  · rw [F1 _ ((mul_mem_cancel_right u.2).1 o), LinearMap.proj_apply, ← d _ o, mul_inv_cancel_right]
  · exact (F0 _ (mt (mul_mem · u.2) o)).symm
theorem k1_ex {F : Γ → ℂ_[p]} (cF : Continuous F) (_ : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range fun g y => F (y * g)))) : ∃ (k : ℕ) (r : Γ →* Matrix (Fin k) (Fin k) ℚ_[p]) (c : Fin k → Fin k → ℂ_[p]), Continuous r ∧
    (∀ x, (∀ y g, F (y * x * g) = F (y * g)) → r x = 1) ∧ F = ∑ i, ∑ l, c i l • fun e => algebraMap ℚ_[p] ℂ_[p] (r e i l) := by
  let T := Submodule.span ℚ_[p] (Set.range fun g y => F (y * g))
  obtain ⟨k, β, τ, r, cr, hr⟩ := k1_rep T (fun G o => (Submodule.span_le (p := continuousSubmodule ..)).2 (by rintro _ ⟨g, rfl⟩; exact cF.comp (continuous_mul_const g)) o)
    fun x => (Submodule.span_le (p := T.comap (LinearMap.funLeft _ _ (· * x)))).2 (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨x * g, funext fun y => congrArg F (mul_assoc ..).symm⟩)
  let G : T := ⟨F, Submodule.subset_span ⟨1, by simp⟩⟩
  refine ⟨k, r, fun i l => β.repr G l • (β i).1 1, cr, fun x o => ?_, funext fun x => ?_⟩
  · rw [(hr x).1, ← LinearMap.toMatrix_one β]
    refine congrArg _ (LinearMap.ext fun G => Subtype.ext (funext fun y => ((hr x).2 G y).trans ?_))
    exact (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.proj (y * x) : (Γ → ℂ_[p]) →ₗ[ℚ_[p]] ℂ_[p]) (LinearMap.proj y))).2 (by rintro _ ⟨g, rfl⟩; exact o y g) G.2
  have := (hr x).2 G 1
  rw [← β.sum_repr (τ x G), ← LinearMap.toMatrix_mulVec_repr β β, ← (hr x).1, one_mul] at this
  refine this.symm.trans ?_
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, mulVec, dotProduct, Finset.sum_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_smul, Algebra.smul_def, mul_comm]
theorem mem_span_matrix_coefficient_germs (J : Subgroup Γ) (n : J.Normal) (f : Γ → ℂ_[p]) (m : f ∈ MatrixCoefficientGerms p Γ) (s : IsLocallyInvariantUnder J f) : f ∈ Submodule.span ℂ_[p] {h | ∃ (m : ℕ) (ρ : Γ →* Matrix (Fin m) (Fin m) ℚ_[p]) (i k : _), Continuous ρ ∧
    (∀ᶠ x in 𝓝 1, x ∈ J → ρ x = 1) ∧ h =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)} := by
  obtain ⟨U, S, _, a, b⟩ := k1_fin m
  obtain ⟨s1, t1, s2, t2, s⟩ := mem_nhds_prod_iff.1 s
  obtain ⟨V, w⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one (inter_mem (inter_mem t1 t2) U.mem_nhds_one)
  obtain ⟨F, hF⟩ : ∃ F, F = (V.1 : Set Γ).indicator f := ⟨_, rfl⟩
  have F1 : ∀ y ∈ V.1, F y = f y := fun y o => hF ▸ Set.indicator_of_mem o _
  have F0 : ∀ y ∉ V.1, F y = 0 := fun y o => hF ▸ Set.indicator_of_notMem o _
  obtain ⟨k, r, c, cr, tr, e⟩ := k1_ex (F := F) (hF ▸ k1_ind V.1 (a.mono fun _ o => (w o).2)) (k1_fd (fun u o => (b u (w o).2).imp fun _ i => ⟨i.1, fun y l => i.2 y (w l).2⟩) F1 F0)
  replace tr : ∀ᶠ x in 𝓝 1, x ∈ J → r x = 1 := eventually_of_mem V.1.mem_nhds_one fun x o j => tr x fun y g => by
    have v : g⁻¹ * x * g ∈ V.1 := V.isNormal'.conj_mem' x o g
    rw [show y * x * g = y * g * (g⁻¹ * x * g) by group]
    by_cases l : y * g ∈ V.1
    · rw [F1 _ l, F1 _ (mul_mem l v)]
      exact s (Set.mk_mem_prod (w l).1.1 (w v).1.2) (n.conj_mem' x j g)
    · rw [F0 _ l, F0 _ (mt (mul_mem_cancel_right v).1 l)]
  rw [← sub_add_cancel f F]
  refine add_mem (Submodule.subset_span ⟨2, 1, 0, 1, continuous_const, .of_forall fun _ _ => rfl, eventually_of_mem V.1.mem_nhds_one fun x o => (sub_eq_zero.2 (F1 x o).symm).trans (map_zero _).symm⟩) ?_
  rw [e]
  exact sum_mem fun i _ => sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, r, i, l, cr, tr, .rfl⟩)
theorem k1_up (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]) (g : IsOpenSubgroupRepresentation ρ) : ∃ (k : ℕ) (r : Γ →* Matrix (Fin k) (Fin k) ℚ_[p]) (A : Matrix (Fin k) (Fin m) ℚ_[p]) (B : Matrix (Fin m) (Fin k) ℚ_[p]),
    Continuous r ∧ B * A = 1 ∧ ∀ᶠ e in 𝓝 1, A * ρ e = r e * A ∧ ρ e * B = B * r e := by
  classical
  obtain ⟨U, a, b, c⟩ := g
  let S : Submodule ℚ_[p] (Γ → Fin m → ℚ_[p]) := ⟨⟨⟨{F | Continuous F ∧ ∀ u ∈ U, ∀ y, F (u * y) = ρ u *ᵥ F y}, fun i j => ⟨i.1.add j.1, fun u o y => by simp [i.2 u o, j.2 u o, mulVec_add]⟩⟩,
    continuous_const, by simp⟩, fun z F i => ⟨i.1.const_smul z, fun u o y => by simp [i.2 u o, mulVec_smul]⟩⟩
  have : FiniteDimensional ℚ_[p] S := .of_injective (LinearMap.funLeft _ _ (fun c : Γ ⧸ U.toSubgroup => c.out⁻¹) ∘ₗ S.subtype) ((injective_iff_map_eq_zero _).2 fun F e => Subtype.ext (funext fun y => by
    obtain ⟨u, d⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup y⁻¹
    have := F.2.2 u u.2 ((y⁻¹ : Γ) : Γ ⧸ U.toSubgroup).out⁻¹
    rw [show F.1 (Quotient.out _)⁻¹ = 0 from congrFun e _, d] at this
    simpa using this))
  obtain ⟨k, β, τ, r, cr, hr⟩ := k1_rep S (fun F o => o.1) fun x F o => ⟨o.1.comp (continuous_mul_const x), fun u i y => by simp only [mul_assoc, o.2 u i]⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (U : Set Γ).indicator ρ := ⟨_, rfl⟩
  have R1 : ∀ y ∈ U, R y = ρ y := fun y o => hR ▸ Set.indicator_of_mem o _
  have R0 : ∀ y ∉ U, R y = 0 := fun y o => hR ▸ Set.indicator_of_notMem o _
  have R2 : ∀ u ∈ U, ∀ y, R (u * y) = ρ u * R y ∧ R (y * u) = R y * ρ u := fun u o y => by
    by_cases l : y ∈ U
    · rw [R1 _ l, R1 _ (mul_mem l o), R1 _ (mul_mem o l), c _ l _ o, c _ o _ l]; exact ⟨rfl, rfl⟩
    · simp [R0 _ l, R0 _ (mt (mul_mem_cancel_right o).1 l), R0 _ (mt (mul_mem_cancel_left o).1 l)]
  let A : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] S := (LinearMap.pi fun y => toLin' (R y)).codRestrict S fun v => ⟨(hR ▸ k1_ind U a : Continuous R).matrix_mulVec continuous_const, fun u o y => by simp [(R2 u o y).1]⟩
  let B : S →ₗ[ℚ_[p]] (Fin m → ℚ_[p]) := .proj 1 ∘ₗ S.subtype
  let e := Pi.basisFun ℚ_[p] (Fin m)
  have d (M) : M = LinearMap.toMatrix e e (toLin' M) := by simp [e]
  refine ⟨k, r, LinearMap.toMatrix e β A, LinearMap.toMatrix β e B, cr, ?_, eventually_of_mem U.mem_nhds_one fun x o => ?_⟩
  · rw [← LinearMap.toMatrix_comp, d 1]
    exact congrArg _ (LinearMap.ext fun v => show toLin' (R 1) v = _ by rw [R1 1 (one_mem _), b])
  rw [d (ρ x), (hr x).1]
  simp only [← LinearMap.toMatrix_comp]
  exact ⟨congrArg _ (LinearMap.ext fun v => Subtype.ext (funext fun y => Eq.symm (((hr x).2 _ y).trans (show R _ *ᵥ v = R y *ᵥ ρ x *ᵥ v by rw [(R2 x o y).2, mulVec_mulVec])))),
    congrArg _ (LinearMap.ext fun F => Eq.symm (((hr x).2 F 1).trans ((congrArg F.1 (by simp)).trans (F.2.2 x o 1))))⟩
theorem k1_holds : K1 := by
  refine fun p _ Γ _ _ _ => ⟨k1_alg, mem_span_matrix_coefficient_germs, k1_up, fun B _ _ _ q c => ?_⟩
  have t := c.tendsto' 1 1 (map_one q)
  have g {m} {ρ : B → Matrix (Fin m) (Fin m) ℚ_[p]} : IsOpenSubgroupRepresentation ρ → IsOpenSubgroupRepresentation (ρ ∘ q) := fun ⟨U, a, b, d⟩ => ⟨U.comap q c, a.comp c.continuousOn fun _ o => o, by simp [b], fun x i y j => by simp [d _ i _ j]⟩
  have k : ∀ f ∈ MatrixCoefficientGerms p B, f ∘ q ∈ MatrixCoefficientGerms p Γ := (Submodule.span_le (p := (MatrixCoefficientGerms p Γ).comap (LinearMap.funLeft _ _ q))).2 fun f ⟨_, ρ, i, k, a, e⟩ => k1_co (g a) i k (t.eventually e)
  refine ⟨k, fun ζ ⟨z1, z2, z3, z4⟩ => ⟨z1, fun f e => z2 _ (t.eventually e), fun f a h b => z3 _ (k f a) _ (k h b), fun m ρ a => z4 m _ (g a)⟩, fun s f m b => ?_⟩
  replace m := mem_span_matrix_coefficient_germs _ inferInstance f m b
  clear b
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨n, ρ, i, l, a, b, e⟩ := m
    obtain ⟨⟨V, -⟩, w : (V : Set Γ) ⊆ _⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one b
    have r : ∀ v ∈ V, ρ (Function.invFunOn q V (q v)) = ρ v := fun v o => by
      have := w (mul_mem (inv_mem o) (Function.invFunOn_apply_mem (f := q) o)) (by rw [MonoidHom.mem_ker, map_mul, Function.invFunOn_apply_eq (f := q) o, map_inv, inv_mul_cancel])
      rw [← mul_inv_cancel_left v (Function.invFunOn ..), map_mul, this, mul_one]
    have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
    have : (V.toSubgroup.map q).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (V.toSubgroup.index_map_dvd s)⟩
    refine ⟨_, k1_co (ρ := fun y => ρ (Function.invFunOn q V y)) ⟨⟨V.toSubgroup.map q, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.isClosed.isCompact.image c).isClosed⟩, continuousOn_iff_continuous_domRestrict.2
      ((IsQuotientMap.of_surjective_continuous (q.subgroupMap_surjective V.toSubgroup) ((c.comp continuous_subtype_val).subtype_mk _)).continuous_iff.2 ((a.comp continuous_subtype_val).congr fun v => (r v v.2).symm)),
      by simpa using r 1 (one_mem _), ?_⟩ i l .rfl, (e.and V.mem_nhds_one).mono fun x o => o.1.trans (by simp only [Function.comp_apply, r x o.2])⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    simp only [← map_mul q, r x u, r y v, r _ (mul_mem u v), map_mul ρ]
  | zero => exact ⟨0, zero_mem _, .rfl⟩
  | add f g _ _ i j =>
    obtain ⟨h, a, b⟩ := i
    obtain ⟨h', a', b'⟩ := j
    exact ⟨_, add_mem a a', b.add b'⟩
  | smul z f _ i =>
    obtain ⟨h, a, b⟩ := i
    exact ⟨_, Submodule.smul_mem _ z a, b.const_smul z⟩
end ProPGrothendieck.IR.J2
