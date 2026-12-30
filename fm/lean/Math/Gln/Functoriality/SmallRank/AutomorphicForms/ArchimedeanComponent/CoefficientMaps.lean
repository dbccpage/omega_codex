import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Arc
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
theorem hom_of_rel {G : Type} [Group G] [TopologicalSpace G] (A A' : URep G)
    (R : Submodule ℂ (WithLp 2 (A.E × A'.E))) (cl : IsClosed (R : Set (WithLp 2 (A.E × A'.E))))
    (inv : ∀ g a a', WithLp.toLp 2 (a, a') ∈ R → WithLp.toLp 2 (A.ρ g a, A'.ρ g a') ∈ R)
    (h1 : ∀ a, WithLp.toLp 2 (a, 0) ∈ R → a = 0) {a a'} (m : WithLp.toLp 2 (a, a') ∈ R) (a0 : a ≠ 0) :
    BoundedIntertwiners A (ur A') (MonoidHom.id G) ≠ ⊥ := fun z => by
  have := cl.completeSpace_coe
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ A.E A'.E
  let B : G → WithLp 2 (A.E × A'.E) →L[ℂ] WithLp 2 (A.E × A'.E) := fun g =>
    e.symm.toContinuousLinearMap ∘L ((ur A).L g).prodMap ((ur A').L g) ∘L e.toContinuousLinearMap
  have c : ∀ g x, R.starProjection (B g x) = B g (R.starProjection x) := fun g =>
    proj_comm R (B g) (fun x hx => inv g x.fst x.snd hx) fun y hy => (Submodule.mem_orthogonal _ _).2 fun x hx => by
      have := hy _ (inv g⁻¹ x.fst x.snd hx)
      rw [WithLp.prod_inner_apply] at this ⊢
      refine Eq.trans ?_ this
      congr 1
      · exact ((ur A).adj g⁻¹ _ _).trans (by rw [inv_inv]; rfl) |>.symm
      · exact ((ur A').adj g⁻¹ _ _).trans (by rw [inv_inv]; rfl) |>.symm
  let i : A.E →L[ℂ] WithLp 2 (A.E × A'.E) := e.symm.toContinuousLinearMap ∘L .inl ℂ _ _
  let T : A.E →L[ℂ] A'.E := .snd ℂ _ _ ∘L e.toContinuousLinearMap ∘L R.starProjection ∘L i
  have hT : T ∈ BoundedIntertwiners A (ur A') (MonoidHom.id G) := fun g u => by
    have : i (A.ρ g u) = B g (i u) := congrArg (fun y => WithLp.toLp 2 (A.ρ g u, y)) (map_zero (A'.ρ g)).symm
    show (R.starProjection (i _)).snd = _
    rw [this, c]; rfl
  have t0 : (R.starProjection (i a)).snd = 0 := DFunLike.congr_fun ((Submodule.mem_bot ℂ).1 (z ▸ hT)) a
  have p := R.starProjection_apply_mem (i a)
  have e1 : R.starProjection (i a) = WithLp.toLp 2 ((R.starProjection (i a)).fst, 0) := by rw [← t0]; rfl
  have p0 : R.starProjection (i a) = 0 := by
    rw [e1] at p; rw [e1, h1 _ p]; rfl
  have := R.sub_starProjection_mem_orthogonal (i a) _ m
  rw [p0, sub_zero, WithLp.prod_inner_apply] at this
  exact a0 (by simpa [i, e] using this)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
theorem pow_bd (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) : ∃ R, 0 < R ∧ ∀ m, ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * R ^ m * m ! := by
  obtain ⟨N, hN, hu⟩ := gr_ex σ u
  obtain ⟨c0, c00, hc⟩ := gr_step σ
  obtain ⟨R, hR, hb⟩ := gr_bd σ X
  have k : ∀ m : ℕ, Gr σ (N + m * c0) ((DL σ X ^ m) u) ∧ ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + c0)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using hc _ (by positivity) _ ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * c0) ≤ (1 + N + c0) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + c0) * (m + 1)) * (‖u‖ * (R * (1 + N + c0)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  exact ⟨_, by positivity, fun m => (k m).2⟩
variable (σ' : URep (GL (Fin n) 𝕜))
theorem exp_eq (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) (v : σ.E) (u' : KFiniteVectorSpace σ') (v' : σ'.E)
    (h : ∀ m, ⟪v, ((DL σ X ^ m) u).1⟫_ℂ = ⟪v', ((DL σ' X ^ m) u').1⟫_ℂ) :
    ⟪v, σ.ρ (matrixExpGL X 1) u.1⟫_ℂ = ⟪v', σ'.ρ (matrixExpGL X 1) u'.1⟫_ℂ := by
  obtain ⟨R, hR, k⟩ := pow_bd σ X u
  obtain ⟨R', hR', k'⟩ := pow_bd σ' X u'
  have b : ∀ (σ : URep (GL (Fin n) 𝕜)) (u : KFiniteVectorSpace σ) (v : σ.E) (r : ℝ), 0 < r → r ≤ R + R' →
      (∀ m, ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * r ^ m * m !) → ∀ m t,
      ‖⟪v, σ.ρ (matrixExpGL X t) ((DL σ X ^ m) u).1⟫_ℂ‖ ≤ ‖v‖ * ‖u‖ * (R + R') ^ m * m ! := fun σ u v r r0 r1 k m t => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, ← mul_assoc ‖u‖]
    exact mul_le_mul_of_nonneg_left ((k m).trans (by gcongr)) (norm_nonneg _)
  refine sub_eq_zero.1 (eq_zero_of_factorial_deriv_bound (f := fun m t => ⟪v, σ.ρ (matrixExpGL X t) ((DL σ X ^ m) u).1⟫_ℂ -
    ⟪v', σ'.ρ (matrixExpGL X t) ((DL σ' X ^ m) u').1⟫_ℂ) (C := ‖v‖ * ‖u‖ + ‖v'‖ * ‖u'‖) (R := R + R')
    (fun m t => ?_) (by positivity) (fun m t => (norm_sub_le _ _).trans ?_) fun m => by
      simpa [expG_zero, sub_eq_zero] using h m)
  · simpa [pow_succ'] using ((hasDerivAt_const t v).inner ℂ (hasDerivAt_rho_expG σ X ((DL σ X ^ m) u) t)).fun_sub
      ((hasDerivAt_const t v').inner ℂ (hasDerivAt_rho_expG σ' X ((DL σ' X ^ m) u') t))
  · exact (add_le_add (b σ u v R hR (by linarith) k m t) (b σ' u' v' R' hR' (by linarith) k' m t)).trans_eq (by ring)
theorem fd_sup {W : Submodule ℂ σ.E} [FiniteDimensional ℂ W] (h : W ≤ KFiniteVectorSpace σ) : ∃ U : Submodule ℂ σ.E,
    FiniteDimensional ℂ U ∧ W ≤ U ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ U, σ.ρ k x ∈ U := by
  let b := Module.finBasis ℂ W
  have : ∀ i, FiniteDimensional ℂ (sp σ (b i).1) := fun i => h (b i).2
  refine ⟨⨆ i, sp σ (b i).1, inferInstance, fun u hu => ?_, fun k hk =>
    (iSup_le (a := (⨆ i, sp σ (b i).1).comap (rL σ k).toLinearMap) fun i x hx =>
      Submodule.mem_iSup_of_mem i (kSpan_invariant σ _ k hk x hx))⟩
  rw [show u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 from
    (congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)).symm.trans (by simp only [Submodule.coe_sum, Submodule.coe_smul])]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (mem_kSpan_self σ _))
theorem riesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (l : U →ₗ[ℂ] ℂ) : ∃ x : U, ∀ y : U, ⟪x.1, y.1⟫_ℂ = l y :=
  ⟨(InnerProductSpace.toDual ℂ U).symm (LinearMap.toContinuousLinearMap l), fun y =>
    InnerProductSpace.toDual_symm_apply (E := U) (x := y)⟩
theorem adj_ex (L : KFiniteVectorSpace σ →ₗ[ℂ] KFiniteVectorSpace σ') (hK : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, L (kV σ hk u) = kV σ' hk (L u))
    (u' : KFiniteVectorSpace σ') : ∃ a : σ.E, ∀ u : KFiniteVectorSpace σ, ⟪a, u.1⟫_ℂ = ⟪u'.1, (L u).1⟫_ℂ := by
  have : FiniteDimensional ℂ (sp σ' u'.1) := u'.2
  let C : sp σ' u'.1 →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) :=
    LinearMap.pi fun k => (innerₛₗ ℂ (σ'.ρ k u'.1)) ∘ₗ (sp σ' u'.1).subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) σ (LinearMap.range C)
  let l : KFiniteVectorSpace σ →ₗ[ℂ] ℂ := innerₛₗ ℂ u'.1 ∘ₗ (KFiniteVectorSpace σ').subtype ∘ₗ L
  let W1 := W ⊓ KFiniteVectorSpace σ
  have : FiniteDimensional ℂ W1 := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨a, ha⟩ := riesz W1 (l ∘ₗ Submodule.inclusion inf_le_right)
  refine ⟨a, fun v => ?_⟩
  obtain ⟨U, fU, le, UK⟩ := fd_sup σ (W := W1 ⊔ Submodule.span ℂ {v.1}) (sup_le inf_le_right
    (Submodule.span_le.2 (by rintro _ rfl; exact v.2)))
  have UV := fd_V σ UK
  obtain ⟨x, hx⟩ := riesz U (l ∘ₗ Submodule.inclusion UV)
  have xW : x.1 ∈ W1 := ⟨hW _ fun y => by
    let z : KFiniteVectorSpace σ := ⟨_, UV (U.starProjection_apply_mem y)⟩
    refine ⟨(sp σ' u'.1).orthogonalProjectionOnto (L z).1, funext fun k => ?_⟩
    show ⟪σ'.ρ k u'.1, (sp σ' u'.1).starProjection _⟫_ℂ = _
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (kSpan_invariant σ' _ _ k.2 _ (mem_kSpan_self σ' _)), in_inv,
      ← Submodule.starProjection_eq_self_iff.2 (UK _ k.2 _ x.2), Submodule.inner_starProjection_left_eq_right, in_inv,
      hx ⟨_, UK _ (inv_mem k.2) _ (U.starProjection_apply_mem y)⟩]
    exact congrArg (fun t : KFiniteVectorSpace σ' => ⟪u'.1, t.1⟫_ℂ) (hK _ (inv_mem k.2) z).symm, UV x.2⟩
  have : a = ⟨x.1, xW⟩ := ext_inner_right ℂ fun y => (ha y).trans (hx ⟨y.1, le (Submodule.mem_sup_left y.2)⟩).symm
  rw [this]
  exact hx ⟨v.1, le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
theorem hom_of_inf (L : KFiniteVectorSpace σ →ₗ[ℂ] KFiniteVectorSpace σ') (hK : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, L (kV σ hk u) = kV σ' hk (L u))
    (hD : ∀ X u, L (DL σ X u) = DL σ' X (L u)) {u} (u0 : L u ≠ 0) : BoundedIntertwiners σ (ur σ') (MonoidHom.id _) ≠ ⊥ := by
  let R : Submodule ℂ (WithLp 2 (σ.E × σ'.E)) :=
    { carrier := {x | ∀ u : KFiniteVectorSpace σ, ⟪x.fst, u.1⟫_ℂ = ⟪x.snd, (L u).1⟫_ℂ}
      zero_mem' := fun u => by simp
      add_mem' := fun h h' u => by simp [inner_add_left, h u, h' u]
      smul_mem' := fun c _ h u => by simp [inner_smul_left, h u] }
  have cl : IsClosed (R : Set (WithLp 2 (σ.E × σ'.E))) := by
    show IsClosed {x | ∀ u, _}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop)
  have inv : ∀ g, ∀ a a', WithLp.toLp 2 (a, a') ∈ R → WithLp.toLp 2 (σ.ρ g⁻¹ a, σ'.ρ g⁻¹ a') ∈ R := gl_gen
    (fun k hk a a' h u => by
      show ⟪σ.ρ k⁻¹ a, _⟫_ℂ = ⟪σ'.ρ k⁻¹ a', _⟫_ℂ
      rw [in_inv, in_inv, inv_inv]
      exact (h (kV σ hk u)).trans (by rw [hK]; rfl))
    (fun X a a' h u => by
      show ⟪σ.ρ _ a, _⟫_ℂ = ⟪σ'.ρ _ a', _⟫_ℂ
      rw [in_inv, in_inv, inv_inv]
      refine exp_eq σ σ' X u a (L u) a' fun m => (h _).trans ?_
      have : L ((DL σ X ^ m) u) = (DL σ' X ^ m) (L u) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hD, ih]
      rw [this]; rfl)
    fun a b ha hb v v' hv => by rw [_root_.mul_inv_rev, (ur σ).mul, (ur σ').mul]; exact hb _ _ (ha _ _ hv)
  obtain ⟨a, ha⟩ := adj_ex σ σ' L hK (L u)
  refine hom_of_rel σ σ' R cl (fun g => by simpa using inv g⁻¹) (fun b hb => ?_) (a := a) (a' := (L u).1) ha fun z => u0 ?_
  · refine WhittakerFunctionals.dense_kFinite_vectors σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)) |>.eq_zero_of_inner_left (𝕜 := ℂ) fun v hv => ?_
    simpa using hb ⟨v, hv⟩
  · have := ha u
    rw [z, inner_zero_left] at this
    exact Subtype.ext (inner_self_eq_zero.1 this.symm)
theorem hom_of_maps {χ} (h : Ch χ) {a : σ.E} (ha : a ≠ 0) {a' : σ'.E} (ha' : a' ≠ 0)
    (m : Maps (MonoidHom.id _) (LinearMap.range (cf σ χ a)) (LinearMap.range (cf σ' χ a'))) :
    BoundedIntertwiners σ (ur σ') (MonoidHom.id _) ≠ ⊥ := by
  obtain ⟨T, t, _, ⟨u, rfl⟩, t0⟩ := m
  have inj := matrixCoefficient_injective σ' h ha'
  obtain ⟨s, hs⟩ := (cf σ' χ a').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  let L := s ∘ₗ T ∘ₗ cf σ χ a
  have e : ∀ u, cf σ' χ a' (L u) = T (cf σ χ a u) := fun u => by
    obtain ⟨v, hv⟩ := (t _ ⟨u, rfl⟩).1
    show cf σ' χ a' (s (T _)) = _
    rw [← hv, show s _ = v from DFunLike.congr_fun hs v]
  refine hom_of_inf σ σ' L (fun k hk u => inj ?_) (fun X u => ?_) (u := u) fun z => t0 (by rw [← e, z, map_zero])
  · rw [e, ← rt_cf_eq_cf_kV σ h a hk, ← rt_cf_eq_cf_kV σ' h a' hk, e]; exact (t _ ⟨u, rfl⟩).2.1 k hk
  · have : L (DL σ X u + lD X χ 1 • u) = DL σ' X (L u) + lD X χ 1 • L u := inj (by
      rw [e, ← lD_cf_eq_cf_DL_add σ h, ← lD_cf_eq_cf_DL_add σ' h, e]
      exact funext fun g => (lD_eq_of_hasDerivAt ((t _ ⟨u, rfl⟩).2.2 X g)).symm)
    rwa [map_add, map_smul, add_left_inj] at this
end UnitaryTraceComparison.Arc
