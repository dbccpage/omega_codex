import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerIdentity
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.X.A12.InverseRoots₂
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinGaloisProofs.a12_l1d Matrix
open LocalCorrespondence (lf WD)

theorem one_mem_roots_tensor_dual {x n l} {V U U' : WD x n} {W : WD x l} (pos : 0 < n) (i : V.Iso U) (d : U.IsDual U') (h : V.IsTensorProductWD U' W) (Φ) : 1 ∈ rt W Φ := by
  obtain ⟨B, bN, bρ⟩ : V.IsDual U' := by
    obtain ⟨X, a, b⟩ := i
    obtain ⟨B, c, d⟩ := d
    obtain ⟨Y, e⟩ := (isUnit_transpose _).2 X.isUnit
    refine ⟨Y * B, ?_, fun w => ?_⟩ <;> rw [Units.val_mul, e, ← mul_assoc, ← transpose_mul]
    · rw [← a, transpose_mul, mul_assoc, c, mul_neg, mul_assoc]
    · rw [← b, transpose_mul, mul_assoc _ _ B.1, mul_assoc, d]
  obtain ⟨rfl, t, sp, h⟩ := h
  obtain ⟨T, e⟩ : ∃ T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Fin (n * n) → ℂ, ∀ a b, T (vecMulVec b a) = t a b := by
    refine ⟨∑ i, ∑ j, (entryLinearMap ℂ ℂ j i).smulRight (t (fun k => if i = k then 1 else 0) fun k => if j = k then 1 else 0), fun a b => ?_⟩
    simp [t.pi_apply_eq_sum_univ a, fun c => (t c).pi_apply_eq_sum_univ b, vecMulVec_apply, Finset.smul_sum, smul_smul, mul_comm]
  have inj : Function.Injective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix])).2 <|
    LinearMap.range_eq_top.1 (top_unique (sp.ge.trans (Submodule.span_le.2 (by rintro _ ⟨a, b, rfl⟩; exact ⟨_, e a b⟩))))
  have k (M) : W.N *ᵥ T M = T (M * V.Nᵀ) + T (U'.N * M) ∧ ∀ w, W.ρ w *ᵥ T M = T (U'.ρ w * M * (V.ρ w)ᵀ) := by
    rw [show M = ∑ i, vecMulVec (Pi.single i 1) (M i) by ext; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, mulVec_sum, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, e, h, Finset.sum_add_distrib, implies_true, and_self]
  have fix (w) : W.ρ w *ᵥ T B⁻¹.1 = T B⁻¹.1 := ((k _).2 w).trans <| congrArg T <| Units.eq_inv_of_mul_eq_one_right <| by
    rw [mul_assoc, mul_eq_one_comm, ← mul_assoc, bρ, B.mul_inv]
  have := NeZero.of_pos pos
  refine Multiset.mem_of_le (map_le_frobeniusRoots (ι := Unit) W Φ (fun _ => T B⁻¹.1) (fun _ => 1) (linearIndependent_unique_iff.2 ((map_ne_zero_iff T inj).2 (Units.ne_zero _)))
    (fun _ => (mem_inertiaInvariantKernel_iff _ _).2 ⟨fun w _ => fix w, ?_⟩) fun _ => by rw [one_smul, fix]) (by simp)
  rw [(k _).1, B.eq_mul_inv_iff_mul_eq.2 bN, neg_mul, mul_neg, mul_assoc, B.inv_mul_cancel_left, map_neg, neg_add_cancel]

theorem iso_refl {x n} (V : WD x n) : V.Iso V := ⟨1, by simp, by simp⟩

variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hT : AutomorphicAnalyticInputs.Tree) {f g : RamanujanSelberg.Form F} {φ η : Fam F} (hf : Sph f.φ)
include hT hf

theorem exists_bad : ∃ B : Finset (RamanujanSelberg.Pl F), (∀ v ∉ B, Aut.Unr v f.φ) ∧ ∏ v ∈ B, RamanujanSelberg.q v ≤ AutomorphicAnalyticInputs.cond f := by
  have fin := Filter.eventually_cofinite.1 (Filter.Eventually.mono (q := (Aut.Unr · f.φ)) hf fun v h =>
    ⟨hf, f.φ, Submodule.subset_span ⟨hf, f.cusp, .of_forall fun _ _ => id⟩, by cases f.cusp; assumption, h⟩)
  have q (w : RamanujanSelberg.Pl F) : 1 ≤ RamanujanSelberg.q w := (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)).le
  have u := (hT.conductorInfCharCompat₂ F f hf).1
  refine ⟨fin.toFinset, by simp, ?_⟩
  rw [AutomorphicAnalyticInputs.cond, finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun w n => fin.mem_toFinset.2 fun k => n (by simp [(u w).2 k])]
  refine (Finset.prod_le_prod₀ (fun w _ => zero_le_one.trans (q w)) fun w m => le_self_pow₀ (q w) ((u w).not.2 (fin.mem_toFinset.1 m))).trans
    (le_mul_of_one_le_right (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (q w)) _) (Finset.one_le_prod₀ fun τ _ => ?_))
  exact Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl (by simp)

variable (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hL

theorem smallF (h : OfForm r f φ) (v) : SmallF (φ.fin v) := by
  refine (hT.small a ε r hL F (Par.single f) φ (ArtinGaloisProofs.StrongArtinGaloisFamilies.single_sum hf) ⟨fun _ => φ, fun _ => h, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩).1 v
  · exact ⟨show φ.n = ∑ _i : Fin 1, φ.n by simp, fun _ => 1, eq_top_iff.2 (le_trans (by simp) (le_iSup _ (0 : Fin 1))),
      fun i => ⟨by simp, fun u => by simp [Par.single, LocalCorrespondence.LF.nrm]⟩⟩
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ)); simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ)); simp

theorem exists_unr {v} (h : Aut.Unr v f.φ) : ∃ V, HasFiniteLocalParameter r v f.φ V ∧ V.Unr :=
  let ⟨σ, l, u⟩ := ((hT.compF a ε r hL F f hf).2.1 v).1 h; ⟨_, ⟨σ, l, iso_refl _⟩, u⟩

theorem exists_local_parameters_of_rankinSelbergFamily (hg : Sph g.φ) (h : IsRankinSelbergFamily r f g η) (v) : ∃ V U U', (∀ X, HasFiniteLocalParameter r v f.φ X ↔ X.Iso V) ∧ (∀ X, HasFiniteLocalParameter r v g.φ X ↔ X.Iso U) ∧ SmallF U ∧
    U.IsDual U' ∧ V.IsTensorProductWD U' (η.fin v) := by
  obtain ⟨⟨n, V⟩, ⟨m, U⟩, ⟨l, U'⟩, x, y, ⟨e, d, -⟩, t⟩ := h
  obtain ⟨e₁, b⟩ := (hT.compF a ε r hL F f hf).2.2 _ x
  obtain ⟨e₂, c⟩ := (hT.compF a ε r hL F g hg).2.2 _ y
  dsimp only at e e₁ e₂
  subst e e₁ e₂
  exact ⟨V v, U v, U' v, b v, c v, smallF hT hg hL y v, d v, t.1 v⟩

theorem one_mem_inverseRoots (h : IsRankinSelbergFamily r f f η) (v Φ) : 1 ∈ rt (η.fin v) Φ :=
  let ⟨V, _, _, x, y, _, d, t⟩ := exists_local_parameters_of_rankinSelbergFamily hT hf hL hf h v; one_mem_roots_tensor_dual f.pos ((y V).1 ((x V).2 (iso_refl V))) d t Φ

theorem inverseRoots_eq_pairProducts (hg : Sph g.φ) (h : IsRankinSelbergFamily r f g η) {v X Y} (hX : HasFiniteLocalParameter r v f.φ X ∧ X.Unr) (hY : HasFiniteLocalParameter r v g.φ Y ∧ Y.Unr) {Φ} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    rt (η.fin v) Φ = projectionDatum (rt X Φ) (rt Y Φ) := by
  obtain ⟨V, U, U', x, y, s, d, t⟩ := exists_local_parameters_of_rankinSelbergFamily hT hf hL hg h v
  refine (Multiset.eq_of_le_of_card_le (le_trans ?_ (frobeniusRoots_tensor t Φ)) ((card_frobeniusRoots_le _ _).trans ?_)).symm
  · obtain ⟨u, e⟩ := Multiset.le_iff_exists_add.1 (conj_frobeniusRoots_le_dual s d hΦ)
    simp [rt_eq_of_iso ((x X).1 hX.1), rt_eq_of_iso ((y Y).1 hY.1), e, projectionDatum]
  · simp [t.1, projectionDatum, (frobeniusRoots_of_unramified hX.2 Φ).2, (frobeniusRoots_of_unramified hY.2 Φ).2]

end ArtinSoluble.X.A12.InverseRoots₂
