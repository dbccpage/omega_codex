import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.UnipotentPolynomialFunctions

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ iteratedDifferenceLinearMap)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q}
set_option maxHeartbeats 400000 in
theorem exists_logarithms_on_level_span_nilpotent (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (con : Continuous fun z : E × Q => κ z.1 z.2) (sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (κ e)) {s} (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (nm : s ∈ Subgroup.normalizer (κ.range : Set (MulAut Q))) {N : Subgroup Q} (cr : IsOpenCharacteristicSubgroup N) (c : ℕ)
    (vu : ∀ e, ∃ n ≠ 0, ∃ m : ℕ, ∀ f : Q → ℂ_[p], lgP N c f → ((LinearMap.funLeft ℂ_[p] ℂ_[p] (κ e ^ (n : ℕ) :) - 1) ^ m) f = 0) :
    ∃ (d : ℕ) (F : (Fin d → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]) (L : MulAut Q → End ℂ_[p] (Fin d → ℂ_[p])), Function.Injective F ∧ (∀ f, lgP N c f ↔ ∃ x, F x = f) ∧ (∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (F x ((k ^ p ^ n) y) - F x y)) atTop (𝓝 (F (L k x) y))) ∧
      (∀ B ∈ Submodule.span ℂ_[p] (L '' κ.range), L s * B - B * L s ∈ Submodule.span ℂ_[p] (L '' κ.range) ∧ ∀ U c', (∀ x, lgP U c' (F x) → B x = 0) →
        B ∈ Submodule.span ℂ_[p] (L '' {k | k ∈ κ.range ∧ ∀ x, lgP U c' (F x) → F x ∘ k = F x})) ∧ ∃ n : ℕ, Submodule.span ℂ_[p] (L '' κ.range) ^ n = ⊥ := by
  classical
  let Γ : Subgroup (MulAut Q) := ⟨⟨⟨{s | Continuous s}, fun {s _} u v => Continuous.comp (g := s) u v⟩, continuous_id⟩, fun {s} u => Continuous.continuous_symm_of_equiv_compact_to_t2 (f := s.toEquiv) u⟩
  obtain ⟨d, ρ, R, φ, cR, h, li, k⟩ := exists_basis_over_subfield (SurfaceGroupOuterActions.M.mk_dense hP sf) cr.1 ℚ_[p] ℂ_[p] Γ.subtype (fun e => e.2) c fun e => cr.2 _ e.2
  replace k : ∀ f : Q → ℂ_[p], lgP N c f ↔ ∃ x, lgF φ x = f := fun f => (k f).trans (exists_congr fun x => by rw [funext (scalarCombination_apply φ x)])
  let M := SenTheoryCharts.Mx (Fin d) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
  let ι : E →* Γ := κ.codRestrict Γ fun e => (sm e).1
  have cρ : Continuous (ρ.comp ι) := (cR.comp (continuous_pi fun q => con.comp (continuous_inv.prodMk continuous_const))).congr fun e => ((h (ι e)).1.trans (by rw [← map_inv]; rfl)).symm
  have e0 : ∀ e : Γ, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e.1 → ∃ A : M, laL p (M := M) (ρ e⁻¹) A := fun e o => exists_log_of_tendsto_pow_one (by
    have := (cR.tendsto _).comp (tendsto_pi_nhds.2 (tendsto_aut_pow_apply hP sf o))
    rw [show (R fun y => y) = 1 by rw [← map_one ρ, (h 1).1, inv_one, map_one]; rfl] at this
    exact this.congr fun n => Eq.trans (by rw [(h _).1, inv_pow, inv_inv, map_pow]; rfl) (map_pow ρ e⁻¹ _))
  have ex : ∀ (k : MulAut Q), ∃ A : M, ∀ o : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k, laL p (M := M) (ρ (⟨k, o.1⟩ : Γ)⁻¹) A := fun e => by
    by_cases o : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e
    · obtain ⟨A, a⟩ := e0 ⟨e, o.1⟩ o
      exact ⟨A, fun _ => a⟩
    · exact ⟨0, fun a => absurd a o⟩
  choose A hA using ex
  have hι : ∀ e, laL p (M := M) (ρ.comp ι e⁻¹) (A (κ e)) := fun e => by rw [MonoidHom.comp_apply, map_inv]; exact hA _ (sm e)
  have ac : ∀ (e : Γ) (x : _ → ℂ_[p]), lgF φ (lgM (ρ e⁻¹) x) = lgF φ x ∘ e.1 := fun e x => funext fun q => by
    have := (h e⁻¹).2
    rw [inv_inv] at this
    replace this : ∀ i q, φ i (e.1 q) = ∑ k, ρ e⁻¹ k i * φ k q := this
    simp only [Function.comp, scalarCombination_apply, baseChangeMulVec_apply, this, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have inj : Function.Injective (lgF (C := ℂ_[p]) φ) := (injective_iff_map_eq_zero _).2 fun x => eq_zero_of_scalarCombination_eq_zero φ li
  have g1 : ∀ e, A (κ e) ∈ tangentConeSubmodule (M := M) p (ρ.comp ι) := fun e => log_mem_tangentCone (M := M) cρ (hι e)
  have g2 : ∀ B ∈ tangentConeSubmodule (M := M) p (ρ.comp ι), ∃ (t : ℚ_[p]) (e : _), B = t • A (κ e) ∧ ∀ S : NonUnitalSubalgebra ℚ_[p] M, B ∈ S → ρ.comp ι e⁻¹ - 1 ∈ S := fun B m => by
    obtain ⟨s, x, s0, n, l⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (M := M) cρ m
    rw [← inv_inv x] at n l
    exact ⟨s⁻¹, x⁻¹, (eq_inv_smul_iff₀ s0).2 (tendsto_nhds_unique (X := M) l (hι _)), fun S o => sub_one_mem_of_log_mem (M := M) S n l (S.smul_mem s o)⟩
  have g3 : ∀ e, A s * A (κ e) - A (κ e) * A s ∈ tangentConeSubmodule (M := M) p (ρ.comp ι) := fun e => by
    refine bracket_mem_of_conj_pow_mem (M := M) ρ _ (hA s ss) (g1 e) fun n => ?_
    obtain ⟨e', o⟩ := (pow_mem (inv_mem nm) (p ^ n) _).1 ⟨e⁻¹, rfl⟩
    refine log_mem_tangentCone (M := M) cρ (x := e') ?_
    exact (congrArg (fun u : Γ => laL p (M := M) (ρ u) _) (Subtype.ext o : ι e' = (⟨s, ss.1⟩ : Γ)⁻¹ ^ p ^ n * ι e⁻¹ * ((⟨s, ss.1⟩ : Γ)⁻¹ ^ p ^ n)⁻¹)).mpr (logarithm_conj (M := M) ρ _ (hι e))
  refine ⟨d, lgF φ, fun k => lgM (A k), inj, k, fun e o x y => ?_, fun B m => ⟨?_, fun U c' z => ?_⟩, ?_⟩
  · have ct : Continuous fun B : Matrix (Fin d) (Fin d) ℚ_[p] => lgF φ (lgM B x) y := by
      simp only [scalarCombination_apply, baseChangeMulVec_apply]
      exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ => ((continuous_algebraMap _ _).comp (continuous_apply_apply k i)).mul continuous_const).mul continuous_const
    refine ((ct.tendsto _).comp (hA e o)).congr fun n => ?_
    show lgF φ (lgM (((p : ℚ_[p]) ^ n)⁻¹ • (ρ _ ^ p ^ n - 1 : Matrix (Fin d) (Fin d) ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p]) x) y = _
    rw [matrixLogarithm_scalar_aux, ← map_pow, inv_pow, map_sub, map_one, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, ac, map_inv₀, map_pow, map_natCast]
    rfl
  · refine (Submodule.span_le (p := (Submodule.span ℂ_[p] ((fun k => lgM (A k)) '' κ.range)).comap (LinearMap.mulLeft ℂ_[p] (lgM (A s)) - LinearMap.mulRight ℂ_[p] (lgM (A s))))).2 ?_ m
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    obtain ⟨t, u, o, -⟩ := g2 _ (g3 e)
    have := ((map_sub lgM _ _).trans (congrArg₂ _ (map_mul lgM _ _) (map_mul lgM _ _))).symm.trans ((congrArg (lgM (C := ℂ_[p])) o).trans (matrixLogarithm_scalar_aux _ _))
    have w : algebraMap ℚ_[p] ℂ_[p] t • lgM (C := ℂ_[p]) (A (κ u)) ∈ Submodule.span ℂ_[p] ((fun k => lgM (C := ℂ_[p]) (A k)) '' κ.range) := Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨u, rfl⟩, rfl⟩)
    exact (congrArg (· ∈ Submodule.span ℂ_[p] ((fun k => lgM (C := ℂ_[p]) (A k)) '' κ.range)) this).mpr w
  · rw [MonoidHom.coe_range, ← Set.range_comp, Finsupp.mem_span_range_iff_exists_finsupp] at m
    obtain ⟨θ, rfl⟩ := m
    let T : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]) :=
      { carrier := {B | ∀ x : _ → ℂ_[p], lgP U c' (lgF φ x) → lgM B x = 0}
        add_mem' := fun a b v m => by rw [map_add, LinearMap.add_apply, a v m, b v m, add_zero]
        zero_mem' := fun v _ => by rw [map_zero, LinearMap.zero_apply]
        mul_mem' := fun _ b v m => by rw [map_mul, End.mul_apply, b v m, map_zero]
        smul_mem' := fun t _ b v m => by rw [matrixLogarithm_scalar_aux, LinearMap.smul_apply, b v m, smul_zero] }
    refine sum_smul_mem_of_forall_dual (F := ℚ_[p]) _ _ _ _ fun π => ?_
    obtain ⟨t, u, e, w⟩ := g2 _ (Submodule.sum_mem _ (t := θ.support) fun k _ => Submodule.smul_mem _ (π (θ k)) (g1 k))
    have ev : lgM (C := ℂ_[p]) (∑ k ∈ θ.support, π (θ k) • A (κ k)) = ∑ k ∈ θ.support, algebraMap _ ℂ_[p] (π (θ k)) • lgM (A (κ k)) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => matrixLogarithm_scalar_aux _ _)
    refine Set.mem_of_eq_of_mem (ev.symm.trans ((congrArg _ e).trans (matrixLogarithm_scalar_aux _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨⟨u, rfl⟩, fun x o => ?_⟩, rfl⟩))
    have : lgM (ρ (ι u⁻¹) - 1 : Matrix _ _ _) x = 0 := w T (fun x o => eq_zero_of_scalarCombination_eq_zero φ li (funext fun y => ?_)) x o
    · rw [map_sub, map_one, LinearMap.sub_apply, sub_eq_zero, map_inv] at this
      exact (ac (ι u) x).symm.trans (congrArg _ this)
    refine (congrArg (fun B : End ℂ_[p] _ => lgF φ (B x) y) ev).trans ?_
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
    simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine sum_algebraMap_dual_mul_eq_zero (fun τ => ?_) π
    have v : lgF φ (fun i => algebraMap _ ℂ_[p] (τ (x i))) = ((algebraMap ℚ_[p] ℂ_[p]).toAddMonoidHom.comp τ.toAddMonoidHom) ∘ lgF φ x := funext fun q => (by simpa only [map_one, End.one_apply] using scalarCombination_baseChangeMulVec_dual φ τ 1 x q :
      lgF φ (fun i => algebraMap _ ℂ_[p] (τ (x i))) q = algebraMap _ ℂ_[p] (τ (lgF φ x q)))
    have := congrArg (lgF φ · y) (z _ ⟨((k _).2 ⟨fun i => algebraMap _ ℂ_[p] (τ (x i)), rfl⟩).1, fun l i j => by rw [v, SurfaceGroupOuterActions.A.a2_map, o.2 l i j]; exact funext fun _ => map_zero _⟩)
    refine (Finset.sum_congr rfl fun i _ => congrArg _ (scalarCombination_baseChangeMulVec_dual φ τ _ x y).symm).trans ?_
    simpa only [Finsupp.sum, LinearMap.sum_apply, map_sum, Finset.sum_apply, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_zero, Pi.zero_apply] using this
  obtain ⟨n, hn⟩ := exists_list_prod_eq_zero_of_nilpotent (tangentConeSubmodule (M := M) p (ρ.comp ι)) (fun _ u _ v => commutator_mem_tangentCone (M := M) cρ u v) fun B m => by
    obtain ⟨t, e, rfl, -⟩ := g2 B m
    obtain ⟨n, n0, m, z⟩ := vu e
    have b : (ρ (ι e ^ n)⁻¹ - 1) ^ m = 0 := (Matrix.toLinAlgEquiv'.injective.comp (Matrix.map_injective (algebraMap ℚ_[p] ℂ_[p]).injective) : Function.Injective (lgM (C := ℂ_[p]))) (by
      show lgM _ = lgM _
      rw [map_pow, map_sub, map_one, map_zero]
      refine LinearMap.ext fun x => inj ?_
      rw [map_sub_one_pow_apply_of_semiconj (lgF φ) (b := LinearMap.funLeft ℂ_[p] ℂ_[p] (κ e ^ n :)) (ac (ι e ^ n))]
      exact (z _ ((k _).2 ⟨x, rfl⟩)).trans (map_zero _).symm)
    rw [← inv_pow, map_pow, ← map_inv] at b
    exact isNilpotent_smul_logarithm_of_pow_unipotent (hι e) n0 b t
  refine ⟨n, ?_⟩
  rw [Submodule.span_pow, Submodule.span_eq_bot]
  intro x m
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  choose u u1 u2 using fun i => (f i).2
  rw [← funext u2, List.ofFn_comp' (fun i => A (u i)) lgM]
  exact (map_list_prod lgM _).symm.trans ((congrArg _ (hn _ (List.length_ofFn ..) (List.forall_mem_ofFn_iff.2 fun i => by obtain ⟨e, o⟩ := u1 i; exact o ▸ g1 e))).trans (map_zero _))
end ProPGrothendieck.SO.P
