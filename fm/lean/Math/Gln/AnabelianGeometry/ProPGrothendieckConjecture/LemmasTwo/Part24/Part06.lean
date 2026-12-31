import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem le_of_sq_mul_le_one_of_mul_mul_eq_one {x y q w : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (q0 : 0 ≤ q) (w0 : 0 ≤ w) (a : x ^ 2 * q ≤ 1) (b : y ^ 2 * q ≤ 1) (c : w * x * y = 1) : q ≤ w := by
  have h : (x * y * q) ^ 2 ≤ 1 := by
    calc (x * y * q) ^ 2 = x ^ 2 * q * (y ^ 2 * q) := by ring
      _ ≤ 1 * 1 := mul_le_mul a b (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h' := (sq_le_one_iff₀ (by positivity)).1 h
  calc q = w * (x * y * q) := by rw [← mul_assoc, ← mul_assoc, c, one_mul]
    _ ≤ w * 1 := mul_le_mul_of_nonneg_left h' w0
    _ = w := mul_one w
theorem Bg_of_marked_layer_pos_genus (pw : CompleteCurveWeights) {p : ℕ} [Fact p.Prime] {g n h k : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P]
    [Group E] [TopologicalSpace E] [Pf E] {η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (X : Mx η g n P E) (cη : Continuous η) (hy : 2 < 2 * g + n) (lm : LayerCohomologyPowerIsMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom)
    (O : OpenSubgroup P) [Pf O] (T : CuspidalExtension.ProPSurfaceGroup p (h + 1) (k + 1) O) (t1 : ∀ b, (T.c b (ofAdd 1)).1 ∈ ⋃₀ CuspGroups₄ X.S) (t2 : ∀ w : O, w.1 ∈ ⋃₀ CuspGroups₄ X.S → w = 1 ∨ ∃ b v t, v * T.c b t * v⁻¹ = w) : DominatesAtConjugates η := by
  intro Tf U hU
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨N, Δ, nΔ, H, ϖ, ηH, h1, h2, h3, h4, h5⟩ := lq_dat (p := p) X O
  obtain ⟨N', oN, hN'⟩ := exists_isOpen_normalizer_of_layer X.j X.inj (fun e q => Mx_exists_j_eq_conj X e q) O
  obtain rfl : N' = N := Subgroup.ext fun e => (hN' e).trans (h1 e).symm
  have cΔ : IsClosed (Δ : Set N') := by
    rw [show (Δ : Set N') = Subtype.val ⁻¹' (X.j '' (O : Set P)) from Set.ext fun e => (h2 e).trans ⟨fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩, fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩⟩]
    exact (O.isClosed.isCompact.image X.j.continuous).isClosed.preimage continuous_subtype_val
  have pN : Pf N' := SO.V.profinite_of_isClosed₃ (Subgroup.isClosed_of_isOpen N' oN)
  have pQ : Pf (N' ⧸ Δ) := SO.V.profinite_quo Δ cΔ
  obtain ⟨π', hπ⟩ : ∃ π' : N' ⧸ Δ →* (Ω ≃ₐ[K] Ω), ∀ e : N', π' e = X.π e :=
    ⟨QuotientGroup.lift Δ (X.π.toMonoidHom.comp N'.subtype) fun d hd => ((h2 d).1 hd).elim fun x k => (X.ex _).2 ⟨x, k⟩, fun _ => rfl⟩
  have cπ : Continuous π' := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 (by
    rw [show π' ∘ QuotientGroup.mk = fun e : N' => X.π e from funext hπ]
    exact X.π.continuous.comp continuous_subtype_val)
  have oπ : IsOpen (π'.range : Set (Ω ≃ₐ[K] Ω)) := by
    rw [show (π'.range : Set (Ω ≃ₐ[K] Ω)) = X.π '' (N' : Set E) from Set.ext fun s => ⟨by
      rintro ⟨γ, rfl⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective γ
      exact ⟨e, e.2, (hπ e).symm⟩, fun ⟨e, m, k⟩ => ⟨((⟨e, m⟩ : N') : N' ⧸ Δ), (hπ _).trans k⟩⟩]
    exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := X.π) (X.π.continuous.isClosedMap.isQuotientMap X.π.continuous X.surj)).isOpenMap _ oN
  have hϖ : ∀ γ, ϖ γ = π' γ := fun γ => by obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective γ; rw [h4, hπ]
  have hH : ∀ l, l ∈ H ↔ Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ b, l (T.c b (ofAdd 1)) = 0 := fun l => by
    rw [← SetLike.mem_coe, h3]
    refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun i => c _ (t1 i)⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun w hw => ?_⟩⟩
    rcases t2 w hw with rfl | ⟨i, v, t, rfl⟩
    · simpa using b 1 1
    · have q : l (T.c i t) = algebraMap ℚ_[p] ℂ_[p] (toAdd t : ℤ_[p]) * l (T.c i (ofAdd 1)) := additive_map_linear_on_one_parameter_group (T.c i).toMonoidHom (T.c i).continuous a b (toAdd t)
      rw [conj_invariant_of_hasTopPowerWeightCofinally (S := ∅) ⟨a, b, by simp⟩, q, c, mul_zero]
  have H0 : H ≠ ⊥ := fun o => by
    obtain ⟨l, l1, -, l3⟩ := exists_padic_character_trivial_on_cusps T (Pi.single 0 1) 0
    have z := (SurfaceActionWeightCriterion.isometry_zC (p := p)).continuous
    have := congrFun ((Submodule.mem_bot _).1 (o ▸ (hH fun q => zC p (toAdd (l q))).2 ⟨by fun_prop, fun a b => by simp, fun b => by simp [l3]⟩)) (T.a 0)
    simp [l1] at this
  obtain ⟨Ω', _, _, _, r, C, ε, d, T', ⟨σ, a, ρ, m1, m2, -, -, e0, rg⟩, inj⟩ := lm O N' Δ H ϖ ηH h1 h2 h3 h4 h5 H0
  rcases r with _ | r
  · exact absurd (LinearMap.ext fun v => funext fun i => i.elim0) e0
  rcases d with _ | d
  · exact absurd (LinearMap.range_eq_bot.1 (rg.trans (iSup₂_eq_bot.2 (by rintro _ ⟨i, -⟩; exact i.elim0)))) e0
  have s1 : ∀ x, ∑ i, T' i ((Pi.single 0 x : Fin (d + 1) → H) i) = T' 0 x := fun x => by
    rw [Finset.sum_eq_single 0 (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have ti : Injective (T' 0) := fun x y e => Pi.single_injective 0 (inj (show (∑ i, T' i ((Pi.single 0 x : Fin (d + 1) → H) i)) = ∑ i, T' i ((Pi.single 0 y : Fin (d + 1) → H) i) by rw [s1, s1, e]))
  have nb : ∀ᶠ e in 𝓝 (1 : E), ∀ b, ∃ q ∈ O, e * X.j (T.c b (ofAdd 1)).1 * e⁻¹ = X.j (q * (T.c b (ofAdd (η (X.π e) : ℤ_[p]))).1 * q⁻¹) := eventually_all.2 fun b =>
    eventually_cusp_subgroup_scaled_in_layer X cη hy ⟨O.toSubgroup.subtype.comp (T.c b).toMonoidHom, continuous_subtype_val.comp (T.c b).continuous⟩ O (t1 b)
  have im := (QuotientGroup.isOpenMap_coe (N := Δ)).image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : N'))
    (nb.and ((Continuous.tendsto' (f := fun e => X.π e) X.π.continuous 1 1 (map_one X.π)).eventually hU)))
  obtain ⟨ι, γ, g1, g2⟩ := pw p K Ω Ω' (N' ⧸ Δ) r C π' σ a ρ Tf cπ oπ m1 (fun e => hϖ e ▸ (m2 e).1) _ im
  refine ⟨ι, γ, g1, fun τ hτ => ?_⟩
  obtain ⟨_, ⟨e, ⟨he, eU⟩, rfl⟩, k1, k2⟩ := g2 τ hτ
  refine ⟨X.π e.1, eU, by rw [← hπ]; exact k1, ?_⟩
  have me : ∀ (f : N') (x : O), KernelConj X f.1 x.1 ∈ O := fun f x => by
    obtain ⟨y, k⟩ := (h1 f.1).1 f.2 x
    rw [← j_kernelConj] at k
    exact X.inj k ▸ y.2
  obtain ⟨α, α', a1, a2, a3⟩ := exists_algebraic_eigenvalue_pair_mul_eq_one T H hH (ηH e) (.mk' (fun x : O => (⟨KernelConj X e.1 x.1, me e x⟩ : O)) fun x y => Subtype.ext (map_mul _ _ _))
    ((continuous_kernelConj_apply X continuous_const continuous_subtype_val).subtype_mk _) (fun y => ⟨⟨KernelConj X (e⁻¹ : N').1 y.1, me e⁻¹ y⟩, Subtype.ext (by simp)⟩)
    (fun l x => h5 e l x ⟨KernelConj X e.1 x.1, me e x⟩ (j_kernelConj X e.1 x.1)) (η (X.π e.1)) fun b => let ⟨q, mq, k⟩ := he b; ⟨⟨q, mq⟩, Subtype.ext (X.inj ((j_kernelConj X e.1 _).trans k))⟩
  have tr : ∀ μ : ℂ_[p], (ηH e).HasEigenvalue μ → (ρ e).HasEigenvalue μ := fun μ hμ => by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact End.hasEigenvalue_of_hasEigenvector (x := T' 0 v) ⟨End.mem_eigenspace_iff.2 (by
      rw [← LinearMap.comp_apply, ← (m2 e).2.2 _ ⟨0, rfl⟩, LinearMap.comp_apply, hv.apply_eq_smul, map_smul]), fun o => hv.2 (ti (o.trans (map_zero _).symm))⟩
  have a4 := congrArg (fun w => ‖ι w‖) a3
  simp only [map_mul, norm_mul, map_one, norm_one] at a4
  exact le_of_sq_mul_le_one_of_mul_mul_eq_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (k2 α (tr _ a1)) (k2 α' (tr _ a2)) a4
theorem xw_of (pw : CompleteCurveWeights) : ThirdExponentClaim := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ S j π _ hg _ _ _ _ η X cη hS hj hπ lm
  subst hS hj hπ
  have hy : 2 < 2 * g + (n + 1) := by omega
  have ne1 : ∀ i (d : ℕ), d ≠ 0 → X.S.c i (ofAdd 1) ^ d ≠ 1 := fun i d a e => Nat.cast_ne_zero.2 a
    (congrArg toAdd (((unitriangular_CU_holds p g _ P X.S hy).2.2 i).1 ((OrbifoldSurfaceGroup.sh_nat _ _).trans (e.trans (map_one _).symm))) : ((d : ℕ) : ℤ_[p]) = 0)
  obtain ⟨V, lV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := P) (Set.finite_range fun x : Fin (n + 1) × Fin 3 => X.S.c x.1 (ofAdd 1) ^ (x.2.1 + 1)).isClosed.isOpen_compl
    (fun ⟨x, e⟩ => ne1 _ _ x.2.1.succ_ne_zero e)
  have nV : V.toOpenSubgroup.toSubgroup.Normal := V.isNormal'
  obtain ⟨h, k, T, h2, t1, t2⟩ := W.le_lev X.S hg V.toOpenSubgroup.toSubgroup V.isOpen' fun i d a b m => lV m ⟨(i, ⟨d - 1, by omega⟩), by simp only [Nat.sub_one_add_one a]⟩
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rcases k with _ | k
  · obtain ⟨a, q⟩ := X.S.pro V.toOpenSubgroup
    rcases t2 ⟨_, q ▸ V.toOpenSubgroup.toSubgroup.pow_index_mem (X.S.c 0 (ofAdd 1))⟩ (W.le_J.2 (.inr ⟨0, 1, ofAdd 1 ^ p ^ a, by simp⟩)) with o | ⟨b, -⟩
    · exact absurd (congrArg Subtype.val o) (ne1 0 _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    · exact b.elim0
  have : Pf V.toOpenSubgroup := SO.V.profinite_of_isClosed₃ (U := V.toOpenSubgroup.toSubgroup) V.toOpenSubgroup.isClosed
  exact Bg_of_marked_layer_pos_genus pw X cη hy lm V.toOpenSubgroup T t1 t2
end ProPGrothendieck.MotivicMarkedExtensions.X
