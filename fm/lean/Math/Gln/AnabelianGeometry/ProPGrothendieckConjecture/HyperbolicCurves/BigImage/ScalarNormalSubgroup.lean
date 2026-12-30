import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.IrreducibleModuloScalars

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module Matrix Filter
open scoped Topology

lemma eventually_eq_zero_of_disjoint_submodule {K P V : Type} [NontriviallyNormedField K] [CompleteSpace K] [AddCommGroup P] [Module K P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [ContinuousSMul K P] [T2Space P] [FiniteDimensional K P] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A D : Submodule K V) (h : Disjoint D A) (R : P →ₗ[K] End K V) (b₀ : P) (h0 : R b₀ = 1) :
    ∀ᶠ b in 𝓝 b₀, ∀ d ∈ D, R b d ∈ A → d = 0 := by
  classical
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (A.mkQ ∘ₗ D.subtype) (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.disjoint_iff_comap_eq_bot.1 h)
  let F : P →ₗ[K] End K D := (LinearMap.llcomp K _ _ _ (l ∘ₗ A.mkQ)) ∘ₗ (LinearMap.lcomp K _ D.subtype) ∘ₗ R
  have hF : ∀ b d, F b d = l (A.mkQ (R b d)) := fun _ _ => rfl
  have hc : Continuous fun b => (F b).det := by
    have := (LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toMatrix (finBasis K D) (finBasis K D)).toLinearMap ∘ₗ F)).matrix_det
    simpa using this
  have h1 : (F b₀).det ≠ 0 := by
    have : F b₀ = LinearMap.id := by
      rw [← hl]
      ext1 d
      simp [hF, h0]
    simp [this]
  filter_upwards [hc.continuousAt.eventually_ne h1] with b hb d hd hA
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot'] at hb
  refine congrArg Subtype.val (hb ⟨d, hd⟩ ?_)
  rw [hF, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hA, map_zero]

lemma exists_central_ne_one_of_isPGroup {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (N : Subgroup Q) [N.Normal] [Finite N] (h1 : IsPGroup p N)
    (h2 : ∀ g, ∀ n ∈ N, ∀ᶠ k in atTop, g ^ p ^ k * n * (g ^ p ^ k)⁻¹ = n) (h : N ≠ ⊥) :
    ∃ z ∈ N, z ≠ 1 ∧ ∀ g, g * z * g⁻¹ = z := by
  have hp : IsPGroup p (MulAut.conjNormal (H := N)).range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := (eventually_all.2 fun n : N => h2 g n n.2).exists
    refine ⟨k, Subtype.ext ?_⟩
    change MulAut.conjNormal g ^ _ = 1
    rw [← map_pow]
    ext n
    exact hk n
  obtain ⟨n, hn0, hn⟩ := h1.nontrivial_iff_card.1 ((Subgroup.nontrivial_iff_ne_bot N).2 h)
  obtain ⟨z, hz, z1⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point N (a := 1)
    (hn.symm ▸ dvd_pow_self _ hn0.ne') (fun g => smul_one g)
  exact ⟨z, z.2, fun e => z1 (Subtype.ext e.symm), fun g => congrArg Subtype.val (hz ⟨_, g, rfl⟩)⟩

section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {r : ℕ} {E : Type} [Group E]
  (ρ : E →* Matrix (Fin r) (Fin r) K)

lemma normal_maximalSpan_or_eventually_scalar (hr : 2 ≤ r) (hb : HasMaximalConjugationSpan (Set.range ρ)) (N : Subgroup E) [hN : N.Normal] :
    HasMaximalConjugationSpan (ρ '' N) ∨ ∀ᶠ b in 𝓝 1, ∀ n ∈ N, ρ n⁻¹ = b → ∃ c : K, ρ n = c • 1 := by
  rw [← Set.image_univ] at hb
  let A := Submodule.span K (matrixGroupAdjoint ρ '' N)
  have hA : ∀ n ∈ N, matrixGroupAdjoint ρ n ∈ A := fun n hn => Submodule.subset_span ⟨n, hn, rfl⟩
  have h1 : 1 ∈ A := by simpa using hA 1 N.one_mem
  by_cases h : ∃ X, matrixLieAdjoint X ∈ A ∧ ¬ ∃ c : K, X = c • 1
  · left
    obtain ⟨X, hX, hs⟩ := h
    have ht := eq_top_of_conj_stable_of_not_scalar ρ (by omega) _ hb (A.comap matrixLieAdjoint) (by
      have : matrixLieAdjoint (1 : Matrix (Fin r) (Fin r) K) = 0 := by ext1 Y; simp
      simp [this]) (fun g _ Y hY => by
      have e : matrixLieAdjoint (ρ g * Y * ρ g⁻¹) = LinearMap.mulLeftRight K (matrixGroupAdjoint ρ g, matrixGroupAdjoint ρ g⁻¹) (matrixLieAdjoint Y) := by
        ext1 Z
        have e1 : ∀ W, ρ g * (ρ g⁻¹ * W) = W := fun W => by simp [← mul_assoc, ← map_mul]
        simp [mul_sub, sub_mul, mul_assoc, e1, ← map_mul]
      rw [Submodule.mem_comap, e]
      refine (Submodule.span_le.2 ?_ : A ≤ A.comap _) hY
      rintro _ ⟨n, hn, rfl⟩
      simpa [← map_mul] using hA _ (hN.conj_mem n hn g)) X hX hs
    have hm : A * A ≤ A := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hA _ (N.mul_mem ha hb)
    have := scalarTraceZeroPreservingMaps_le_of_adjoint_mem hr A h1 (fun S hS T hT => hm (Submodule.mul_mem_mul hS hT)) fun Y =>
      Submodule.mem_comap.1 (ht ▸ Submodule.mem_top)
    rw [bg_iff_le_finrank_span_adjoint] at *
    rw [← span_matrixGroupAdjoint_eq ρ (by omega) _ ((bg_iff_le_finrank_span_adjoint ρ _).2 hb)] at this
    exact hb.trans (Submodule.finrank_mono this)
  · right
    have hd : Disjoint (LinearMap.range matrixLieAdjoint) A := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨X, rfl⟩ hX
      obtain ⟨c, rfl⟩ : ∃ c : K, X = c • 1 := by
        by_contra hc
        exact h ⟨X, hX, hc⟩
      ext1 Y
      simp
    filter_upwards [eventually_eq_zero_of_disjoint_submodule A _ hd (LinearMap.mul K _ ∘ₗ (LinearMap.mul K _).flip) 1 (by ext1 T; ext1 Y; simp)] with b hb n hn e
    subst e
    have := hb _ ⟨ρ n, rfl⟩ (by
      convert sub_mem (hA n hn) h1 using 1
      ext1 Y
      simp [sub_mul, mul_assoc, ← map_mul])
    exact matrix_scalar_of_commute_all _ fun Y => sub_eq_zero.1 (LinearMap.congr_fun this Y)

omit [CompleteSpace K] in
lemma scalar_of_normal_finite_mod_scalars {p : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hb : HasMaximalConjugationSpan (Set.range ρ)) (hp : ∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1))
    (N : Subgroup E) [hN : N.Normal] [Finite (N.map (QuotientGroup.mk' (matrixGroupAdjoint ρ).ker))] : ∀ g ∈ N, ∃ c : K, ρ g = c • 1 := by
  rw [← Set.image_univ] at hb
  set π := QuotientGroup.mk' (matrixGroupAdjoint ρ).ker
  have hπ : ∀ g, π g = 1 ↔ matrixGroupAdjoint ρ g = 1 := fun g => QuotientGroup.eq_one_iff g
  have hs : ∀ᶠ a in 𝓝 1, ∀ n ∈ N, ρ n = a → π n = 1 := by
    have : ∀ t : N.map π, ∀ᶠ a in 𝓝 1, ∀ n, π n = t → ρ n = a → π n = 1 := by
      rintro ⟨_, m, hm, rfl⟩
      by_cases h : π m = 1
      · exact .of_forall fun a n e _ => e.trans h
      obtain ⟨Y, hY⟩ : ∃ Y, 1 * Y - matrixGroupAdjoint ρ m Y * 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        refine h ((hπ m).2 (LinearMap.ext fun Y => ?_))
        simpa using (sub_eq_zero.1 (hc Y)).symm
      have hc : Continuous fun a => a * Y - matrixGroupAdjoint ρ m Y * a := by fun_prop
      filter_upwards [hc.continuousAt.eventually_ne hY] with a ha n e e'
      have : matrixGroupAdjoint ρ (m * n⁻¹) = 1 := (hπ _).1 (by rw [map_mul, map_inv, e, mul_inv_cancel])
      have : matrixGroupAdjoint ρ m = matrixGroupAdjoint ρ n := by rw [← inv_mul_cancel_right m n, map_mul, this, one_mul]
      exact (ha (by simp [this, ← e', mul_assoc, ← map_mul])).elim
    filter_upwards [eventually_all.2 this] with a ha n hn e
    exact ha ⟨_, n, hn, rfl⟩ n rfl e
  haveI : (N.map π).Normal := hN.map _ (QuotientGroup.mk'_surjective _)
  by_contra hc
  obtain ⟨_, ⟨z, hz, rfl⟩, z1, z2⟩ := exists_central_ne_one_of_isPGroup (p := p) (N.map π) (by
    rintro ⟨_, n, hn, rfl⟩
    obtain ⟨k, hk⟩ := ((hp n).eventually hs).exists
    exact ⟨k, Subtype.ext (by simpa using hk _ (N.pow_mem hn _) (map_pow _ _ _))⟩) (by
    rintro g _ ⟨n, hn, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
    have := (((hp g).mul_const (ρ n)).mul (hp g⁻¹)).mul_const (ρ n⁻¹)
    rw [one_mul, mul_one, ← map_mul, mul_inv_cancel, map_one] at this
    filter_upwards [this.eventually hs] with k hk
    have := hk _ (N.mul_mem (hN.conj_mem n hn (g ^ p ^ k)) (N.inv_mem hn)) (by
      simp only [← inv_pow, map_mul, map_pow])
    simpa only [map_mul, map_inv, map_pow, mul_inv_eq_one] using this) (fun e => hc fun g hg => by
    rw [← matrixGroupAdjoint_eq_one, ← hπ, ← Subgroup.mem_bot, ← e]
    exact ⟨g, hg, rfl⟩)
  classical
  have ht := eq_top_of_conj_stable_of_not_scalar ρ (by omega) _ hb (Submodule.span K {1, ρ z}) (Submodule.subset_span (by simp)) (fun g _ Y hY => by
    obtain ⟨c, hc⟩ := (matrixGroupAdjoint_eq_one ρ _).1 ((hπ (g * z * g⁻¹ * z⁻¹)).1 (by
      simp only [map_mul, map_inv, z2, mul_inv_cancel]))
    have e : ρ g * ρ z * ρ g⁻¹ = c • ρ z := by
      have := congrArg (· * ρ z) hc
      simpa [← map_mul] using this
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hY
    refine Submodule.mem_span_pair.2 ⟨a, b * c, ?_⟩
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, e, smul_smul, mul_one, ← map_mul,
      mul_inv_cancel, map_one]) (ρ z) (Submodule.subset_span (by simp)) (fun e => z1 ((hπ z).2 ((matrixGroupAdjoint_eq_one ρ z).2 e)))
  have := finrank_span_le_card (R := K) ({1, ρ z} : Set _)
  rw [ht, finrank_top, finrank_matrix, Fintype.card_fin, finrank_self, Set.toFinset_insert, Set.toFinset_singleton] at this
  have := this.trans Finset.card_le_two
  nlinarith
end

theorem normalSubgroupsOfBigGroup_holds : NormalSubgroupsOfBigGroup := by
  intro p _ r E _ _ _ _ _ ρ hr hc hp hb N hN hcl
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨W, hW⟩ := not_forall.1 h
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one W.isClopen W.one_mem
  rcases normal_maximalSpan_or_eventually_scalar ρ hr hb (N ⊓ U.toSubgroup) with h1 | h1
  · refine (hW (h1.trans (Submodule.finrank_mono (Submodule.span_mono ?_)))).elim
    exact Set.image_mono (Set.image_mono fun x hx => ⟨hx.1, hU hx.2⟩)
  haveI : CompactSpace N := isCompact_iff_compactSpace.1 hcl.isCompact
  let φ := (QuotientGroup.mk' (matrixGroupAdjoint ρ).ker).comp N.subtype
  have ho : IsOpen (φ.ker : Set N) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have c1 : Continuous fun n : N => ρ n.1⁻¹ := by fun_prop
    filter_upwards [(c1.tendsto' 1 1 (by simp)).eventually h1,
      continuous_subtype_val.continuousAt.eventually (U.isOpen.mem_nhds U.one_mem)] with n a b
    exact (QuotientGroup.eq_one_iff _).2 ((matrixGroupAdjoint_eq_one ρ _).2 (a n ⟨n.2, b⟩ rfl))
  haveI := Subgroup.quotient_finite_of_isOpen _ ho
  haveI : Finite φ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at this
  exact scalar_of_normal_finite_mod_scalars ρ hr hb hp N

theorem normalSubgroupsOfBigGroup_of_hypothesis (_zp : PowersReducibleOfScalarOpenSubgroup) : NormalSubgroupsOfBigGroup := normalSubgroupsOfBigGroup_holds

end ProPGrothendieck.HyperbolicCurves
