import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
open scoped TensorProduct

theorem mem_range_algebraMap_of_fixed_by_automorphisms {F F' : Type} [Field F] [IsAlgClosed F] [Field F'] [CharZero F'] [IsAlgClosed F'] [Algebra F F'] (c : F')
    (h : ∀ σ : F' ≃+* F', (∀ d, σ (algebraMap F F' d) = algebraMap F F' d) → σ c = c) : c ∈ Set.range (algebraMap F F') := by
  by_contra hc
  have ht : Transcendental F c := fun ha =>
    hc (minpoly.mem_range_of_degree_eq_one F c (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible ha.isIntegral)))
  have hs : AlgebraicIndepOn F id ({c} : Set F') := (algebraicIndependent_unique_type_iff).2 ht
  obtain ⟨t, hct, hb⟩ := exists_isTranscendenceBasis_superset hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hb
  let n : MvPolynomial t F →ₐ[F] MvPolynomial t F := MvPolynomial.aeval fun i => -MvPolynomial.X i
  have hn : n.comp n = AlgHom.id F _ := by
    ext1 i
    simp [n]
  let e := (hb.1.aevalEquiv.symm.trans (AlgEquiv.ofAlgHom n n hn hn)).trans hb.1.aevalEquiv
  have h1 := h (IsAlgClosure.equivOfEquiv F' F' e.toRingEquiv) fun d => by
    rw [IsScalarTower.algebraMap_apply F (Algebra.adjoin F (Set.range ((↑) : t → F'))) F' d,
      IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg _ (e.commutes d)
  have h2 := IsAlgClosure.equivOfEquiv_algebraMap F' F' e.toRingEquiv (hb.1.aevalEquiv (MvPolynomial.X ⟨c, hct rfl⟩))
  have h3 : e.toRingEquiv (hb.1.aevalEquiv (MvPolynomial.X ⟨c, hct rfl⟩)) = hb.1.aevalEquiv (-MvPolynomial.X ⟨c, hct rfl⟩) := by
    simp [e, n]
  rw [h3, hb.1.algebraMap_aevalEquiv, hb.1.algebraMap_aevalEquiv, map_neg, MvPolynomial.aeval_X] at h2
  have h4 : c = -c := h1.symm.trans h2
  exact hc ⟨0, by rw [map_zero, self_eq_neg.1 h4]⟩

theorem linearIndependent_of_semilinear_extensions_artin {F F' U I : Type} [Field F] [IsAlgClosed F] [Field F'] [CharZero F'] [IsAlgClosed F'] [Algebra F F']
    [Field U] [Algebra F U] [Algebra F' U] [IsScalarTower F F' U] (f : I → U) (hf : LinearIndependent F f)
    (h : ∀ σ : F' ≃+* F', (∀ d, σ (algebraMap F F' d) = algebraMap F F' d) →
      ∃ τ : U →+* U, (∀ c, τ (algebraMap F' U c) = algebraMap F' U (σ c)) ∧ ∀ i, τ (f i) = f i) :
    LinearIndependent F' f := by
  classical
  rw [linearIndependent_iff'] at hf ⊢
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro c hc
    have h0 : c j = 0 := by
      by_contra hne
      have hc' : f j + ∑ i ∈ s, (c i / c j) • f i = 0 := by
        have := congrArg (fun x => (c j)⁻¹ • x) hc
        simpa [Finset.sum_insert hj, Finset.smul_sum, smul_smul, hne, div_eq_inv_mul] using this
      have hr : ∀ i ∈ s, c i / c j ∈ Set.range (algebraMap F F') := fun i hi => mem_range_algebraMap_of_fixed_by_automorphisms _ fun σ hσ => by
        obtain ⟨τ, h1, h2⟩ := h σ hσ
        have h3 := congrArg τ hc'
        simp only [map_add, map_sum, map_zero, Algebra.smul_def, map_mul, h1, h2] at h3
        simp only [Algebra.smul_def] at hc'
        refine sub_eq_zero.1 (ih (fun i => σ (c i / c j) - c i / c j) ?_ i hi)
        simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
        linear_combination h3 - hc'
      choose! d hd using hr
      have := hf (insert j s) (fun i => if i = j then 1 else d i) (by
        rw [Finset.sum_insert hj, if_pos rfl, one_smul, ← hc']
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (fun e : i = j => hj (e ▸ hi)), ← hd i hi, algebraMap_smul]) j (Finset.mem_insert_self _ _)
      simp at this
    rw [Finset.sum_insert hj, h0, zero_smul, zero_add] at hc
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [h0, ih c hc i hi]

omit [CharZero k] in
theorem constantExtension_fixed_elements : ConstantExtensionFixedElements k k' := by
  intro ι K U _ _ _ _ J hJ y hy
  let _ : Algebra k k' := ι.toAlgebra
  let _ : Algebra k U := ((algebraMap k' U).comp ι).toAlgebra
  have : IsScalarTower k k' U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let J' : K →ₐ[k] U := { J with commutes' := hJ.cst }
  have hex : ∀ σ : k' ≃+* k', (∀ d, σ (ι d) = ι d) →
      ∃! τ : U →+* U, (∀ z, τ (J z) = J z) ∧ ∀ c, τ (algebraMap k' U c) = algebraMap k' U (σ c) := fun σ hσ =>
    constantExtension_map k k' ι K U J hJ ι K U J hJ rfl (RingHom.id K) (RingEquiv.refl k) σ (fun _ => rfl) fun c => (hσ c).symm
  have hfix : ∀ σ : k' ≃+* k', (∀ d, σ (ι d) = ι d) →
      ∃ τ : U →+* U, (∀ c, τ (algebraMap k' U c) = algebraMap k' U (σ c)) ∧ (∀ z, τ (J z) = J z) ∧ τ y = y := fun σ hσ => by
    obtain ⟨τ, h1, h2⟩ := (hex σ hσ).exists
    obtain ⟨τ', h1', h2'⟩ := (hex σ.symm fun d => σ.symm_apply_eq.2 (hσ d).symm).exists
    have hid : τ.comp τ' = RingHom.id U := (hex (RingEquiv.refl k') fun _ => rfl).unique
      ⟨fun z => by simp [h1, h1'], fun c => by simp [h2, h2']⟩ ⟨fun _ => rfl, fun _ => rfl⟩
    have hb : Function.Bijective τ := ⟨τ.injective, fun u => ⟨τ' u, RingHom.congr_fun hid u⟩⟩
    exact ⟨τ, h2, h1, hy σ (RingEquiv.ofBijective τ hb) h2 h1⟩
  by_contra hne
  have hy0 : y ≠ 0 := fun e => hne ⟨0, by rw [map_zero, e]⟩
  let B := Module.Basis.ofVectorSpace k K
  let L : K →ₗ[k] U := (LinearMap.mulLeft k y).comp J'.toLinearMap
  have hL : ∀ z, L z = y * J z := fun _ => rfl
  have hli : LinearIndependent k (Sum.elim (fun i => J (B i)) fun i => y * J (B i)) := by
    refine linearIndependent_sum.2 ⟨B.linearIndependent.map' J'.toLinearMap (LinearMap.ker_eq_bot.2 J.injective),
      B.linearIndependent.map' L (LinearMap.ker_eq_bot.2 fun u v e => J.injective (mul_left_cancel₀ hy0 e)), ?_⟩
    refine Disjoint.mono (b := LinearMap.range J'.toLinearMap) (d := LinearMap.range L) ?_ ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨B i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨B i, rfl⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, hu⟩ ⟨v, rfl⟩
      by_cases hv : v = 0
      · rw [hv, map_zero]
      · have hu' : J u = y * J v := hu
        exact absurd ⟨u / v, by rw [map_div₀, hu', mul_div_cancel_right₀ _ ((map_ne_zero J).2 hv)]⟩ hne
  have hli' := linearIndependent_of_semilinear_extensions_artin (F' := k') _ hli fun σ hσ => by
    obtain ⟨τ, h1, h2, h3⟩ := hfix σ hσ
    refine ⟨τ, h1, ?_⟩
    rintro (i | i)
    · exact h2 _
    · simp only [Sum.elim_inr, map_mul, h2, h3]
  have hsp : ∀ r ∈ Algebra.adjoin k' (Set.range J), r ∈ Submodule.span k' (Set.range fun i => J (B i)) := fun r hr => by
    have h1 : r ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range J)) := hr
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_le.2 ?_ h1
    intro u hu
    obtain ⟨z, rfl⟩ : u ∈ MonoidHom.mrange J := Submonoid.closure_le.2 (fun _ h => h) hu
    refine Submodule.span_le_restrictScalars k k' _ ?_
    have h2 := Submodule.apply_mem_span_image_of_mem_span J'.toLinearMap (B.mem_span z)
    rwa [← Set.range_comp] at h2
  obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 (hJ.gen ▸ mem_top (x := y))
  have hs0 : s ≠ 0 := fun h => hy0 (by rw [e, h, div_zero])
  have e' : r = y * s := by rw [e, div_mul_cancel₀ _ hs0]
  have h2 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulLeft k' y) (hsp s hs)
  rw [← Set.range_comp] at h2
  exact mul_ne_zero hy0 hs0 (Submodule.disjoint_def.1 (linearIndependent_sum.1 hli').2.2 _ (e' ▸ hsp r hr) h2)
end ProPGrothendieck
