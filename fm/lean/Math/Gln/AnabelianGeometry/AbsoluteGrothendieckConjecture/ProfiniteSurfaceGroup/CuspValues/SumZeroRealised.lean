import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.CharacterConstruction

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {U : Subgroup F}
  [Fintype (F ⧸ U)] {g n n1 : ℕ} {α β : Fin g → F} {x : Fin n → F} {cb : Fin n1 → Fin n}
  {tb : Fin n1 → F} {A : Type} [AddCommGroup A]

theorem R_z0_sum (s : surfaceGeneratorIndex₂ g n → Equiv.Perm (F ⧸ U)) (a : Fin n1 → A) :
    ∑ w : F ⧸ U, relatorFunction s (orbitBasepointLift (g := g) U cb tb a) w = ∑ b : Fin n1, a b := by
  have e : relatorFunction s (orbitBasepointLift (g := g) U cb tb a) = ∑ b, relatorFunction s (Pi.single (Sum.inr (Sum.inr (cb b)))
      (Pi.single (((tb b)⁻¹ : F) : F ⧸ U) (a b))) := by
    rw [← relatorHom_apply, orbitBasepointLift, map_sum]; rfl
  rw [e]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [relatorFunction_single_inr_inr]
  rw [Equiv.sum_comp (cuspPartialProd s (cb b))⁻¹ (fun w => (Pi.single (((tb b)⁻¹ : F) : F ⧸ U) (a b) : F ⧸ U → A) w)]
  simp [Pi.single_apply]

theorem exists_character_cusp_values_of_sum_eq_zero {m : ℕ} [NeZero m] (hx : PreAll α β x) (hU : IsOpen (U : Set F)) (hL : ListsCuspDoubleCosets x U cb tb)
    (a : Fin n1 → ZMod m) (ha : ∑ b : Fin n1, a b = 0) :
    ∃ l : F → ZMod m, CurveSurfaceGroup.IsLocallyConstantCharacter m U l ∧ ∀ b : Fin n1, l (cu U (tb b) (x (cb b))) = a b := by
  set ρ := MulAction.toPermHom F (F ⧸ U) with hρ
  set s : surfaceGeneratorIndex₂ g n → Equiv.Perm (F ⧸ U) :=
    Sum.elim (fun i => ρ (α i)) (Sum.elim (fun i => ρ (β i)) (fun c => ρ (x c))) with hs
  have hρrel : rel (fun i => ρ (α i)) (fun i => ρ (β i)) (fun c => ρ (x c)) = 1 := by
    rw [← AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel, hx.1, map_one]
  have hT : ∀ K : Subgroup (Equiv.Perm (F ⧸ U)), (∀ i, s (Sum.inl i) ∈ K) →
      (∀ i, s (Sum.inr (Sum.inl i)) ∈ K) → (∀ c, s (Sum.inr (Sum.inr c)) ∈ K) →
      ∀ y y' : F ⧸ U, ∃ γ ∈ K, γ y = y' := by
    intro K h1 h2 h3 y y'
    obtain ⟨s1, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨s2, rfl⟩ := QuotientGroup.mk_surjective y'
    refine ⟨ρ (s2 * s1⁻¹), map_mem_of_generators_mem hx ρ (rho_lc hU) K h1 h2 h3 _, ?_⟩
    show (s2 * s1⁻¹) • ((s1 : F) : F ⧸ U) = _
    rw [MulAction.Quotient.smul_coe, smul_eq_mul]; simp
  obtain ⟨z1, hz1, hR1⟩ := exists_relatorFunction_eq_of_sum_eq_zero s (zeroOrbitSumLifts U x cb tb)
    (fun i δ => by intro b; simp [cuspOrbitSum])
    (fun i δ => by intro b; simp [cuspOrbitSum])
    (fun c v c0 => by intro b; exact CS_x c v c0 b) hT ((1 : F) : F ⧸ U)
    (-relatorFunction s (orbitBasepointLift (g := g) U cb tb a))
    (by simp only [Pi.neg_apply, Finset.sum_neg_distrib, R_z0_sum, ha, neg_zero])
  set z := orbitBasepointLift (g := g) U cb tb a + z1 with hz
  have hRz : relatorFunction s z = 0 := by rw [hz, relatorFunction_add, hR1, add_neg_cancel]
  have hz1' : ∀ b, cuspOrbitSum U x cb tb z1 b = 0 := hz1
  have hCS : ∀ b, cuspOrbitSum U x cb tb z b = a b := by
    intro b; rw [hz, cuspOrbitSum_add, CS_z0 hL hU, hz1' b, add_zero]
  have hrel : relatorOnLifts s z = 1 := by
    refine permWreathProduct.ext ?_ ?_
    · exact hRz
    · rw [rel_σ]; exact hρrel
  obtain ⟨t, ⟨htl, hta, htb, htx⟩, -⟩ := hx.2 (permWreathProduct (F ⧸ U) (ZMod m)) (fun i => wreathLift s z (Sum.inl i))
    (fun i => wreathLift s z (Sum.inr (Sum.inl i))) (fun c => wreathLift s z (Sum.inr (Sum.inr c))) hrel
  have hσ : ∀ f, (t f).σ = ρ f := by
    obtain ⟨t0, -, hu⟩ := hx.2 (Equiv.Perm (F ⧸ U)) _ _ _ hρrel
    have e1 := hu ρ ⟨rho_lc hU, fun i => rfl, fun i => rfl, fun c => rfl⟩
    have e2 := hu (wreathPermHom.comp t) ⟨by rw [MonoidHom.coe_comp]; exact htl.comp _,
      fun i => by rw [MonoidHom.comp_apply, hta]; rfl, fun i => by rw [MonoidHom.comp_apply, htb]; rfl,
      fun c => by rw [MonoidHom.comp_apply, htx]; rfl⟩
    intro f
    exact congrArg (fun φ : F →* Equiv.Perm (F ⧸ U) => φ f) (e2.trans e1.symm)
  refine ⟨fun w => (t w).f ((1 : F) : F ⧸ U), ⟨?_, ?_⟩, ?_⟩
  · exact (htl.comp (fun P : permWreathProduct (F ⧸ U) (ZMod m) => P.f ((1 : F) : F ⧸ U))).comp_continuous
      continuous_subtype_val
  · intro u hu v _
    show (t (u * v)).f _ = _
    rw [map_mul, permWreathProduct_mul_f, hσ, toPermHom_inv_apply_one]
    congr 2
    rw [QuotientGroup.eq]; simpa using hu
  · intro b
    show (t (cu U (tb b) (x (cb b)))).f _ = _
    rw [← hCS b]
    unfold cu
    rw [conj_pow, map_mul, map_mul, map_pow, map_inv, permWreathProduct_conj_f]
    · rw [permWreathProduct_pow_f]
      simp only [hσ]
      rw [toPermHom_inv_apply_one, htx]
      rfl
    · rw [permWreathProduct_pow_perm]
      simp only [hσ]
      rw [toPermHom_inv_apply_one]
      have := toPermHom_pow_relIndex_inv_fixes (U := U) (tb b) (x (cb b))
      rw [Equiv.Perm.inv_eq_iff_eq] at this
      exact this.symm

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
