import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.SingleLevel.OpenSubgroupField

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F1 M M1 : Type} [Group F] [Group F1] [Field M] [Algebra (Qb p) M] [Field M1] [Algebra (Qb p) M1]
  {π : GaM M →* F} {U : Subgroup F} {q : U →* F1} {π1 : GaM M1 →* F1}
  {i : AlgebraicClosure M1 ≃+* AlgebraicClosure M}
  {F' M' M1' : Type} [Group F'] [TopologicalSpace F'] [Field M'] [Algebra (Qb p) M'] [Field M1']
  [Algebra (Qb p) M1'] {π' : GaM M' →* F'} {U' : Subgroup F'} {q' : U' →* F1} {π1' : GaM M1' →* F1}
  {i' : AlgebraicClosure M1' ≃+* AlgebraicClosure M'} {σ : padicAbsGaloisGroup p} {φ : F ≃* F'}

theorem exists_restriction_of_algebraicClosure_equiv {K K' : Type} [Field K] [Field K'] (Ψ : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (e1 : ∀ m : K, ∃ m' : K', algebraMap K' (AlgebraicClosure K') m' = Ψ (algebraMap K (AlgebraicClosure K) m))
    (e2 : ∀ m' : K', ∃ m : K, Ψ (algebraMap K (AlgebraicClosure K) m) = algebraMap K' (AlgebraicClosure K') m') :
    ∃ ψ : K ≃+* K', ∀ m : K, Ψ (algebraMap K (AlgebraicClosure K) m) = algebraMap K' (AlgebraicClosure K') (ψ m) := by
  choose f hf1 using e1
  choose f' hf2 using e2
  have i1 := (algebraMap K (AlgebraicClosure K)).injective
  have i2 := (algebraMap K' (AlgebraicClosure K')).injective
  exact ⟨{ toFun := f
           invFun := f'
           left_inv := fun m => i1 (Ψ.injective (by rw [hf2, hf1]))
           right_inv := fun m => i2 (by rw [hf1, hf2])
           map_mul' := fun a b => i2 (by simp only [map_mul, hf1])
           map_add' := fun a b => i2 (by simp only [map_add, hf1]) }, fun m => (hf1 m).symm⟩

theorem exists_semilinear_inducing_of_levelInducing (h : identifiesOpenSubgroupField p π U q π1 i) (h' : identifiesOpenSubgroupField p π' U' q' π1' i') (hU : ∀ d : F, d ∈ U ↔ φ d ∈ U')
    (hq : ∀ (u : U) (u' : U'), (u' : F') = φ u → q u = q' u') (hk : ∀ u' : U', q' u' = 1 ↔ InO p U' u')
    {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} (hΨ : LvI p π π' σ φ U' Ψ) :
    ∃ ψ : M1 ≃+* M1', Semi p σ ψ ∧ Ind π1 π1' ψ ((i.trans Ψ).trans i'.symm) (MulEquiv.refl F1) := by
  obtain ⟨k1, k2, k3⟩ := hΨ
  obtain ⟨ψ, hψ⟩ := exists_restriction_of_algebraicClosure_equiv ((i.trans Ψ).trans i'.symm) (fun m => by
    obtain ⟨m', hm⟩ := (h'.fx (Ψ (i (algebraMap M1 (AlgebraicClosure M1) m)))).2 fun γ' hγ' => by
      obtain ⟨γ, a1, a2⟩ := k3 γ' hγ'
      rw [a2, (h.fx _).1 ⟨m, rfl⟩ γ ((hU _).2 a1)]
    exact ⟨m', by simp [← hm]⟩) (fun m' => by
    obtain ⟨m, hm⟩ := (h.fx (Ψ.symm (i' (algebraMap M1' (AlgebraicClosure M1') m')))).2 fun γ hγ => by
      obtain ⟨γ', a1, a2, -⟩ := k2 γ ((hU _).1 hγ)
      have a3 : π' γ' ∈ U' := by
        have := U'.mul_mem ((hU _).1 hγ) (U'.inv_mem a2)
        simpa using this
      apply Ψ.injective
      rw [← a1, Ψ.apply_symm_apply, (h'.fx _).1 ⟨m', rfl⟩ γ' a3]
    exact ⟨m, by simp [hm]⟩)
  refine ⟨ψ, fun s => (algebraMap M1' (AlgebraicClosure M1')).injective (i'.injective ?_), hψ, fun γ1 γ1' h1 => ?_⟩
  · rw [← hψ, h'.cs, ← k1, ← h.cs]
    simp
  · obtain ⟨γ, h3, h4⟩ := h.up γ1
    obtain ⟨γ', a1, a2⟩ := k2 γ ((hU _).1 h3)
    have a3 : π' γ' ∈ U' := by
      obtain ⟨a2, -⟩ := a2
      have := U'.mul_mem ((hU _).1 h3) (U'.inv_mem a2)
      simpa using this
    have a4 := (hk ((⟨_, a3⟩ : U')⁻¹ * ⟨_, (hU _).1 h3⟩)).2 a2
    rw [map_mul, map_inv, inv_mul_eq_one] at a4
    rw [MulEquiv.refl_apply, h.qq γ1 γ ⟨_, h3⟩ h4 rfl, hq ⟨_, h3⟩ ⟨_, (hU _).1 h3⟩ rfl, ← a4]
    refine h'.qq γ1' γ' ⟨_, a3⟩ (fun z => ?_) rfl
    obtain ⟨z, rfl⟩ := ((i.trans Ψ).trans i'.symm).surjective z
    rw [h1]
    simp [a1, h4]
end

section
variable {F F' F1 : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] [Group F1]
  [TopologicalSpace F1]

theorem eq_one_iff_mem_pResidual_of_maxProP {U : Subgroup F} {q : U →* F1} (h : Up p U q) (u : U) : q u = 1 ↔ InO p U u :=
  (h.2.2 u).trans ⟨fun k => ⟨u.2, k⟩, fun ⟨_, k⟩ => k⟩

theorem exists_maxProP_quotient_transport {U : Subgroup F} {U' : Subgroup F'} {q' : U' →* F1} (h : Up p U' q') (φ : F ≃* F')
    (hc : Continuous φ) (hc' : Continuous φ.symm) (hU : ∀ d : F, d ∈ U ↔ φ d ∈ U') :
    ∃ q : U →* F1, Up p U q ∧ ∀ (u : U) (u' : U'), (u' : F') = φ u → q u = q' u' := by
  let j : U ≃* U' :=
    { toFun := fun u => ⟨φ u, (hU _).1 u.2⟩
      invFun := fun u => ⟨φ.symm u, (hU _).2 (by simp)⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  have j1 : Continuous j := (hc.comp continuous_subtype_val).subtype_mk _
  have j2 : Continuous j.symm := (hc'.comp continuous_subtype_val).subtype_mk _
  refine ⟨q'.comp j.toMonoidHom, ⟨h.1.comp j1, h.2.1.comp j.surjective, fun u => (h.2.2 (j u)).trans
    ⟨fun k V a1 a2 a3 => ?_, fun k V a1 a2 a3 => ?_⟩⟩, fun u u' e => congrArg q' (Subtype.ext e.symm)⟩
  · have := k (V.comap j.symm.toMonoidHom) (a1.comap _) (a2.preimage j2)
      (by rwa [V.index_comap_of_surjective (f := j.symm.toMonoidHom) j.symm.surjective])
    simpa using this
  · exact k (V.comap j.toMonoidHom) (a1.comap _) (a2.preimage j1)
      (by rwa [V.index_comap_of_surjective (f := j.toMonoidHom) j.surjective])
end

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
