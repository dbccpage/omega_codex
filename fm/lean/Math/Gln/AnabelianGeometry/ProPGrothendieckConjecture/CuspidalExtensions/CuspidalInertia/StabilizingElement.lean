import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime]
section
variable {C : FunctionFieldGaloisData} {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem carriesPlace_self_of_stabilises {γ : C.G} {V : Place C.k C.M} {O : ValuationSubring C.Ω} (hO : O.comap (algebraMap C.M C.Ω) = V.1) (h : ∀ z, z ∈ O ↔ γ z ∈ O) :
    carriesPlace₅ γ V V := fun z z' e => by
  rw [← hO]
  show _ ∈ O ↔ _ ∈ O
  rw [← e]; exact h _
theorem mem_iff_pow_apply_mem_valuationSubring {γ : C.G} {O : ValuationSubring C.Ω} (h : ∀ z, z ∈ O ↔ γ z ∈ O) (m : ℕ) (z) : z ∈ O ↔ (γ ^ m) z ∈ O := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', ih]; exact h _
theorem Ine_pow {V : Place C.k C.M} {O} {δ : C.H} (h : Ine V O δ) (m : ℕ) : Ine V O (δ ^ m) :=
  ⟨h.1, fun z => by have := mem_iff_pow_apply_mem_valuationSubring (γ := geometricGaloisInclusion₃ C δ) h.2 m z; rwa [← map_pow] at this⟩
theorem map_conj_inertia_generator_eq_cyclotomic (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε} {V : Place C.k C.M} {O} {γ : C.G} {ν δ : C.H} (hε : Eps p ε) (hν : NuO p ε V O ν)
    (h : ∀ z, z ∈ O ↔ γ z ∈ O) (hδ : geometricGaloisInclusion₃ C δ = γ * geometricGaloisInclusion₃ C ν * γ⁻¹) (e : Multiplicative ℤ_[p] →ₜ* P) (he : e (ofAdd 1) = π ν) :
    π δ = e (ofAdd (cy p C.L C.Ω γ : ℤ_[p])) :=
  puncturedCurve_key hP hπ hε hν (inertia_conj_of_carriesPlace O h hν.1 (carriesPlace_self_of_stabilises hν.1.1 h) hδ) (actsOnUniformiserRoots_cyclotomic_of_conj hε hν (carriesPlace_self_of_stabilises hν.1.1 h) hδ) e.toMonoidHom he
theorem exists_inertia_generator_conj {ε} {V : Place C.k C.M} {O} {ν : C.H} (hν : NuO p ε V O ν) (g : C.H) : ∃ O', NuO p ε V O' (g * ν * g⁻¹) := by
  obtain ⟨O', h⟩ := exists_inertia_conj_of_carriesPlace (γ := geometricGaloisInclusion₃ C g) (δ' := g * ν * g⁻¹) (V' := V) hν.1
    (fun z z' e => by rw [(algebraMap C.M C.Ω).injective (e.symm.trans (g.commutes z))]) rfl
  refine ⟨O', h, fun t k r ht hr => ?_⟩
  obtain ⟨r, rfl⟩ := g.surjective r
  show g (ν (g.symm (g r))) = _
  rw [g.symm_apply_apply, hν.2 t k r ht (g.injective (by rw [map_pow, hr, g.commutes])), map_mul, g.commutes]
theorem exists_quotient_inertia_eq_generator_pow (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε} {V : Place C.k C.M} {O} {ν δ : C.H} (hε : Eps p ε) (hν : NuO p ε V O ν)
    (hI : Ine V O δ) (N : OpenNormalSubgroup P) : ∃ m : ℕ, QuotientGroup.mk' N.toSubgroup (π δ) = QuotientGroup.mk' N.toSubgroup (π ν) ^ m := by
  have := puncturedCurve_functionField_charZero C
  have hp : p.Prime := Fact.out
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  obtain ⟨k, hk⟩ := hP N.toOpenSubgroup
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hn.ne'⟩
  have := finite_quotient_openNormalSubgroup N
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
  have t0 : algebraMap C.M C.Ω t ≠ 0 := (map_ne_zero _).2 ht.1
  have r0 : r ≠ 0 := fun h => t0 (by rw [← hr, h, zero_pow hn.ne'])
  obtain ⟨m, -, hm⟩ := (((hε k).1.map_of_injective (algebraMap C.k C.M).injective).map_of_injective (algebraMap C.M C.Ω).injective).eq_pow_of_pow_eq_one
    (ξ := δ r / r) (by rw [div_pow, ← map_pow, hr, δ.commutes, div_self t0])
  exact ⟨m, (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.2 O ν δ t k m r (P ⧸ N.toSubgroup) ((QuotientGroup.mk' N.toSubgroup).comp π) hν hI ht (dvd_of_eq hk)
    ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous hπ) hr (by rw [hm, div_mul_cancel₀ _ r0])⟩
theorem map_eq_one_of_unramified_outside (hP : IsProPGroup₃ p P) {θ : C.H →* P} (hθ : Continuous θ) {S : Finset (Place C.k C.M)} (h : ∀ V O δ, V ∉ S → Ine V O δ → θ δ = 1) {δ} (hδ : FixesMaxProPUnramifiedExtension p S δ) :
    θ δ = 1 := eq_of_forall_openNormal_quotient_eq fun N => by
  obtain ⟨k, hk⟩ := hP N.toOpenSubgroup
  rw [map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine hδ (N.toSubgroup.comap θ) inferInstance (N.isOpen.preimage hθ) ?_ fun V O δ h1 h2 => ?_
  · obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Fact.out).1 (((N.toSubgroup.index_comap θ).symm ▸ N.toSubgroup.relIndex_dvd_index_of_normal θ.range).trans (dvd_of_eq hk))
    exact ⟨e, he⟩
  · rw [Subgroup.mem_comap, h V O δ h1 h2]; exact one_mem _
end
variable {g n : ℕ} {B F E B' P E' B'' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Pf F]
  [Group E] [TopologicalSpace E] [Pf E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E']
  [Group B''] [TopologicalSpace B''] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}
  {M : Mx χ g n F E} {r : B' →* E} {r' : B'' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r' P' E'')
theorem exists_Bl_conj_eq_kernelConj (hCU : HyperbolicSurfaceCuspLemma) (hn : 2 < 2 * g + n) (e : E') : ∃ β q, (⟨A.N.S, A.φ, hn, A.onto, A.ker⟩ : FilledCuspSurfaceGroup p g n P F).IsLastCuspAutomorphism β ∧
    β.2.2 = χ (M.π (r (A.N.π e))) ∧ ∀ y, q * β.1 y * q⁻¹ = KernelConj A.N e y := by
  obtain ⟨d, h1, h2⟩ := exists_mem_subgroupD_proj_eq A (A.N.π e)
  obtain ⟨q, hq⟩ := (A.N.ex (e * d⁻¹)).1 (by simp [h2])
  refine ⟨(KernelConj A.N d, KernelConj M (A.f d), χ (M.π (r (A.N.π d)))), q, ⟨continuous_kernelConj_apply A.N continuous_const continuous_id, phi_kernelConj_eq_kernelConj_phi A d, h1.2,
    exists_perm_isConj_cusp_generators hCU A.N.S (by omega) _ _ (A.N.mark d _ (j_kernelConj A.N d)).1⟩, by rw [h2], fun y => ?_⟩
  rw [← eq_mul_inv_iff_mul_eq.1 hq, map_mul, kernelConj_j_eq_conj]; rfl
theorem exists_continuousMulEquiv_of_isConj_last_cusp (θ : P →ₜ* P') (h : ∀ q, A'.φ (θ q) = A.φ q) (y) (hy : IsConj (A'.N.S.c (Fin.last n) (ofAdd 1)) (θ y)) : ∃ α : P ≃ₜ* P', ∀ q, α q = θ q := by
  have hs : Function.Surjective θ := by
    have := (finite_quotients_auxiliary_lemma_holds p P' A'.N.S.pro θ.toMonoidHom.range).1 fun l hl h1 => by
      have h2 : l (A'.N.S.c (Fin.last n) (ofAdd 1)) = 1 := (isConj_iff_eq.1 (l.map_isConj hy)).trans (h1 _ ⟨y, rfl⟩)
      have h3 : (A'.φ.toMonoidHom.ker : Set P') ⊆ l.ker := by
        rw [A'.ker]
        exact closure_minimal (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact h2))) (hl.isClosed_fiber 1)
      ext x
      obtain ⟨z, hz⟩ := A.onto (A'.φ x)
      have h4 : l (x * (θ z)⁻¹) = 1 := h3 (show A'.φ _ = 1 by simp [h, hz])
      rw [map_mul, map_inv, h1 (θ z) ⟨z, rfl⟩] at h4
      simpa using h4
    intro x
    exact (isCompact_range θ.continuous).isClosed.closure_subset (this x)
  obtain ⟨ψ, p1, p2, p3⟩ := (surfaceUniversalProperty_holds p g _ P' A'.N.S P A.N.S.pro _ _ _ A.N.S.one).exists
  have ψs : Function.Surjective ψ := fun x => by
    refine closure_minimal (t := (ψ.toMonoidHom.range : Set P)) (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_))
      (isCompact_range ψ.continuous).isClosed (A.N.S.dense x)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, p1 i⟩, ⟨_, p2 i⟩, ⟨_, p3 i⟩]
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p g _ P A.N.S (ψ.comp θ) (ψs.comp hs)
  have hi : Function.Injective θ := fun a b e => τ.injective (by rw [hτ, hτ]; exact congrArg ψ e)
  let a := MulEquiv.ofBijective θ.toMonoidHom ⟨hi, hs⟩
  exact ⟨⟨a, θ.continuous, (Continuous.homeoOfEquivCompactToT2 (f := a.toEquiv) θ.continuous).symm.continuous⟩, fun _ => rfl⟩
theorem eq_one_of_isConj_lastCusp (hn : 2 < 2 * g + n) (n0 : n = 0) (α : P ≃ₜ* P') (h : ∀ q, A'.φ (α q) = A.φ q) (v : ℤ_[p])
    (hy : IsConj (A'.N.S.c (Fin.last n) (ofAdd 1)) (α (A.N.S.c (Fin.last n) (ofAdd v)))) : v = 1 := by
  subst n0
  let a : P' →ₜ* P := ⟨α.symm.toMulEquiv.toMonoidHom, α.symm.continuous⟩
  have k : ∀ i, IsConj (A.N.S.c i (ofAdd v)) (a (A'.N.S.c i (ofAdd 1))) := fun i => by
    rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
    have := (a.toMonoidHom.map_isConj hy).symm
    rwa [show a.toMonoidHom (α _) = _ from α.symm_apply_apply _] at this
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p g 1 1 P' P A'.N.S A.N.S a
  obtain ⟨v1, -, v3⟩ := hu fun i => mem_closure_normalClosure_of_isConj_cusp _ (k i)
  have g0 : 0 < g := by omega
  rw [← v3 v (Function.Embedding.refl _) one_pos g0 k fun a h => absurd ⟨a, rfl⟩ h]
  obtain ⟨l, l1, l2, l3⟩ := exists_padic_character_trivial_on_cusps M.S (Pi.single ⟨0, g0⟩ 1) 0
  obtain ⟨m, m1, m2, m3⟩ := exists_padic_character_trivial_on_cusps M.S 0 (fun _ => 1)
  have k' : ∀ (l : F →ₜ* Multiplicative ℤ_[p]) i t, (l.comp A.φ) (A.N.S.c i t) = 1 := fun l i t => by
    rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
    exact (congrArg l (phi_last_cusp_generator_eq_one A (toAdd t))).trans (map_one l)
  have e : ∀ l : F →ₜ* Multiplicative ℤ_[p], (l.comp A.φ) ∘ a = l ∘ A'.φ := fun l => funext fun x =>
    congrArg l ((h _).symm.trans (congrArg A'.φ (α.apply_symm_apply x)))
  have := v1 _ _ (k' l) (k' m)
  rw [e, e, A'.orientationCompat l m l3 m3, show A.N.S.om (l.comp A.φ) (m.comp A.φ) = _ from A.orientationCompat l m l3 m3] at this
  have o : M.S.om l m = 1 := by simp [ProPSurfaceGroup.om, l1, l2, m1, m2]
  rw [o, mul_one] at this
  exact this.symm
theorem exists_stabilising_element_same_image (hCU : HyperbolicSurfaceCuspLemma) (hn : 2 < 2 * g + n) {C : FunctionFieldGaloisData} {i : C.G →* E'} {S b ε π} (D : IsProPCurveGroupWithData A.N C i S b ε π) {X} {ν : C.H} (hν : NuO p ε (b (Fin.last n)) X ν)
    (hc : π ν = A.N.S.c (Fin.last n) (ofAdd 1)) (y : C.G) (hy : i y ∈ LastCuspNormalisingLifts A) :
    ∃ x : C.G, (∀ z, z ∈ X ↔ x z ∈ X) ∧ A.N.π (i x) = A.N.π (i y) ∧ A.f (i x) = A.f (i y) := by
  obtain ⟨ic, -, hχ, hε, hπ, hb, hi⟩ := D
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = A.N.j (π δ) := hi
  replace hχ : ∀ γ, χ (M.π (r (A.N.π (i γ)))) = cy p C.L C.Ω γ := hχ
  have cu := (hCU p g _ P A.N.S (by omega)).2.2 (Fin.last n)
  have cj : ∀ (γ : C.G) (δ : C.H), geometricGaloisInclusion₃ C δ = γ * geometricGaloisInclusion₃ C ν * γ⁻¹ → π δ = KernelConj A.N (i γ) (A.N.S.c (Fin.last n) (ofAdd 1)) := fun γ δ e =>
    A.N.inj (by rw [j_kernelConj, ← hi, e, ← hc, ← hi, map_mul, map_mul, map_inv])
  obtain ⟨c, -, c1⟩ := exists_conj_geometricGaloisInclusion y
  have c2 := cj _ _ (c1 ν)
  rw [hy.2, mul_one, hχ] at c2
  obtain ⟨W, hW⟩ := exists_carriesPlace₂ y (b (Fin.last n))
  have hX : ∀ z, z ∈ X ↔ y z ∈ X.comap y.symm.toRingEquiv.toRingHom := fun z => Iff.of_eq (congrArg (· ∈ X) (y.symm_apply_apply _).symm)
  have hI := inertia_conj_of_carriesPlace _ hX hν.1 hW (c1 ν)
  obtain rfl : b (Fin.last n) = W := by
    by_cases h : W ∈ S
    · obtain ⟨a, rfl⟩ := (hb.2.1 _).1 h
      induction a using Fin.lastCases with
      | last => rfl
      | cast a =>
        obtain ⟨μ, h1, h2⟩ := hb.2.2 a.castSucc
        have h3 := A.φ.toMonoidHom.map_isConj (isConj_cyclotomic_map_conj_inertia_generator A.N.S.pro hπ.1 hε ⟨X, hν⟩ h1 hW (c1 ν) _ h2)
        rw [c2] at h3
        have h4 := (isConj_map_ofAdd_of_isConj_one A.φ.toMonoidHom A.φ.continuous _ _ (A.old a) _).trans h3
        rw [show A.φ.toMonoidHom _ = 1 from phi_last_cusp_generator_eq_one A _, isConj_one_left] at h4
        exact absurd (((hCU p g n F M.S hn).2.2 a).1 (a₂ := 1) (h4.trans (map_one _).symm)) (cy p C.L C.Ω y).ne_zero
    · rw [(hπ.2.2 _).2 fun N _ _ _ hU => hU _ _ _ h hI] at c2
      exact absurd (cu.1 (a₂ := 1) (c2.symm.trans (map_one _).symm)) (cy p C.L C.Ω y).ne_zero
  obtain ⟨d, hd⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε _ hε).2.1 _ X hI.1 hν.1.1
  have st : ∀ z, z ∈ X ↔ (geometricGaloisInclusion₃ C d * y) z ∈ X := fun z => (hX z).trans (hd _)
  have e1 : A.N.π (i (geometricGaloisInclusion₃ C d * y)) = A.N.π (i y) := by rw [map_mul, map_mul, hi, Mx_proj_comp_j, one_mul]
  refine ⟨_, st, e1, ?_⟩
  obtain ⟨c', -, c3⟩ := exists_conj_geometricGaloisInclusion (geometricGaloisInclusion₃ C d * y)
  have c4 := (cj _ _ (c3 ν)).symm.trans (map_conj_inertia_generator_eq_cyclotomic A.N.S.pro hπ.1 hε hν st (c3 ν) _ hc.symm)
  have c5 := map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj A.N _).toMonoidHom (continuous_kernelConj_apply A.N continuous_const continuous_id) _ _ _ c4 ((cy p C.L C.Ω y)⁻¹ : ℤ_[p]ˣ)
  rw [← hχ (_ * _), e1, hχ, map_mul, map_mul, hi, kernelConj_j_eq_conj] at c5
  change π d * KernelConj A.N (i y) _ * (π d)⁻¹ = _ at c5
  rw [hy.2, hχ, Units.mul_inv] at c5
  obtain ⟨t, ht⟩ := cu.2.1 (π d) (mul_inv_eq_iff_eq_mul.1 c5)
  rw [map_mul, map_mul, hi, A.fj, ht, show A.φ (A.N.S.c _ t) = 1 from phi_last_cusp_generator_eq_one A (toAdd t), map_one, one_mul]
end ProPGrothendieck.CuspidalExtension
