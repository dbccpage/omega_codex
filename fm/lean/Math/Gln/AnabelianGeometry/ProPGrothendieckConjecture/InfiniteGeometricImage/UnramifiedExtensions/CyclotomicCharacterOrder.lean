import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Frames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open Cardinal in
theorem pt_adjoin_finset {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (A : Finset Ω) (h : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ (adjoin K (A : Set Ω)) := by
  obtain ⟨c, T, i, f⟩ := h
  refine ⟨(cardinalMk_adjoin_le K _).trans (max_le (max_le c (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum), ?_⟩
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  generalize adjoin K (A : Set Ω) = L at *
  obtain ⟨S, le, b⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := algebraMap K L '' T) ((algebraicIndependent_image (algebraMap K L).injective.injOn).1 (i.map' (f := IsScalarTower.toAlgHom ℚ K L) (algebraMap K L).injective))
  let _ := ((algebraMap (adjoin ℚ T) L).codRestrict (adjoin ℚ S) fun x => adjoin.mono _ _ _ le ((adjoin_map ℚ T (IsScalarTower.toAlgHom ℚ K L)).le ⟨x, x.2, rfl⟩)).toAlgebra
  have : IsScalarTower (adjoin ℚ T) (adjoin ℚ S) L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType (adjoin ℚ T) L := .comp _ K _
  have : Algebra.EssFiniteType (adjoin ℚ S) L := .of_comp (adjoin ℚ T) _ _
  have a := b.isAlgebraic_field
  rw [Subtype.range_coe] at a
  exact ⟨S, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {j : Q →* E} {κ : E →* MulAut Q} {Γ : Subgroup E}
theorem exists_central_lift_of_inertia (h : IsUnramifiedGaloisExtension j κ Γ) : ∃ (K Ω : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (A : Finset Ω) (_ : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω) (π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)),
    SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Γ = (Ge _).comap π ∧
      ∀ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal → ∀ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = s y → z - y ∈ n) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e := by
  obtain ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ex, ce, rfl⟩ := h
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, B, this, π', pt, jc, ji, ct, su, kr, hκ, SetLike.ext fun e => (mem_Ge_iff_fixes_algebraic _ (π e)).trans (mem_Ge_iff_fixes_algebraic _ (π' e)).symm, (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm)⟩
omit [TopologicalSpace Q] [TopologicalSpace E] [IsTopologicalGroup E] in
theorem range_sup_centralizer_eq_comap_inner (ji : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) : j.range ⊔ Subgroup.centralizer (j.range : Set E) = MulAut.conj.range.comap κ := by
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ji (by rw [hκ]; simp)
  have e1 : j.range ⊔ Subgroup.centralizer (j.range : Set E) = MulAut.conj.range.comap κ := le_antisymm (sup_le (by rintro _ ⟨q, rfl⟩; exact ⟨q, (kj q).symm⟩) fun e a =>
    ⟨1, MulEquiv.ext fun y => ji (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩) fun e ⟨q, a⟩ => by
      rw [← mul_inv_cancel_left (j q) e]
      refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← hκ, map_mul, map_inv, kj, a, inv_mul_cancel, MulAut.one_apply]
  exact e1
end
theorem frameCriterion_of (sp : ∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharZero K], SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K → IsSubPadic p K) (hx : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ _ j π =>
      ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b)
    (ch : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [IsGalois F Ω], IsSubPadic p F → ∃ s : Ω ≃ₐ[F] Ω, ¬ IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv))
    (l0 : A.L0) (ni : CurveHasNoInvariantForm) : FrameCriterion fun _ _ _ _ _ _ => IsUnramifiedGaloisExtension := by
  intro p _ Y E _ _ _ _ _ j κ Γ h i nf
  obtain ⟨K, Ω, _, _, _, _, _, A, _, π, pt, cj, ij, cπ, sπ, hk, hκ, rfl, ur⟩ := exists_central_lift_of_inertia h
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure (adjoin K (A : Set Ω)) Ω := ⟨inferInstance, inferInstance⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have gc := (l0 p K Y.odd (.inl pt) Ω Y.Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur Y.g Y.a Y.b Y.sf Y.pro (by rwa [range_sup_centralizer_eq_comap_inner ij hκ, Subgroup.relIndex_comap])).2 nf
  obtain ⟨s, hs⟩ := ch (Ω := Ω) Y.odd (sp p (pt_adjoin_finset A pt))
  obtain ⟨e, rfl⟩ := sπ s
  exact ⟨⟨e, _, ⟨continuous_action_of_isGaloisExtensionBy ex e, hx p K Y.odd (sp p pt) Ω Y.Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur Y.g Y.a Y.b Y.sf Y.pro gc e _ (hκ e)⟩, hs⟩, ni p Y _ Ω E j π κ (pt_adjoin_finset A pt) ex gc⟩
end ProPGrothendieck.SO.W
