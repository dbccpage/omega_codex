import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicFibreExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Main

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_integral_element_cutting_open_subgroup (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (H : Subgroup (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) :
    ∃ B : Finset Ω, A ⊆ B ∧ (∀ s, s ∈ H ↔ ∀ x ∈ adjoin K (B : Set Ω), s x = x) ∧ ∀ x, x ∈ integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ↔ x ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω := by
  classical
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨N, rfl⟩ : ∃ N : IntermediateField _ Ω, N.fixingSubgroup = H := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite N).1 o
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (adjoin K (A : Set Ω)) N
  have e := congrArg (IntermediateField.lift) ha
  rw [lift_adjoin_simple, lift_top] at e
  obtain ⟨b, b0, hb⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (A : Set Ω)) (adjoin K (A : Set Ω)) Ω).2 (Algebra.IsAlgebraic.isAlgebraic a.1)).exists_integral_multiple
  have bF : b.1 ∈ adjoin K (A : Set Ω) := algebra_adjoin_le_adjoin _ _ b.2
  have up : ∀ {R S : Subring Ω}, R ≤ S → ∀ {x : Ω}, IsIntegral R x → IsIntegral S x := fun l _ h => IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id Ω) rfl h
  refine ⟨insert (b.1 * a.1) A, Finset.subset_insert _ _, fun s => ?_, fun x => ⟨fun h => ?_, up (R := (Algebra.adjoin K (A : Set Ω)).toSubring) (S := (Algebra.adjoin K _).toSubring) (Algebra.adjoin_mono (by simp))⟩⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x hx => h x ((adjoin_le_iff.2 ?_ : _ ≤ N.restrictScalars K) hx), fun h x hx => ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset (N.mul_mem (N.algebraMap_mem ⟨_, bF⟩) a.2) fun y hy => N.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩
    · have := h _ (subset_adjoin _ _ (Finset.mem_insert_self _ _))
      rw [map_mul, show s b.1 = b.1 from s.commutes ⟨_, bF⟩, mul_right_inj' fun z => b0 (Subtype.ext z)] at this
      exact (adjoin_simple_le_iff.2 this : _ ≤ (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField s.commutes) (e.ge hx)
  · have l : Algebra.adjoin K ((insert (b.1 * a.1) A : Finset Ω) : Set Ω) ≤ (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω).restrictScalars K := Algebra.adjoin_le (by
      rw [Finset.coe_insert]
      exact Set.insert_subset hb fun y hy => (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, Algebra.subset_adjoin hy⟩)
    exact isIntegral_trans (A := integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) x (up (R := (Algebra.adjoin K _).toSubring) (S := (integralClosure _ Ω).toSubring) l h)
omit [IsAlgClosed Ω] in
theorem exists_ringEquiv_of_mem_iff_subalgebra {R S : Type} [CommRing R] [CommRing S] [Algebra R Ω] [Algebra S Ω] {U : Subalgebra R Ω} {V : Subalgebra S Ω} (h : ∀ x, x ∈ U ↔ x ∈ V) : ∃ φ : U ≃+* V, ∀ y, (φ y).1 = y.1 :=
  ⟨RingEquiv.subringCongr (s := U.toSubring) (t := V.toSubring) (SetLike.ext h), fun _ => rfl⟩
theorem openSubgroupIntegral_law (xs : SurfaceActionLimitTower.OneFibreCriterionSubPadic) {p : ℕ} [Fact p.Prime] [CharZero Ω] (sK : IsSubPadic p K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (ι : Nonempty (Ω →+* Qb p))
    (m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)) (hm : m.IsMaximal) :
    Law p K {s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n}
      fun s (σ : algebraicClosure K Ω → algebraicClosure K Ω) => (∀ y z, z.1 = s y.1 → (z ∈ m ↔ y ∈ m)) ∧ ∀ y, (σ y : Ω) = s y := by
  rintro Y E _ _ _ _ _ j π κ ⟨jc, ji, πc, πo, πk, hκ⟩ ce ⟨k, fk, cu⟩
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
  refine familyTower_holds p Y Ω _ E j π' κ ι ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩
    (xs p K Y.odd sK Ω Y.Q E _ B _ Y.g Y.a Y.b j π' rfl rfl Y.sf Y.pro jc ji ct su kr (fun n hn s h => ?_) ⟨m.comap φ, Ideal.comap_isMaximal_of_equiv φ, k, fk, ?_⟩)
  · obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm
  · obtain ⟨Ω', _, _, _, M', θ, h, a, b, c, d, r⟩ := cu
    exact ⟨Ω', _, _, ‹_›, M', θ, h, a, b, c, d, fun s σ c u ⟨e, x, v, y⟩ => r s σ c u ⟨e, ⟨φ.surjective.forall₂.2 fun w z f => Ideal.mem_comap.symm.trans ((x w z ((hφ z).symm.trans (f.trans (congrArg (π e) (hφ w))))).trans Ideal.mem_comap), v⟩, funext fun q => ji ((y q).trans (hκ e q).symm)⟩⟩
end
theorem fy_of_xs : SurfaceActionLimitTower.OneFibreCriterionSubPadic → SurfaceActionLimitTower.SubPadicHyperbolicFibreCriterion := by
  rintro xs p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ 𝓘 j π m k rfl rfl cj ij cπ sπ hk ur kp hm fk cm
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨_, _⟩, -⟩ := exists_tower_placeStabilizers_eq curveTower_F0 hp hP (emb p _ K sK).1 cm
  have : Algebra.EssFiniteType K (adjoin K (A : Set Ω)) := essFiniteType_iff.2 ⟨A, rfl⟩
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := vs_holds₂ p K _ (fg_top _ _) sK
  have ι := (emb p Ω _ sF).1
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  let κ : E →* MulAut Q := (MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal
  have hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))
  refine levelsCore_holds p Ω Q hp ι _ E j π κ sF ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩ P 𝓘 K _ _ _ hP sK (openSubgroupIntegral_law xs sK A ι m hm) ?_ (fun e x hx => ?_) ⟨k, fk, ?_⟩ sπ
  · rintro s ⟨U, a, b⟩ -
    obtain ⟨e, c, d⟩ := ur U a s b
    exact ⟨e, c, MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)⟩
  · obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  · obtain ⟨Ω', _, _, _, M, C, θ, h, m, r⟩ := cm
    exact ⟨Ω', _, _, inferInstance, M, C, θ, h, m, fun s σ c a ⟨e, b, d⟩ => r s σ c a ⟨e, b.1, b.2, d ▸ hκ e⟩⟩
theorem fy_holds : SurfaceActionLimitTower.SubPadicHyperbolicFibreCriterion := fy_of_xs OpenSubgroupCriterionThirdCase.oneFibre_XS_holds
end ProPGrothendieck.TowerLevels₃
