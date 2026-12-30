import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FieldOfDefinition.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {Q E : Type} [Group Q] [Group E] {j : Q →* E} {κ : E →* MulAut Q} (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
include ij hκ
theorem exists_action_eq_conj_of_proj_eq {H : Type} [Group H] {π : E →* H} (hk : π.ker = j.range) {e e' : E} (h : π e = π e') : ∃ q, ∀ y, κ e y = q * κ e' y * q⁻¹ := by
  obtain ⟨q, a⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h])
  exact ⟨q, fun y => ij (by simp [hκ, a, mul_assoc])⟩
variable [TopologicalSpace Q] [TopologicalSpace E]
theorem keeps_inertia_and_curve_action_of_model {p : ℕ} {P 𝓘} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {π : E →* (Ω ≃ₐ[k] Ω)} (g : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π) :
    IsStableUnderAction κ (⋃₀ 𝓘) ∧ ∀ R, (∀ e c, R (π e) c → ∃ q, ∀ y, κ e y = q * c y * q⁻¹) → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R := by
  obtain ⟨Ω', _, _, _, M, C, θ, h, i, m, -, i2, i3, i4⟩ := g
  have k : ∀ s (u v : Ge M), v.1 = s * u.1 * s⁻¹ → h v = κ (i s) (h u) := fun s u v a => ij (by simp [hκ, i3, a])
  refine ⟨i2.forall.2 fun s => ?_, fun R r => ⟨Ω', _, _, ‹_›, M, C, θ, h, m, fun s σ c a b => ?_⟩⟩
  · rw [m.2.2.2.2.2]
    rintro _ ⟨_, ⟨V, v, rfl⟩, u, a, rfl⟩
    refine ⟨_, ⟨V.comap (s.symm : Ω' →+* Ω'), ⟨fun o => v.1 (eq_top_iff.2 fun z _ => by simpa using o.ge (ValuationSubring.mem_top (s z))), fun z o => v.2 _ (isAlgebraic_algEquiv_apply M s.symm o)⟩, rfl⟩,
      ⟨_, (Ge_normal₃ M).conj_mem _ u.2 s⟩, fun z o => ?_, k s u _ rfl⟩
    have := a _ o
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rw [← map_eq_zero_iff s.symm s.symm.injective]
    simpa using this
  · obtain rfl : π (i s) = σ := AlgEquiv.ext fun y => θ.injective ((i4 s y).trans (a y).symm)
    exact (r _ c b).imp fun q o u v a => (k s u v a).trans (o _)
theorem exists_quotient_extension_with_action [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (jc : Continuous j) {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {r : E →* H} (rc : Continuous r)
    (z : ∀ d : Q, (∀ v, d * v = v * d) → d = 1) (rj : ∀ q, r (j q) = 1) (un : ∀ e, r e = 1 → ∃ q, ∀ y, κ e y = q * y * q⁻¹) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (m : E →* G) (π : G →* H) (c : G →* MulAut Q),
      Continuous m ∧ Function.Surjective m ∧ Function.Injective (m.comp j) ∧ Continuous π ∧ π.ker = (m.comp j).range ∧ ∀ e, π (m e) = r e ∧ c (m e) = κ e := by
  let Z := κ.ker ⊓ r.ker
  have : IsClosed (Z : Set E) := IsClosed.inter (s₁ := κ.ker) (by
    rw [show (κ.ker : Set E) = ⋂ q, {e | e * j q * e⁻¹ = j q} by ext e; simp [MulEquiv.ext_iff, ← hκ, ij.eq_iff]]
    exact isClosed_iInter fun q => isClosed_eq (by fun_prop) continuous_const) (isClosed_singleton.preimage rc)
  have kj : ∀ q y, κ (j q) y = q * y * q⁻¹ := fun q y => ij (by simp [hκ])
  refine ⟨E ⧸ Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QuotientGroup.mk' Z, QuotientGroup.lift Z r fun _ h => h.2,
    QuotientGroup.lift Z κ fun _ h => h.1, continuous_quotient_mk', QuotientGroup.mk'_surjective Z, (injective_iff_map_eq_one _).2 fun q a => z q fun v => ?_,
    (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 rc, le_antisymm (fun y a => ?_) ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [← mul_inv_eq_iff_eq_mul, ← kj, show κ (j q) = 1 from ((QuotientGroup.eq_one_iff _).1 a).1]
    rfl
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y
    obtain ⟨q, b⟩ := un e a
    refine ⟨q, QuotientGroup.eq.2 ⟨?_, ?_⟩⟩
    · exact (map_mul κ _ _).trans (by rw [map_inv, inv_mul_eq_one]; exact MulEquiv.ext fun y => (kj q y).trans (b y).symm)
    · exact (map_mul r _ _).trans (by rw [map_inv, rj, inv_one, one_mul]; exact a)
  · rintro _ ⟨q, rfl⟩
    exact rj q
end
theorem exists_branchedGaloisCover_small_lifts {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ} (sp : IsSubPadic p F) (ex : IsGaloisExtensionBy j π κ) (h : OpenSubgroupCriterionFalseCase.HasLocallyActedCurve Y k fun σ c => ∃ e, ⇑σ = π e ∧ c = κ e) :
    ∃ T : BranchedGaloisCover k Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨T, B, C, t1, -, t2⟩ := h
  have hk := (emb p k F sp).1
  have : CharZero F := (algebraMap F k).charZero
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F k := {}
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F k, M.fixingSubgroup = π.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨π.range, π.range.isClosed_of_isOpen πo⟩⟩
  have fd := (InfiniteGalois.isOpen_iff_finite M).1 (by rw [hM]; exact πo)
  have hs : ∀ s, s ∈ π.range ↔ ∀ x ∈ M, s x = x := fun s => hM ▸ IntermediateField.mem_fixingSubgroup_iff _ _
  let π' : E →* (k ≃ₐ[M] k) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x =>
    AlgEquiv.ext_iff.1 (map_mul π a b) x
  have su : Function.Surjective π' := fun s =>
    let ⟨e, u⟩ := (hs (s.restrictScalars F)).2 fun x u => s.commutes ⟨x, u⟩
    ⟨e, AlgEquiv.ext fun x => DFunLike.congr_fun u x⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : k ≃ₐ[F] k | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  refine familyTower_holds p Y k M E j π' κ hk ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩
    (SurfaceActionLimitTower.C.allTowerFiniteness_holds p k Y.Q (tp Y.a) (tp Y.b) _ E j π' κ (sg_tp_generators Y) Y.sf hk jc ji ct su kr hκ T t1
      (OpenSubgroupCriterionThirdCase.openSubgroupExtension_holds p Y k _ E j π' κ (sg_tp_generators Y) Y.sf hk jc ji ct su kr hκ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p F M sp (fg_of_noetherian ⊤)) T C t1 fun e he => ?_))
  obtain ⟨τ, a, b, -⟩ := t2 (π e).toRingEquiv _ ⟨e, rfl, rfl⟩ he
  exact ⟨τ, a, b, by simp⟩
theorem constants_action_of_decomposition_group {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    (sK : IsSubPadic p K) (η : Ω →+* Qb p) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] {d : ℕ} {t : Fin d → Ω} (tb : IsTranscendenceBasis (algebraicClosure K Ω) t)
    (x : RationalPoints₂ (algebraicClosure K Ω) t) : Law p (adjoin K (A : Set Ω)) (∅ : Set (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) fun σ (s : Ω → Ω) => MovesPointTo₃ s σ x x ∧ ∀ y, (σ y : Ω) = s y := by
  classical
  rintro Y E _ _ _ _ _ j π κ ex - ⟨L, fL, cu⟩
  obtain ⟨T, B, t1, t2, C, t3⟩ := OpenSubgroupCriterionThirdCase.exists_full_tower_lifts_fixing_finset Y η L (fun s c => ∃ e, (MovesPointTo₃ s (π e) x x ∧ ∀ y, (π e y : Ω) = s y) ∧ c = κ e) cu
  refine exists_branchedGaloisCover_small_lifts Y sK ex (OpenSubgroupCriterionFalseCase.fl_of_py_of_fl_one OpenSubgroupCriterionFalseCase.py_holds (OpenSubgroupCriterionFalseCase.goodReductionAtPoint_one OpenSubgroupCriterionFalseCase.dk_holds₂) d _ Ω t tb p Y x _ ⟨1, by rw [map_one]; rfl, (map_one κ).symm⟩ ⟨T, B, C ∪ A, t1, t2, ?_⟩)
  rintro s _ ⟨σ, ⟨e, a, rfl⟩, s1, -, s3⟩ s4
  rw [a] at s1 s3
  obtain ⟨v, us⟩ := OpenSubgroupCriterionFalseCase.galois_exists_adjoin_algEquiv_eq_of_fixed (A : Set Ω) s (fun c => (s1 (algebraMap K _ c)).trans (by rw [(π e).commutes]; rfl)) fun w n => s4 w (Finset.mem_union_right _ n)
  rw [← funext us] at s1 s3 s4 ⊢
  exact t3 v (fun w n => s4 w (Finset.mem_union_left _ n)) _ ⟨e, ⟨s3, fun y => (s1 y).symm⟩, rfl⟩
end ProPGrothendieck.MarkedSurfaceGroups
