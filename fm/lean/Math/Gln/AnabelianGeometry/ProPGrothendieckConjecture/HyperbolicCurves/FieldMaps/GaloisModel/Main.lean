import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.GaloisModel.Nonabelian
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.AlgebraicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
  {L : IntermediateField (PadicAlgCl p) Ω} {C : Set (ValuationSubring L)}
theorem exists_model_over_finite_extension₂ (p2 : p ≠ 2) (cv : Cv L C) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p) :
    (∃ (A : IntermediateField ℚ_[p] Ω) (M : IntermediateField A Ω) (D : _), Module.Finite ℚ_[p] A ∧ IsSubPadic p A ∧ Cv M D ∧ (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel M D p) ∧
      (MaxProPUnramifiedKernel M D p = MaxProPUnramifiedKernel M ∅ p ↔ MaxProPUnramifiedKernel L C p = MaxProPUnramifiedKernel L ∅ p)) ∧ ∀ T, ForAllCentralizersOfCurves T → ∃ u i g, T u (MaxProPUnramifiedKernel L C p ≠ MaxProPUnramifiedKernel L ∅ p) i g ∧ i := by
  have := cv.2.2.2.1
  obtain ⟨A, M, D, fin, cw, eL, hD⟩ := exists_model_over_finite_extension ℚ_[p] cv.1 cv.2.1 cv.2.2.2.2
  have := cw.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  have al : ∀ x : Ω, IsAlgebraic (PadicAlgCl p) x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars ℚ_[p]).tower_top A, fun o => (o.restrictScalars ℚ_[p]).tower_top _⟩
  have pl : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants (PadicAlgCl p) V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : Ω ≃ₐ[M] Ω, (∀ a, s (algebraMap (PadicAlgCl p) Ω a) = algebraMap _ Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := D) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ {C D}, (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants (PadicAlgCl p) V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) → ∀ t, ρ t ∈ MaxProPUnramifiedKernel M D p ↔ t ∈ MaxProPUnramifiedKernel L C p := fun {C D} h t => by
    have r3 : ρ ⁻¹' klJ M D = klJ L C := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' (h V v).not
    rw [klP, klP]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  have n0 : ∀ t, ρ t ∈ MaxProPUnramifiedKernel M ∅ p ↔ t ∈ MaxProPUnramifiedKernel L ∅ p := nu fun _ _ => Iff.rfl
  have sp : IsSubPadic p A := vs_holds₂ p ℚ_[p] A (fg_top_iff.2 inferInstance) subPadic_self
  obtain ⟨x, y, h⟩ := na
  have nb : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel M D p := ⟨ρ x, ρ y, fun o => h ((nu hD _).1 (by simpa using o))⟩
  refine ⟨⟨A, M, D, fin, sp, cw, nb, fun e => Subgroup.ext fun t => by rw [← nu hD, e, n0], fun e => Subgroup.ext (r5.forall.2 fun t => by rw [nu hD, e, n0])⟩, fun T H => ?_⟩
  obtain ⟨E, _, _, _, _, j, jc, js, jk, z⟩ := exists_quotient_centralizer_index_eq_zero p2 sp cw nb
  have := (Ge_normal₃ M).map j js
  let k : ProPGrothendieck.Ge L →* (ProPGrothendieck.Ge M).map j := (j.subgroupMap _).comp ρ
  have ks : Function.Surjective k := (j.subgroupMap_surjective _).comp r5
  have kk : k.ker = MaxProPUnramifiedKernel L C p := Subgroup.ext fun t => by
    rw [← nu hD, ← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective, ← jk, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
  have : IsScalarTower ℚ_[p] A M := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A M := essFiniteType_iff.2 cw.1
  obtain ⟨S, hS⟩ : (M.restrictScalars ℚ_[p]).FG := essFiniteType_iff.1 (Algebra.EssFiniteType.comp ℚ_[p] A M)
  refine ⟨_, _, _, H p Ω _ L C k (MulAut.conjNormal (G := E)).range 1 S p2 ⟨cv, ((jc.comp continuous_subtype_val).comp r1).subtype_mk _, ks, kk⟩
    ⟨k x, k y, fun e => h (kk.le (by simp [MonoidHom.mem_ker, e]))⟩ ?_ ?_ continuous_id (fun n _ => by simp) fun s κ a b n o => ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact .subtype_mk (by fun_prop : Continuous fun t : (ProPGrothendieck.Ge M).map j => e * t * e⁻¹) _
  · rintro _ ⟨q, rfl⟩
    exact ⟨q.1, MulAut.conjNormal_val⟩
  · let s' : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun w => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv S s.commutes a w.1 (hS.ge w.2)
    have m : κ ∈ (MulAut.conjNormal (G := E)).range := ⟨j s', MulEquiv.ext (ks.forall.2 fun u => by
      obtain ⟨v, e, f⟩ := b u
      refine .trans (Subtype.ext ?_) f
      show j s' * j (ρ u).1 * (j s')⁻¹ = j (ρ v).1
      rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
      exact congrArg j (AlgEquiv.ext fun w => ((r0 v _).trans ((e w).trans (congrArg s (r0 u w).symm))).symm))⟩
    exact mul_mem (mul_mem m o) (inv_mem m)
  · rw [← Subgroup.index_comap]
    refine Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun e ⟨q, o⟩ => ?_)
    rw [← mul_inv_cancel_left q.1 e]
    refine mul_mem (Subgroup.mem_sup_left q.2) (Subgroup.mem_sup_right fun u m => ?_)
    have : q.1 * u * q.1⁻¹ = e * u * e⁻¹ := (congrArg Subtype.val (DFunLike.congr_fun o ⟨u, m⟩) :)
    rw [show u * (q.1⁻¹ * e) = q.1⁻¹ * (q.1 * u * q.1⁻¹) * e by group, this]
    group
end
theorem not_forAllEquivariantMaps_and_not_forAllCentralizers : (¬ ForAllEquivariantMaps fun _ c i _ => c → ¬ i) ∧ ¬ ForAllCentralizersOfCurves fun _ c i _ => c → ¬ i := by
  by_contra n
  refine (proPGroupMapExamples_holds 3 Nat.prime_three (by decide)).1 ?_
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M L C' C h k φ p2 _ G _ _ ⟨x, y, a⟩ _ c
  obtain ⟨u, hu⟩ := G.2.2.1 (φ x)
  obtain ⟨v, hv⟩ := G.2.2.1 (φ y)
  rw [G.2.2.2] at c
  obtain ⟨⟨A, M, D, -, sp, cw, nb, e⟩, z⟩ := exists_model_over_finite_extension₂ p2 G.1 ⟨u, v, fun o => a (by
    have := G.2.2.2.ge o
    simpa [MonoidHom.mem_ker, hu, hv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using this)⟩
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ_[p] A).injective
  exact (n ⟨fun H => let ⟨_, _, _, t, i⟩ := exists_witness_of_AN2 p2 sp cw nb H; t (mt e.1 c) i, fun H => let ⟨_, _, _, t, i⟩ := z _ H; t c i⟩).elim
theorem infiniteImageExamples_holds : InfiniteImageExamples := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p2 : 3 ≠ 2 := by decide
  obtain ⟨Ω, _, _, _, -, L, -, -, -, cv, hG⟩ := SurfaceActionWeightCriterion.curveWithInvolutionExists_holds (PadicAlgCl 3) 2
  have : IsAlgClosed (algebraicClosure (PadicAlgCl 3) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl 3)
  have : CharZero (algebraicClosure (PadicAlgCl 3) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl 3) _).injective
  obtain ⟨Y, h, -, -, hs, hk⟩ := SurfaceActionWeightCriterion.exists_su_surjective_ker_eq_nu L 3 p2 le_rfl ⟨(IsAlgClosed.lift (R := PadicAlgCl 3)).toRingHom⟩ cv hG
  let _ : Algebra ℚ_[3] Ω := ((algebraMap (PadicAlgCl 3) Ω).comp (algebraMap ℚ_[3] _)).toAlgebra
  have : IsScalarTower ℚ_[3] (PadicAlgCl 3) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨u, v, a⟩ := hs.exists₂.1 (mvN Y.sf)
  obtain ⟨⟨A, M, D, fin, sp, cw, nb, e⟩, z⟩ := exists_model_over_finite_extension₂ p2 cv ⟨u, v, fun o => a (by
    have := hk.ge o
    simpa [MonoidHom.mem_ker, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using this)⟩
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ_[3] A).injective
  rw [e.2 rfl] at nb
  have c0 : Cv M ∅ := ⟨cw.1, cw.2.1, cw.2.2.1, cw.2.2.2.1, Set.finite_empty⟩
  have := c0.2.2.2.1
  exact ⟨not_forAllEquivariantMaps_and_not_forAllCentralizers.1, fun H => let ⟨_, _, _, t, i⟩ := exists_witness_of_AN2 p2 sp c0 nb H; t i rfl, not_forAllEquivariantMaps_and_not_forAllCentralizers.2, fun H => let ⟨_, _, _, t, i⟩ := z _ H; t i rfl,
    not_AV_of_nonabelian p2 sp c0 nb ((nonclosedMissesAlgebraic_holds 3 A (not_isAlgClosed_base p2 sp c0 nb)).2 inferInstance), fun H => H 3 A Ω M ∅ p2 sp c0 nb rfl,
    fun H => H 3 {3} A A Ω M ∅ p2 rfl sp c0.1 c0.2.1 Set.finite_empty (by rwa [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M ∅ Nat.prime_three]) rfl⟩
end ProPGrothendieck.HyperbolicCurves
