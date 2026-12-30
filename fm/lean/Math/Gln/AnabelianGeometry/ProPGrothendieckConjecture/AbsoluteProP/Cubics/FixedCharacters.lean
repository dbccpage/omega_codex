import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
theorem transcendental_coordinate_and_isAlgebraic (K : Type) [Field K] : Transcendental K (tt K) ∧ Algebra.IsAlgebraic K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc K) _).injective).2 RatFunc.transcendental_X,
  SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure (RatFunc K) fun m => (algebraicClosure K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K)).algebraMap_mem ⟨_, (adjoin_simple_le_iff (K := K⟮tt K⟯.comap (IsScalarTower.toAlgHom K (RatFunc K) _))).2
    (mem_adjoin_simple_self K (tt K)) (RatFunc.adjoin_X.ge (show m ∈ _ from trivial))⟩⟩
variable {K C Ω : Type} [Field K] [Field C] [Field Ω] [Algebra K Ω] {t : Ω}
theorem exists_algEquiv_adjoin_eq_ringEquiv (s : Ω ≃+* Ω) (a : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) (b : s t = t) : ∃ u : Ω ≃ₐ[K⟮t⟯] Ω, ∀ z, u z = s z :=
  ⟨.ofRingEquiv (f := s) fun x => ringEquiv_fixes_adjoin_of_fixes_generators s {t} a (fun _ o => o ▸ b) _ x.2, fun _ => rfl⟩
theorem algEquiv_adjoin_fixes_gen_and_constants (s : Ω ≃ₐ[K⟮t⟯] Ω) : s t = t ∧ ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c := ⟨s.commutes (AdjoinSimple.gen K t), fun c => s.commutes (algebraMap K _ c)⟩
variable [Algebra.IsAlgebraic K⟮t⟯ Ω]
variable (t) in
include t in
theorem exists_residue_allPlacesRational₂ [IsAlgClosed K] {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) : ∃ π : Ω → K, NodalCurveReduction.IsResidueMap₂ V π ∧ ∀ x c, V.valuation (x - algebraMap K Ω c) < 1 → x ∈ V ∧ π x = c := by
  classical
  obtain ⟨φ, h⟩ := SurfaceActionLimitTower.A.place_exists_residue_hom t v
  have k : ∀ x c, V.valuation (x - algebraMap K Ω c) < 1 → x ∈ V ∧ (if m : x ∈ V then φ ⟨x, m⟩ else 0) = c := fun x c o =>
    ⟨SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ v o, (dif_pos (SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ v o)).trans (SurfaceActionLimitTower.A.place_residue_unique v (h _) o)⟩
  refine ⟨_, ⟨fun a m b n => ?_, fun a m b n => ?_, fun a m => ⟨fun o => ?_, fun o => (k a 0 (by simpa using o)).2⟩, fun y => ⟨_, k (algebraMap K Ω y) y (by simp)⟩⟩, k⟩
  · rw [dif_pos m, dif_pos n, dif_pos (add_mem m n), ← map_add]; rfl
  · rw [dif_pos m, dif_pos n, dif_pos (mul_mem m n), ← map_mul]; rfl
  · simpa [(dif_pos m).symm.trans o] using h ⟨a, m⟩
variable [Algebra K C] [Algebra C Ω] [IsScalarTower K C Ω]
variable (K C t) in
include K in
theorem isAlgebraic_adjoin_over_constants : Algebra.IsAlgebraic C⟮t⟯ Ω := SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure K⟮t⟯ fun x => (algebraicClosure C⟮t⟯ Ω).algebraMap_mem
  ⟨_, (adjoin_simple_le_iff (K := C⟮t⟯.restrictScalars K)).2 (mem_adjoin_simple_self C t) x.2⟩
variable [Algebra.IsAlgebraic K C] [IsAlgClosed C] [IsAlgClosed Ω] (ht : Transcendental K t)
omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K⟮t⟯ Ω] in
variable (C) in
theorem mem_geometricGroup_iff_fixes_constants {s : Ω ≃ₐ[K⟮t⟯] Ω} : s ∈ Ge K⟮t⟯ ↔ ∀ c, s (algebraMap C Ω c) = algebraMap C Ω c := (mem_Ge_iff_fixes_algebraic _ _).trans ⟨fun h c => h _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap, fun h x a => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one C x (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible (a.tower_top C).isIntegral))
  exact h c⟩
include ht
variable (C) in
theorem exists_surjective_action_on_constants : ∃ ρ : (Ω ≃ₐ[K⟮t⟯] Ω) →* (C ≃ₐ[K] C), Continuous ρ ∧ Function.Surjective ρ ∧ ρ.ker = Ge K⟮t⟯ ∧ ∀ s c, s (algebraMap C Ω c) = algebraMap C Ω (ρ s c) := by
  classical
  have : IsAlgClosure K C := ⟨inferInstance, inferInstance⟩
  let ρ : (Ω ≃ₐ[K⟮t⟯] Ω) →* (C ≃ₐ[K] C) := (AlgEquiv.restrictNormalHom C).comp (MonoidHom.mk' (fun s => s.restrictScalars K) fun _ _ => rfl)
  have k : ∀ s c, s (algebraMap C Ω c) = algebraMap C Ω (ρ s c) := fun s c => (AlgEquiv.restrictNormal_commutes (s.restrictScalars K) C c).symm
  have i := (algebraMap C Ω).injective
  refine ⟨ρ, continuous_of_continuousAt_one _ fun U m => ?_, fun σ => ?_, Subgroup.ext fun s => Iff.trans ?_ (mem_geometricGroup_iff_fixes_constants C).symm, k⟩
  · rw [map_one] at m
    obtain ⟨S, h⟩ := (mem_nhds_one_galois_iff_exists_finset U).1 m
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image (algebraMap C Ω), fun s o => h _ fun x y => i ((k s x).symm.trans (o _ (Finset.mem_image_of_mem _ y)))⟩
  · have := isAlgebraic_adjoin_over_constants K C t
    have : IsAlgClosure (Algebra.adjoin C {t}) Ω := ⟨inferInstance, isAlgebraic_adjoin_iff_top.1 this⟩
    let e := Polynomial.algEquivOfTranscendental C t (ht.extendScalars C)
    let g := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.toRingEquiv.trans ((mapEquiv σ.toRingEquiv).trans e.toRingEquiv))
    have h : ∀ q, g (aeval t q) = aeval t (q.map σ.toRingEquiv.toRingHom) := fun q => by
      have u : ∀ q, aeval t q = algebraMap _ Ω (e q) := fun q => by simp [e]
      rw [u, u, IsAlgClosure.equivOfEquiv_algebraMap]; simp
    have c : ∀ a, g (algebraMap C Ω a) = algebraMap C Ω (σ a) := fun a => by simpa using h (.C a)
    obtain ⟨s, o⟩ := exists_algEquiv_adjoin_eq_ringEquiv (K := K) (t := t) g (fun a => by rw [IsScalarTower.algebraMap_apply K C Ω, c, σ.commutes]) (by simpa using h X)
    exact ⟨s, AlgEquiv.ext fun a => i ((k s a).symm.trans ((o _).trans (c a)))⟩
  · simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, k, i.eq_iff, AlgEquiv.one_apply]
variable {p : ℕ} [Fact p.Prime] [CharZero K] (hp : p ≠ 2) (ι : Nonempty (K →+* Qb p)) {E : Type} [Group E] [TopologicalSpace E] {j : (Ω ≃ₐ[K⟮t⟯] Ω) →* E} (cj : Continuous j) {f : K[X]} (kj : j.ker = PuncturedLineProPKernel p t f)
  {Q : Subgroup E} (hQ : Q = (Ge K⟮t⟯).map j)
include hp ι cj kj hQ
variable (C) in
theorem exists_geometric_hom_ker_eq_fixingSubgroup (pg : NormalClosedSubgroupCover) (bc : ConstantBaseChange₂) (f0 : f ≠ 0) {M : Set Ω} (hM : M = ProPTowerField p t (f.map (algebraMap K C))) : ∃ h : (Ω ≃ₐ[C⟮t⟯] Ω) →* Q, Continuous h ∧ Function.Surjective h ∧ h.ker = fixingSubgroup _ M ∧
    ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, s '' M = M ∧ ∀ u, ∃ v, (∀ z, v (s z) = s (u z)) ∧ (h v).1 = j s * h u * (j s)⁻¹ := by
  subst hQ
  rw [← bc p K Ω t ∅ hp ι ht inferInstance C f] at hM
  obtain ⟨n, cl, -⟩ := pg p K Ω t ∅ hp ι ht inferInstance f f0
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  have := isAlgebraic_adjoin_over_constants K C t
  choose r₀ hr using fun u : Ω ≃ₐ[C⟮t⟯] Ω => exists_algEquiv_adjoin_eq_ringEquiv (K := K) u.toRingEquiv (fun c => by rw [IsScalarTower.algebraMap_apply K C Ω]; exact (algEquiv_adjoin_fixes_gen_and_constants u).2 _) (algEquiv_adjoin_fixes_gen_and_constants u).1
  let r : (Ω ≃ₐ[C⟮t⟯] Ω) →* (Ω ≃ₐ[K⟮t⟯] Ω) := MonoidHom.mk' r₀ fun u v => AlgEquiv.ext fun z => by simp [hr]
  replace hr : ∀ u z, r u z = u z := hr
  have g : ∀ u, r u ∈ Ge K⟮t⟯ := fun u => (mem_geometricGroup_iff_fixes_constants C).2 fun c => (hr u _).trans ((algEquiv_adjoin_fixes_gen_and_constants u).2 c)
  have g' : ∀ s ∈ Ge K⟮t⟯, ∃ u, r u = s := fun s m => (exists_algEquiv_adjoin_eq_ringEquiv s.toRingEquiv ((mem_geometricGroup_iff_fixes_constants C).1 m) (algEquiv_adjoin_fixes_gen_and_constants s).1).imp fun u o => AlgEquiv.ext fun z => (hr u z).trans (o z)
  have k : ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, ∀ z ∈ M, s z ∈ M := fun s z m => hM.ge fun a o => by simpa using congrArg s (hM.le m _ (n.conj_mem' a o s))
  refine ⟨(j.comp r).codRestrict _ fun u => mem_map_of_mem j (g u), (cj.comp (continuous_of_continuousAt_one r fun U m => ?_)).subtype_mk _, fun ⟨_, s, m, e⟩ => (g' s m).imp fun u o => Subtype.ext ((congrArg j o).trans e),
    Subgroup.ext fun u => ?_, fun s => ⟨(Set.image_subset_iff.2 (k s)).antisymm fun z m => ⟨_, k s⁻¹ z m, s.apply_symm_apply z⟩, fun u => (g' _ ((Ge_normal₃ _).conj_mem _ (g u) s)).imp fun v o =>
      ⟨fun z => by simp [← hr, o], (congrArg j o).trans (by rw [map_mul, map_mul, map_inv]; rfl)⟩⟩⟩
  · rw [map_one] at m
    exact (mem_nhds_one_galois_iff_exists_finset _).2 (((mem_nhds_one_galois_iff_exists_finset U).1 m).imp fun S h s o => h _ fun x y => (hr s x).trans (o x y))
  · rw [MonoidHom.ker_codRestrict, ← MonoidHom.comap_ker, kj, Subgroup.mem_comap, ← show _ = PuncturedLineProPKernel p t f from InfiniteGalois.fixingSubgroup_fixedField ⟨_, cl⟩,
      IntermediateField.mem_fixingSubgroup_iff, _root_.mem_fixingSubgroup_iff, hM]
    simp only [hr, mem_fixedField_iff]
    rfl
theorem commutator_mem_kn_of_fixes_rootsOfUnity (kb : LinearFactorRootsInTower) {B : Finset K} (e : f = pb B) (s : Ω ≃ₐ[K⟮t⟯] Ω) (o : ∀ z, z ^ p = 1 → s z = z) : ∀ u ∈ Q, j s * u * (j s)⁻¹ * u⁻¹ ∈ CharacterKernelMod p Q := by
  subst hQ e
  rintro _ ⟨u, m, rfl⟩
  have p0 := (Fact.out : p.Prime).pos
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have m' := (Ge_normal₃ _).conj_mem _ m s
  let w : Ge K⟮t⟯ →* (Ge K⟮t⟯).map j := j.subgroupMap _
  refine ⟨w ⟨_, m'⟩ * (w ⟨u, m⟩)⁻¹, Subgroup.mem_iInf.2 fun ⟨φ, c⟩ => ?_, by simp [w]⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  choose ρ hρ using fun b : B => IsAlgClosed.exists_pow_nat_eq (t - algebraMap K Ω b) p0
  let χ := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom
  obtain ⟨i, hi, -⟩ := (kb p K Ω t B hp ι ht inferInstance 1 ρ (by simpa using hρ)).2 (χ.comp (φ.comp w)) ((c.comp_continuous ((cj.comp continuous_subtype_val).subtype_mk _)).comp χ)
    (fun a y => by simp [show w a = 1 from Subtype.ext (kj.ge y)]) fun a => by
      rw [pow_one, MonoidHom.comp_apply, ← map_pow, show φ.comp w a ^ p = 1 from by simpa using pow_card_eq_one (x := φ.comp w a), map_one]
  have r : ∀ (a : Ω ≃ₐ[K⟮t⟯] Ω) b, ρ b ≠ 0 ∧ (a (ρ b) / ρ b) ^ p = 1 := fun a b => by
    have n : ρ b ^ p ≠ 0 := hρ b ▸ fun y => ht (sub_eq_zero.1 y ▸ isAlgebraic_algebraMap _)
    exact ⟨ne_zero_pow p0.ne' n, by rw [div_pow, ← map_pow, div_eq_one_iff_eq n, hρ, map_sub, (algEquiv_adjoin_fixes_gen_and_constants a).1, (algEquiv_adjoin_fixes_gen_and_constants a).2]⟩
  have := (hi ⟨_, m'⟩).trans ((Finset.prod_congr rfl fun b _ => congrArg (fun y => (y / ρ b) ^ (i b).val) (show s (u (s⁻¹ (ρ b))) = u (ρ b) by
    rw [← div_mul_cancel₀ (s⁻¹ (ρ b)) (r s b).1, map_mul, (mem_Ge_iff_fixes_algebraic _ _).1 m _ (IsAlgebraic.of_pow p0 ((r s⁻¹ b).2 ▸ isAlgebraic_one)), div_mul_comm, map_mul, o _ (r u b).2]
    simp [(r s b).1])).trans (hi ⟨u, m⟩).symm)
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
