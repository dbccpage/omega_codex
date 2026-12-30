import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ClassicalCoefficientSystem
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.TorsionFreeSubgroup
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.ColumnClearing
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlRestrictionClassicalLevel
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {cc : ℕ} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

lemma good_of {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  have : D.AuxiliaryPlaceSet₂ 0 = ∅ := by simp [Datum.AuxiliaryPlaceSet₂]
  rwa [this, Set.union_empty]

lemma localComponent_mem_integral₂ {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    atW D w u ∈ IntegralGeneralLinear₃ D w := by
  rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at hu
  refine (hu w).2.2.2 fun ⟨v, hv, hov⟩ => ?_
  rcases hv with (hv | hv) | hv
  · exact h ⟨v, Or.inl hv, hov⟩
  · exact h ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), hov⟩
  · exact h ⟨v, Or.inr hv, hov⟩

variable (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ D.S0 w})
include hL

lemma mem_iff (g : FiniteAdelicGL₁₁ D) : g ∈ U' ↔ ∀ w, atW D w g ∈ Uw w := ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1 g

lemma mem_Uw_iff_mem_GO {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ D.S0 w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    g ∈ Uw w ↔ g ∈ IntegralGeneralLinear₃ D w := by
  rw [hL.2.2.1 w h, ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]

lemma mem_of_local {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) {x : FiniteAdelicGL₁₁ D} (hx : x ∈ LevelSubgroup D 0 cc)
    (hoff : ∀ w', w' ≠ w → atW D w' x ∈ Uw w') : x ∈ U' := by
  rw [mem_iff hL]
  intro w'
  by_cases e : w' = w
  · subst e
    exact (mem_Uw_iff_mem_GO hL (fun ⟨v, hv, h⟩ => hw ⟨v, Or.inl hv, h⟩) _).2 (localComponent_mem_integral₂ hw hx)
  · exact hoff w' e

lemma quot_finite : Finite (LevelSubgroup D 0 cc ⧸ U'.subgroupOf (LevelSubgroup D 0 cc)) := by
  have hS : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.S0 w}.Finite := hL.2.1
  have := hS.to_subtype
  have hfin : ∀ w : RamanujanSelberg.Pl D.K, ((fun u => (atW D w u : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)) ''
      (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))).Finite := fun w => by
    have : DiscreteTopology (GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w) :=
      QuotientGroup.discreteTopology (hL.2.2.2.1 w).1
    exact ((ArtinGaloisProofs.LevelSubgroupCompactOpen.main D 0 cc).2.2.image
      (continuous_quotient_mk'.comp (ArtinGaloisProofs.CohomologyFiniteIndex.continuous_atW D w))).finite_of_discrete
  let F : LevelSubgroup D 0 cc ⧸ U'.subgroupOf (LevelSubgroup D 0 cc) →
      ∀ w : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.S0 w}, GL (Fin D.N) (w.1.adicCompletion D.K) ⧸ Uw w.1 :=
    fun q w => (atW D w.1 q.out.1 : GL (Fin D.N) (w.1.adicCompletion D.K) ⧸ Uw w.1)
  have hI : (Set.range F).Finite := by
    refine (Set.Finite.pi fun w : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.S0 w} => hfin w.1).subset ?_
    rintro _ ⟨q, rfl⟩ w -
    exact ⟨q.out.1, q.out.2, rfl⟩
  have := hI.to_subtype
  refine Finite.of_injective (Set.rangeFactorization F) fun a b e => ?_
  rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq]
  show ((a.out⁻¹ * b.out : LevelSubgroup D 0 cc) : FiniteAdelicGL₁₁ D) ∈ U'
  rw [mem_iff hL]
  intro w
  by_cases hw : D.LiesAbovePlaceSet₂ D.S0 w
  · have := congrFun (congrArg Subtype.val e) ⟨w, hw⟩
    simpa using QuotientGroup.eq.1 this
  · rw [mem_Uw_iff_mem_GO hL hw]
    exact localComponent_mem_integral₂ (good_of hw) (a.out⁻¹ * b.out).2

lemma common_reps (hle : U' ≤ LevelSubgroup D 0 cc) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) {t : FiniteAdelicGL₁₁ D}
    (ht : ∀ w', w' ≠ w → atW D w' t = 1) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U' t Rs ∧ IsReps D (LevelSubgroup D 0 cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ U' := by
  have hor := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t
  have hrep : ∀ c ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), ∃ u : U', ((u.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = c := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  choose! r hr using hrep
  let Rs := hor.toFinset.image fun c => (r c).1 * t
  have hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ U' := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    simp
  have hex : ∀ u ∈ U', ∃ x ∈ Rs, x⁻¹ * (u * t) ∈ U' := by
    intro u hu
    have hc : ((u * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U') := ⟨⟨u, hu⟩, rfl⟩
    exact ⟨_, Finset.mem_image.2 ⟨_, hor.mem_toFinset.2 hc, rfl⟩, QuotientGroup.eq.1 (hr _ hc)⟩
  have uniq : ∀ x ∈ Rs, ∀ y ∈ Rs, x⁻¹ * y ∈ U' → x = y := by
    intro x hx y hy h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy
    have := QuotientGroup.eq.2 h
    rw [hr c (hor.mem_toFinset.1 hc), hr c' (hor.mem_toFinset.1 hc')] at this
    rw [this]
  have up : ∀ x ∈ Rs, ∀ y ∈ Rs, x⁻¹ * y ∈ LevelSubgroup D 0 cc → x⁻¹ * y ∈ U' := by
    intro x hx y hy h
    refine mem_of_local hL hw h fun w' hne => ?_
    have e : atW D w' (x⁻¹ * y) = atW D w' ((x * t⁻¹)⁻¹ * (y * t⁻¹)) := by
      simp only [map_mul, map_inv, ht w' hne, inv_one, mul_one]
    rw [e]
    exact (mem_iff hL _).1 (U'.mul_mem (U'.inv_mem (hRt x hx)) (hRt y hy)) w'
  refine ⟨Rs, ⟨fun x hx => ⟨x * t⁻¹, hRt x hx, 1, U'.one_mem, by group⟩, ?_⟩,
    ⟨fun x hx => ⟨x * t⁻¹, hle (hRt x hx), 1, (LevelSubgroup D 0 cc).one_mem, by group⟩, ?_⟩, hRt⟩
  · rintro _ ⟨u, hu, u', hu', rfl⟩
    obtain ⟨x, hx, hxu⟩ := hex u hu
    have hy : x⁻¹ * (u * t * u') ∈ U' := by
      have := U'.mul_mem hxu hu'
      simpa [mul_assoc] using this
    refine ⟨x, ⟨hx, hy⟩, fun z ⟨hz, hzy⟩ => uniq z hz x hx ?_⟩
    have := U'.mul_mem hzy (U'.inv_mem hy)
    simpa [mul_assoc] using this
  · rintro _ ⟨u, hu, u', hu', rfl⟩
    let m : FiniteAdelicGL₁₁ D := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w u)
    have hm : m ∈ U' := by
      rw [mem_iff hL]
      intro w'
      by_cases e : w' = w
      · subst e
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
        exact (mem_Uw_iff_mem_GO hL (fun ⟨v, hv, h⟩ => hw ⟨v, Or.inl hv, h⟩) _).2 (localComponent_mem_integral₂ hw hu)
      · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e]; exact (Uw w').one_mem
    have hc : (m⁻¹ * u) * t = t * (m⁻¹ * u) := by
      apply Units.ext
      refine Matrix.ext fun i j => RestrictedProduct.ext _ _ fun w' => ?_
      have : atW D w' ((m⁻¹ * u) * t) = atW D w' (t * (m⁻¹ * u)) := by
        by_cases e : w' = w
        · subst e; simp [m, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
        · simp [m, ht w' e, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e]
      exact congrArg (fun A : GL (Fin D.N) (w'.adicCompletion D.K) => A.val i j) this
    obtain ⟨x, hx, hxu⟩ := hex m hm
    have e : x⁻¹ * (u * t * u') = (x⁻¹ * (m * t)) * ((m⁻¹ * u) * u') := by
      calc x⁻¹ * (u * t * u') = x⁻¹ * (m * ((m⁻¹ * u) * t)) * u' := by group
        _ = _ := by rw [hc]; group
    have hy : x⁻¹ * (u * t * u') ∈ LevelSubgroup D 0 cc := by
      rw [e]
      exact mul_mem (hle hxu) (mul_mem (mul_mem (inv_mem (hle hm)) hu) hu')
    refine ⟨x, ⟨hx, hy⟩, fun z ⟨hz, hzy⟩ => uniq z hz x hx (up z hz x hx ?_)⟩
    have := mul_mem hzy (inv_mem hy)
    simpa [mul_assoc] using this

end ArtinGaloisProofs.ControlRestrictionClassicalLevel
