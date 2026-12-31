import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Places
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
def PlacesCompactHausdorff : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K], CHaus (Pl K)
def PlaceRestrictionContinuous : Prop := ∀ (K K' : Type) [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] [Algebra K K'] [IsScalarTower ℂ K K'],
  Continuous (Pl.res : Pl K' → Pl K) ∧ (Algebra.IsAlgebraic K K' → Function.Surjective (Pl.res : Pl K' → Pl K))
def FnFld (L : Type) [Field L] [Algebra ℂ L] : Prop :=
  IsAlgClosed L ∧ ∃ x : L, Transcendental ℂ x ∧ Algebra.IsAlgebraic (IntermediateField.adjoin ℂ {x}) L
def ComplexPointsArePlaces : Prop := ∀ (Q : P1 (Sp ℂ)) (Y : SmallScheme₂) (L : Type) [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ Q.P) [IsIntegralHom ν],
  IsAbsolutelyIntegrallyClosed η → ((Set.range ν).Finite → ∃ g : Y ⟶ Sp ℂ, IsIntegralHom g ∧ g = ν ≫ Q.p) ∧
  ((Set.range ν).Infinite → ∀ (T : Type) [TopologicalSpace T] [CHaus T] (ε : SpecContinuousFunctions T ⟶ Y), IsAnalyticModel (ν ≫ Q.p) ε →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), FnFld K ∧ Nonempty (T ≃ₜ Pl K))
section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]
def StCov : Prop := ∃ R : Finset ℂ, (∀ c : ℂ, c ∉ R → ∃ U ∈ nhds c, ∃ σ : Fin (Module.finrank (RatFunc ℂ) K) → U → Pl K,
    (∀ k, Continuous (σ k)) ∧ (∀ k u, (σ k u).z = ((u : ℂ) : OnePoint ℂ)) ∧
    ∀ (t : Pl K) (u : U), t.z = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t) ∧
  ∀ a : K, {t : Pl K | t.val a = OnePoint.infty}.Finite ∧ ∃ R' : Finset ℂ, HolOn K (↑R')ᶜ (fun t => t.cv a) ∧
    ModOn K Set.univ (fun t => t.cv a) ∧ ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) →
      ‖t.cv a‖ ≤ C * ‖c‖ ^ k
def StCoefL : Prop := ∀ (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) (W : Set ℂ) (R₀ : Finset ℂ)
  (F : Pl K → ℂ), IsOpen W → HolOn K (W \ (R₀ : Set ℂ)) F → ModOn K W F →
  ∃ m : Fin (Module.finrank (RatFunc ℂ) K) → ℂ → ℂ, (∀ i, MeromorphicOn (m i) W) ∧ ∃ R' : Finset ℂ,
    ∀ (t : Pl K) (c : ℂ), c ∈ W → c ∉ R' → t.z = (c : OnePoint ℂ) → F t = ∑ i, m i c * t.cv (b i)
def StCoefG : Prop := ∀ (R₀ : Finset ℂ) (F : Pl K → ℂ), HolOn K (↑R₀)ᶜ F → ModOn K Set.univ F →
  (∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖F t‖ ≤ C * ‖c‖ ^ k) →
  ∃ (a : K) (R' : Finset ℂ), ∀ (t : Pl K) (c : ℂ), c ∉ R' → t.z = (c : OnePoint ℂ) → F t = t.cv a
def StOpenZ : Prop := IsOpenMap (fun t : Pl K => t.z) ∧ ∀ c : OnePoint ℂ, {t : Pl K | t.z = c}.Finite
def StConnK : Prop := ConnectedSpace (Pl K)
end ff
def MeromorphicCocycleSection : Prop := ∀ (N : ℕ) (ι : Type) [Finite ι] (U : ι → Set ℂ) (a₀ : ι) (ρ : ℝ) (R : Finset ℂ)
  (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < N → (∀ a, IsOpen (U a)) → U a₀ = {c | ρ < ‖c‖} →
  (∀ c, ∃ a, c ∈ U a) → (∀ a b i j, MeromorphicOn (fun c => g a b c i j) (U a ∩ U b)) →
  (∀ a b i j, AnalyticOn ℂ (fun c => g a b c i j) ((U a ∩ U b) \ (R : Set ℂ))) →
  (∀ a b e c, c ∈ (U a ∩ U b ∩ U e) \ (R : Set ℂ) → g a b c * g b e c = g a e c) → (∀ a c, c ∈ U a \ (R : Set ℂ) → g a a c = 1) →
  ∃ (f : ι → ℂ → Fin N → ℂ) (R' : Finset ℂ), (∀ a i, MeromorphicOn (fun c => f a c i) (U a)) ∧
    (∀ a i, AnalyticOn ℂ (fun c => f a c i) (U a \ (R' : Set ℂ))) ∧
    (∀ a b c, c ∈ (U a ∩ U b) \ (R' : Set ℂ) → f a c = Matrix.mulVec (g a b c) (f b c)) ∧
    (∃ (k : ℕ) (C ρ' : ℝ), ∀ c, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k) ∧ ∃ a c, c ∈ U a \ (R' : Set ℂ) ∧ f a c ≠ 0
section top
variable (Λ : Type) [CommRing Λ]
def StConnL : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L], FnFld L → ConnectedSpace (Pl L)
def PlaceSpaceCohDimLETwo : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L], FnFld L → CohomologicalDimLE (Pl L) Λ 2
def PlaceSpaceHOneVanishing (n : ℕ) [Tor Λ n] : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L], FnFld L → ∀ M : ModuleCat.{0} Λ,
  Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions (Pl L))).obj ((cst Λ _).obj M)) 1)
def PlaceSpaceHTwoVanishing (n : ℕ) [Tor Λ n] : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L], FnFld L → ∀ M : ModuleCat.{0} Λ,
  Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions (Pl L))).obj ((cst Λ _).obj M)) 2)
def PlaceSpaceAcyclic (n : ℕ) [Tor Λ n] : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L], FnFld L → ∀ M : ModuleCat.{0} Λ, (DerivedArrowOver.cst (specStructureMap (Pl L)) M).Acyc
end top
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
section
variable {L : Type} [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]

instance FunctionFieldTower.twr (E : IntermediateField (RatFunc ℂ) L) : IsScalarTower ℂ E L :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) L, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) E]; rfl

variable (L) in
def Lvl : Type := {E : IntermediateField (RatFunc ℂ) L // FiniteDimensional (RatFunc ℂ) E}

instance : Preorder (Lvl L) := Subtype.preorder _
instance FunctionFieldTower.levelFiniteDimensional (E : Lvl L) : FiniteDimensional (RatFunc ℂ) E.1 := E.2
instance : Nonempty (Lvl L) := ⟨⟨⊥, inferInstance⟩⟩
instance : IsDirectedOrder (Lvl L) where
  directed E E' := ⟨⟨E.1 ⊔ E'.1, inferInstance⟩, show E.1 ≤ E.1 ⊔ E'.1 from le_sup_left,
    show E'.1 ≤ E.1 ⊔ E'.1 from le_sup_right⟩

def plMap {K K' : Type} [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] (f : K →ₐ[ℂ] K') (t : Pl K') : Pl K :=
  ⟨fun a => t.1 (f a),
    ⟨fun c => by rw [AlgHom.commutes]; exact t.2.alg c,
     fun a b x y ha hb => by rw [map_add]; exact t.2.add _ _ x y ha hb,
     fun a b x y ha hb => by rw [map_mul]; exact t.2.mul _ _ x y ha hb,
     fun a ha => by rw [map_inv₀]; exact t.2.inv _ ((map_ne_zero _).2 ha)⟩⟩

theorem plMap_cont {K K' : Type} [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] (f : K →ₐ[ℂ] K') :
    Continuous (plMap f) :=
  continuous_induced_rng.2 (continuous_pi fun a => (continuous_apply (f a)).comp continuous_subtype_val)

def lπ (hR : PlaceRestrictionContinuous) (E : Lvl L) : C(Pl L, Pl E.1) := ⟨Pl.res, (hR _ _).1⟩

def lρ (E E' : Lvl L) (h : E ≤ E') : C(Pl E'.1, Pl E.1) :=
  ⟨plMap ((IntermediateField.inclusion h).restrictScalars ℂ), plMap_cont _⟩

theorem lρ_lπ (hR : PlaceRestrictionContinuous) (E E' : Lvl L) (h : E ≤ E') (t : Pl L) : lρ E E' h (lπ hR E' t) = lπ hR E t := rfl

theorem lρ_comp (hR : PlaceRestrictionContinuous) (E E' : Lvl L) (h : E ≤ E') : (lρ E E' h).comp (lπ hR E') = lπ hR E := rfl

variable [Algebra.IsAlgebraic (RatFunc ℂ) L]

theorem lπ_surj (hR : PlaceRestrictionContinuous) (E : Lvl L) : Function.Surjective (lπ hR E) :=
  (hR _ _).2 (Algebra.IsAlgebraic.tower_top (K := RatFunc ℂ) E.1)

def lvl1 (a : L) : Lvl L :=
  ⟨IntermediateField.adjoin (RatFunc ℂ) {a},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)⟩

theorem mem_lvl1 (a : L) : a ∈ (lvl1 a).1 := IntermediateField.mem_adjoin_simple_self _ a

theorem lπ_sep (hR : PlaceRestrictionContinuous) (t t' : Pl L) (h : ∀ E : Lvl L, lπ hR E t = lπ hR E t') : t = t' := by
  apply Subtype.ext; funext a
  have := congrArg (fun s : Pl (lvl1 a).1 => s.1 ⟨a, mem_lvl1 a⟩) (h (lvl1 a))
  exact this
end

theorem fnFld_alg (L : Type) [Field L] [Algebra ℂ L] (h : FnFld L) :
    ∃ (_ : Algebra (RatFunc ℂ) L), IsScalarTower ℂ (RatFunc ℂ) L ∧ Algebra.IsAlgebraic (RatFunc ℂ) L := by
  obtain ⟨-, x, hx, halg⟩ := h
  let e := RatFunc.algEquivOfTranscendental x hx
  let φ : RatFunc ℂ →ₐ[ℂ] L := (IntermediateField.adjoin ℂ {x}).val.comp e.toAlgHom
  letI : Algebra (RatFunc ℂ) L := φ.toRingHom.toAlgebra
  have tw : IsScalarTower ℂ (RatFunc ℂ) L := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  refine ⟨this, tw, ⟨fun a => ?_⟩⟩
  obtain ⟨p, hp0, hp⟩ := halg.isAlgebraic a
  refine ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  convert hp using 2
  rw [Polynomial.aeval_def]; congr 1
  ext y; simp [RingHom.algebraMap_toAlgebra, φ]
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace PlaceSpaceProperties
section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

def StFibreInf : Prop := {t : Pl K | t.z = OnePoint.infty}.Finite

def StModGrowth : Prop := ∀ a : K, ModOn K Set.univ (fun t => t.cv a) ∧
  ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖t.cv a‖ ≤ C * ‖c‖ ^ k

def PlacesComputeCharpoly : Prop := ∀ e : K, ∃ R : Finset ℂ, ∀ c : ℂ, c ∉ R →
  ∀ σ : Fin (Module.finrank (RatFunc ℂ) K) → Pl K, Function.Injective σ → (∀ k, (σ k).z = (c : OnePoint ℂ)) →
    (∀ k, (σ k).val e = (((σ k).cv e : ℂ) : OnePoint ℂ)) ∧
    (∀ j, ∃ h : (Algebra.leftMulMatrix (RegularAtMinpoly.ratFuncPowerBasis K).basis e).charpoly.coeff j ∈ RationalLocalFactorization.locAt c,
      RationalLocalFactorization.evAt c ⟨_, h⟩ = (∏ k, (X - C ((σ k).cv e))).coeff j) ∧
    ∃ h : Algebra.trace (RatFunc ℂ) K e ∈ RationalLocalFactorization.locAt c, RationalLocalFactorization.evAt c ⟨_, h⟩ = ∑ k, (σ k).cv e

def StGoodFib : Prop := ∃ R : Finset ℂ, ∀ c : ℂ, c ∉ R →
  ∃ σ : Fin (Module.finrank (RatFunc ℂ) K) → Pl K, Function.Injective σ ∧ ∀ k, (σ k).z = (c : OnePoint ℂ)

def PlaceIsLimitOfNearbyPlaces : Prop := ∀ (t : Pl K), ∀ V ∈ 𝓝 t, ∀ᶠ x in 𝓝[≠] t.z, ∃ s ∈ V, s.z = x

def StLemO : Prop := CHaus (Pl K) → PlacesComputeCharpoly K → StGoodFib K → PlaceIsLimitOfNearbyPlaces K
def StCoefFrom : Prop := StCov K → PlacesComputeCharpoly K → StCoefL K ∧ StCoefG K
def StConnFrom : Prop := StCoefG K → StCov K → PlaceIsLimitOfNearbyPlaces K → StConnK K
def StOpenFrom : Prop := PlaceIsLimitOfNearbyPlaces K → StFibreInf K → StOpenZ K

end ff
end PlaceSpaceProperties
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace PsI
open RationalPlaceValues

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]

lemma poly_expand (p : ℂ[X]) (n : ℕ) (hn : p.natDegree < n) :
    algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) p) =
      ∑ i ∈ Finset.range n, algebraMap ℂ K (p.coeff i) * zc K ^ i := by
  conv_lhs => rw [p.as_sum_range' n hn]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  rfl

lemma value_top (t : Pl K) (hz : t.z = OnePoint.infty) (p : ℂ[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    t.1 (algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) p) * (zc K)⁻¹ ^ d) =
      ((p.coeff d : ℂ) : OnePoint ℂ) := by
  have hz' : t.1 (zc K) = OnePoint.infty := hz
  have h0 : zc K ≠ 0 := ne_zero_of_infty t hz'
  have hw : t.1 (zc K)⁻¹ = (0 : ℂ) := v_inv_infty t hz'
  have e : algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) p) * (zc K)⁻¹ ^ d =
      ∑ i ∈ Finset.range (d + 1), algebraMap ℂ K (p.coeff i) * (zc K)⁻¹ ^ (d - i) := by
    rw [poly_expand p (d + 1) (Nat.lt_succ_of_le hd), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    conv_lhs => rw [← Nat.sub_add_cancel hi', pow_add ((zc K)⁻¹)]
    rw [mul_assoc, mul_left_comm (zc K ^ i), ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]
  rw [e, v_sum t _ _ (fun i => p.coeff i * (0 : ℂ) ^ (d - i))
    (fun i _ => v_mul t (v_alg t _) (v_pow t hw _))]
  congr 1
  rw [Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have : d - i ≠ 0 := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      omega
    simp [this]
  · simp

variable [FiniteDimensional (RatFunc ℂ) K]

lemma card_le (s : Finset (Pl K)) (hs : ∀ t ∈ s, t.z = OnePoint.infty) :
    s.card ≤ Module.finrank (RatFunc ℂ) K := by
  classical
  choose e he using fun t : s => PlaceFibreCardinality.exists_dual s t.2
  have hli : LinearIndependent (RatFunc ℂ) e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hi0
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℂ[X]) g
    choose p hp using hb
    have hb0 : algebraMap ℂ[X] (RatFunc ℂ) (b : ℂ[X]) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero b.2)
    have hp' : ∀ i, algebraMap ℂ[X] (RatFunc ℂ) (p i) =
        algebraMap ℂ[X] (RatFunc ℂ) (b : ℂ[X]) * g i := fun i => by
      rw [hp i, Algebra.smul_def]
    have hp0 : p i0 ≠ 0 := by
      rintro h
      have := hp' i0
      rw [h, map_zero] at this
      exact (mul_ne_zero hb0 hi0) this.symm
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => p i ≠ 0)
      (fun i => (p i).natDegree) ⟨i0, by simp [hp0]⟩
    have hj0 : p j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hdeg : ∀ i, (p i).natDegree ≤ (p j).natDegree := fun i => by
      by_cases h : p i = 0
      · simp [h]
      · exact hmax i (by simp [h])
    set d := (p j).natDegree with hd
    have e0 : ∑ i, (algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) (p i)) * (zc K)⁻¹ ^ d) * e i = 0 := by
      have := congrArg (fun x => algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) (b : ℂ[X])) *
        (zc K)⁻¹ ^ d * x) hg
      simp only [mul_zero, Finset.mul_sum, Algebra.smul_def] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp' i, map_mul]
      ring
    have tj := v_sum j.1 Finset.univ
      (fun i => (algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) (p i)) * (zc K)⁻¹ ^ d) * e i)
      (fun i => (p i).coeff d * if j.1 = i.1 then 1 else 0)
      (fun i _ => v_mul j.1 (value_top j.1 (hs _ j.2) (p i) d (hdeg i)) (he i j.1 j.2))
    rw [e0, v_zero] at tj
    have h0 := OnePoint.coe_injective tj
    simp only [Subtype.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
    exact (leadingCoeff_ne_zero.2 hj0) h0.symm
  simpa using hli.fintype_card_le_finrank

variable (K)

theorem stFibreInf : PlaceSpaceProperties.StFibreInf K := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq (s := {t : Pl K | t.z = OnePoint.infty}) h
    (Module.finrank (RatFunc ℂ) K + 1)
  have := card_le s fun t ht => hs ht
  omega

end PsI
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter
namespace UniformisedCohomology
namespace FunctionFieldModerateGrowth
open RationalPlaceValues

def polynomialToFunctionField (K : Type) [Field K] [Algebra (RatFunc ℂ) K] : ℂ[X] →+* K :=
  (algebraMap (RatFunc ℂ) K).comp (algebraMap ℂ[X] (RatFunc ℂ))

lemma exists_int {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] (a : K) :
    ∃ q : ℂ[X], q ≠ 0 ∧ ∃ G : ℂ[X][X], G.Monic ∧ eval₂ (polynomialToFunctionField K) (polynomialToFunctionField K q * a) G = 0 := by
  let _ : Algebra ℂ[X] K := (polynomialToFunctionField K).toAlgebra
  have : IsScalarTower ℂ[X] (RatFunc ℂ) K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic ℂ[X] K := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc ℂ)).2 inferInstance
  obtain ⟨q, hq, G, hG, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℂ[X]) a).exists_integral_multiple
  refine ⟨q, hq, G, hG, ?_⟩
  rw [Algebra.smul_def] at h
  exact h

lemma root_bound (p : ℂ[X]) (hp : p.Monic) (w : ℂ) (hw : p.eval w = 0) :
    ‖w‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖w‖ ≤ 1
  · linarith
  push Not at h1
  have e := eval_eq_sum_range (p := p) w
  rw [hw, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at e
  have e2 : w ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * w ^ i :=
    eq_neg_of_add_eq_zero_right e.symm
  have h2 : ‖w‖ ^ p.natDegree ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖w‖ ^ i := by
    rw [← norm_pow, e2, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
  rcases hN : p.natDegree with _ | n
  · rw [hN] at h2; simp at h2; linarith
  rw [hN] at h2
  have h3 : ‖w‖ * ‖w‖ ^ n ≤ (∑ i ∈ Finset.range (n + 1), ‖p.coeff i‖) * ‖w‖ ^ n := by
    rw [Finset.sum_mul, mul_comm, ← pow_succ]
    refine h2.trans (Finset.sum_le_sum fun i hi => ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
  have h4 := le_of_mul_le_mul_right h3 (pow_pos (by linarith : 0 < ‖w‖) n)
  linarith

section pl
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]

lemma val_root (t : Pl K) {c : ℂ} (hz : t.z = c) (G : ℂ[X][X]) (hG : G.Monic) (b : K)
    (hb : eval₂ (polynomialToFunctionField K) b G = 0) : ∃ w : ℂ, t.1 b = w ∧ (G.map (evalRingHom c)).eval w = 0 := by
  have hv : ∀ p : ℂ[X], t.1 (polynomialToFunctionField K p) = p.eval c := fun p => v_poly t hz p
  set N := G.natDegree with hN
  rw [eval₂_eq_sum_range] at hb
  rcases hy : t.1 b with _ | w
  · exfalso
    have hb0 : b ≠ 0 := ne_zero_of_infty t hy
    have hu := v_inv_infty t hy
    have key : (0 : K) = ∑ i ∈ Finset.range (N + 1), polynomialToFunctionField K (G.coeff i) * b⁻¹ ^ (N - i) := by
      have : (0 : K) = (∑ i ∈ Finset.range (N + 1), polynomialToFunctionField K (G.coeff i) * b ^ i) * b⁻¹ ^ N := by
        rw [hb, zero_mul]
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc, pow_sub₀ _ (inv_ne_zero hb0) hi']
      simp only [inv_pow, inv_inv]; ring
    have hs := v_sum t (Finset.range (N + 1)) _ (fun i => (G.coeff i).eval c * (0 : ℂ) ^ (N - i))
      (fun i _ => v_mul t (hv (G.coeff i)) (v_pow t hu (N - i)))
    rw [← key, v_zero, Finset.sum_eq_single N (fun i hi hne => by
        rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne)),
          mul_zero]) (by simp)] at hs
    rw [hN, hG.coeff_natDegree, eval_one, Nat.sub_self, pow_zero, mul_one] at hs
    exact zero_ne_one (OnePoint.coe_injective hs)
  · refine ⟨w, rfl, ?_⟩
    have hs := v_sum t (Finset.range (N + 1)) _ (fun i => (G.coeff i).eval c * w ^ i)
      (fun i _ => v_mul t (hv (G.coeff i)) (v_pow t hy i))
    rw [hb, v_zero] at hs
    rw [eval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le natDegree_map_le)]
    simpa [coeff_map] using (OnePoint.coe_injective hs).symm

lemma bound [FiniteDimensional (RatFunc ℂ) K] (a : K) : ∃ q : ℂ[X], q ≠ 0 ∧ ∃ (s : Finset ℕ) (f : ℕ → ℂ[X]),
    ∀ (t : Pl K) (c : ℂ), t.z = c → ‖q.eval c * t.cv a‖ ≤ 1 + ∑ i ∈ s, ‖(f i).eval c‖ := by
  obtain ⟨q, hq, G, hG, hb⟩ := exists_int a
  refine ⟨q, hq, Finset.range G.natDegree, G.coeff, fun t c hz => ?_⟩
  have hS : 0 ≤ ∑ i ∈ Finset.range G.natDegree, ‖(G.coeff i).eval c‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨w, hw, hr⟩ := val_root t hz G hG _ hb
  have hcv : ∀ x : OnePoint ℂ, t.1 a = x → t.cv a = x.elim 0 id := fun x hx => by
    show (t.1 a).elim 0 id = _; rw [hx]
  rcases ha : t.1 a with _ | x
  · rw [hcv _ ha]
    have : (OnePoint.elim (none : OnePoint ℂ) (0 : ℂ) id) = 0 := rfl
    rw [this, mul_zero, norm_zero]; linarith
  · rw [hcv _ ha]
    have hx : (OnePoint.elim (some x : OnePoint ℂ) (0 : ℂ) id) = x := rfl
    rw [hx]
    have hm := v_mul t (show t.1 (polynomialToFunctionField K q) = q.eval c from v_poly t hz q) ha
    rw [hw] at hm
    rw [← OnePoint.coe_injective hm]
    have hB := root_bound _ (hG.map (evalRingHom c)) w hr
    rw [hG.natDegree_map] at hB
    simpa [coeff_map] using hB

end pl

lemma sum_growth (s : Finset ℕ) (f : ℕ → ℂ[X]) : ∃ (k : ℕ) (C : ℝ), ∀ c : ℂ, 1 ≤ ‖c‖ →
    1 + ∑ i ∈ s, ‖(f i).eval c‖ ≤ C * ‖c‖ ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, fun c _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨k, C, h⟩ := ih
    obtain ⟨L, hL, hg⟩ := MeromorphicGrowthLiouville.polyGrowth (f i)
    refine ⟨k + (f i).natDegree, L + |C|, fun c hc => ?_⟩
    rw [Finset.sum_insert hi]
    have h1 := hg c hc
    have h2 := h c hc
    have h3 : ‖c‖ ^ (f i).natDegree ≤ ‖c‖ ^ (k + (f i).natDegree) := pow_le_pow_right₀ hc (by omega)
    have h4 : ‖c‖ ^ k ≤ ‖c‖ ^ (k + (f i).natDegree) := pow_le_pow_right₀ hc (by omega)
    have h5 : C * ‖c‖ ^ k ≤ |C| * ‖c‖ ^ (k + (f i).natDegree) :=
      mul_le_mul (le_abs_self _) h4 (by positivity) (abs_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h3 hL
    rw [add_mul]; linarith

lemma lower (q : ℂ[X]) (hq : q ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ, ∀ c : ℂ, ρ ≤ ‖c‖ → δ ≤ ‖q.eval c‖ := by
  by_cases hd : 0 < q.degree
  · have h := q.tendsto_norm_atTop hd (l := comap (fun c : ℂ => ‖c‖) atTop) (z := id) tendsto_comap
    have h2 := h.eventually_ge_atTop 1
    rw [eventually_comap] at h2
    obtain ⟨ρ, hρ⟩ := eventually_atTop.1 h2
    exact ⟨1, one_pos, ρ, fun c hc => hρ _ hc c rfl⟩
  · have e := eq_C_of_degree_le_zero (not_lt.1 hd)
    have h0 : q.coeff 0 ≠ 0 := fun h => hq (by rw [e, h, C_0])
    exact ⟨‖q.coeff 0‖, norm_pos_iff.2 h0, 0, fun c _ => by rw [e]; simp⟩

theorem stModGrowth (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
    [FiniteDimensional (RatFunc ℂ) K] : PlaceSpaceProperties.StModGrowth K := fun a => by
  obtain ⟨q, hq, s, f, h⟩ := bound a
  refine ⟨⟨q, hq, fun C hC _ => ?_⟩, ?_⟩
  · have cont : Continuous (fun c : ℂ => 1 + ∑ i ∈ s, ‖(f i).eval c‖) :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (f i).continuous.norm)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn cont.continuousOn
    exact ⟨M, fun t c hc hz => (h t c hz).trans ((Real.le_norm_self _).trans (hM c hc))⟩
  · obtain ⟨k, B, hg⟩ := sum_growth s f
    obtain ⟨δ, hδ, ρ, hρ⟩ := lower q hq
    refine ⟨k, δ⁻¹ * B, max ρ 1, fun t c hc hz => ?_⟩
    have h1 := hg c ((le_max_right _ _).trans hc)
    have h2 := hρ c ((le_max_left _ _).trans hc)
    have h3 := h t c hz
    rw [norm_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (t.cv a))
    rw [mul_assoc, le_inv_mul_iff₀ hδ]
    linarith

end FunctionFieldModerateGrowth
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace PlaceCoveringGoodFibres
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots SheetFunctionAlgebra SheetPlaceContinuity SheetExhaustion SheetHolomorphy

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

lemma fibre_finite (c : ℂ) : {t : Pl K | t.z = (c : OnePoint ℂ)}.Finite := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h ((ratFuncPowerBasis K).dim + 1)
  have := fibre_le c s (fun t ht => hs ht); omega

lemma poles_finite (a : K) : {t : Pl K | t.val a = OnePoint.infty}.Finite := by
  have hS : ({c : ℂ | ¬ RegAt c (generatorMinpoly K)} ∪ {c | ¬ RegAt c (coordP K a)}).Finite :=
    (bad_set_finite _).union (bad_set_finite _)
  refine ((PsI.stFibreInf (K := K)).union (hS.biUnion fun c _ => fibre_finite K c)).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  rcases hz : t.z with _ | c
  · exact Or.inl hz
  · refine Or.inr (Set.mem_biUnion (x := c) ?_ hz)
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨w, hw, -⟩ := v_gen t hz hc.1
    have := v_aeval t hz _ hw _ hc.2
    rw [aeval_coordP] at this
    exact OnePoint.coe_ne_infty _ (this.symm.trans ht)

theorem stCovW : StCov K := by
  have h := dim_eq K
  refine ⟨(bad_finite' K).toFinset, fun c hc => ?_, fun a => ⟨poles_finite K a, (irregularPointSet_finite a).toFinset, ?_,
    (FunctionFieldModerateGrowth.stModGrowth K a).1, (FunctionFieldModerateGrowth.stModGrowth K a).2⟩⟩
  · have hg : GoodAt K c := by simpa using hc
    obtain ⟨V, hVo, hcV, -, S, hS⟩ := cover hg
    refine ⟨V, hVo.mem_nhds hcV, fun k => sheetPlace (S (Fin.cast h.symm k)), fun k => sheet_cont _,
      fun k u => sheet_z _ u, fun t u ht => ?_⟩
    obtain ⟨m, hm, hu⟩ := sheets_exhaust S hS u t ht
    refine ⟨Fin.cast h m, by simpa using hm, fun k hk => ?_⟩
    have := hu _ hk
    rw [← this]; simp
  · rw [Set.Finite.coe_toFinset]; exact holOn a

theorem stGoodFibW : PlaceSpaceProperties.StGoodFib K := by
  have h := dim_eq K
  refine ⟨(bad_finite' K).toFinset, fun c hc => ?_⟩
  have hg : GoodAt K c := by simpa using hc
  obtain ⟨V, hVo, hcV, -, S, hS⟩ := cover hg
  refine ⟨fun k => sheetPlace (S (Fin.cast h.symm k)) ⟨c, hcV⟩, fun k l hkl => ?_, fun k => sheet_z _ _⟩
  have := congrArg (fun t : Pl K => t.1 (ratFuncPowerBasis K).gen) hkl
  simp only [sheet_gen] at this
  have := hS c hcV _ _ (OnePoint.coe_injective this)
  exact Fin.cast_injective _ this

end ff
end PlaceCoveringGoodFibres
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace PlaceIndicator
open RationalPlaceValues PlaceSpaceProperties
section ff
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K]

open scoped Classical in
def placeIndicator₂ (A : Set (Pl K)) (t : Pl K) : ℂ := if t ∈ A then 1 else 0

omit [Algebra (RatFunc ℂ) K] in
lemma placeIndicator₂_norm (A : Set (Pl K)) (t : Pl K) : ‖placeIndicator₂ A t‖ ≤ 1 := by
  unfold placeIndicator₂; split_ifs <;> simp

omit [Algebra (RatFunc ℂ) K] in
lemma near_open {U : Set ℂ} (hU : IsOpen U) {σ : U → Pl K} (hσ : Continuous σ) {B : Set (Pl K)} (hB : IsOpen B)
    {c : ℂ} (hc : c ∈ U) (hm : σ ⟨c, hc⟩ ∈ B) : ∀ᶠ x in 𝓝 c, ∃ h : x ∈ U, σ ⟨x, h⟩ ∈ B := by
  have := (hU.isOpenMap_subtype_val _ (hB.preimage hσ)).mem_nhds ⟨⟨c, hc⟩, hm, rfl⟩
  filter_upwards [this]
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.2, hu⟩

lemma placeIndicator₂_hol {A : Set (Pl K)} (hA : IsClopen A) (W : Set ℂ) : HolOn K W (placeIndicator₂ A) := by
  intro U σ hU _ hσ _ c hc
  apply DifferentiableAt.differentiableWithinAt
  by_cases hm : σ ⟨c, hc⟩ ∈ A
  · refine (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [near_open hU hσ hA.isOpen hc hm]
    rintro x ⟨h, hx⟩
    simp [h, placeIndicator₂, hx]
  · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [near_open hU hσ hA.compl.isOpen hc hm]
    rintro x ⟨h, hx⟩
    have hx' : σ ⟨x, h⟩ ∉ A := hx
    simp [h, placeIndicator₂, hx']

lemma placeIndicator₂_mod (A : Set (Pl K)) : ModOn K Set.univ (placeIndicator₂ A) :=
  ⟨1, one_ne_zero, fun _ _ _ => ⟨1, fun t c _ _ => by simpa using placeIndicator₂_norm A t⟩⟩

lemma dense_off (hO : PlaceIsLimitOfNearbyPlaces K) {S : Set ℂ} (hS : S.Finite) :
    Dense {t : Pl K | ∃ c : ℂ, c ∉ S ∧ t.z = (c : OnePoint ℂ)} := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨t, ht⟩
  have hT : (insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' S) \ {t.z}).Finite :=
    ((hS.image _).insert _).subset Set.sdiff_subset
  have h2 : ∀ᶠ x in 𝓝[≠] t.z, x ∉ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' S) \ {t.z} :=
    eventually_nhdsWithin_of_eventually_nhds
      (hT.isClosed.isOpen_compl.mem_nhds (by simp))
  have h3 : ∀ᶠ x in 𝓝[≠] t.z, x ≠ t.z := eventually_mem_nhdsWithin
  obtain ⟨x, ⟨s, hs, rfl⟩, hx, hne⟩ := ((hO t V (hV.mem_nhds ht)).and (h2.and h3)).exists
  refine ⟨s, hs, ?_⟩
  induction hz : s.z using OnePoint.rec with
  | infty => exact absurd (Or.inl hz) (fun h => hx ⟨h, hne⟩)
  | coe c =>
    refine ⟨c, fun hc => hx ⟨Or.inr ⟨c, hc, hz.symm⟩, hne⟩, hz⟩

end ff
section main
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

theorem stOpenFrom : StOpenFrom K := by
  intro hO hI
  refine ⟨?_, ?_⟩
  · intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    show _ ∈ 𝓝 t.z
    rw [← nhdsNE_sup_pure]
    refine mem_sup.2 ⟨?_, mem_pure.2 ⟨t, ht, rfl⟩⟩
    filter_upwards [hO t V (hV.mem_nhds ht)]
    rintro x ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · intro c
    induction c using OnePoint.rec with
    | infty => exact hI
    | coe c =>
      by_contra hinf
      obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank (RatFunc ℂ) K + 1)
      have := PlaceFibreCardinality.stFibreCard K c s (fun t ht => hs ht)
      omega

omit [IsScalarTower ℂ (RatFunc ℂ) K] in
lemma idem_of {A : Set (Pl K)} (hC : StCov K) (a : K) (R' : Finset ℂ)
    (ha : ∀ (t : Pl K) (c : ℂ), c ∉ R' → t.z = (c : OnePoint ℂ) → placeIndicator₂ A t = t.cv a) : a * a - a = 0 := by
  classical
  by_contra hb
  obtain ⟨R, hR, hP⟩ := hC
  have hN : 0 < Module.finrank (RatFunc ℂ) K := Module.finrank_pos
  have hex : ∀ c : ℂ, c ∉ R → ∃ t : Pl K, t.z = (c : OnePoint ℂ) := by
    intro c hc
    obtain ⟨U, hU, σ, -, hz, -⟩ := hR c hc
    exact ⟨σ ⟨0, hN⟩ ⟨c, mem_of_mem_nhds hU⟩, hz _ _⟩
  have hne : Nonempty (Pl K) := by
    obtain ⟨c, hc⟩ := (Finset.finite_toSet R).infinite_compl.nonempty
    obtain ⟨t, -⟩ := hex c hc
    exact ⟨t⟩
  choose! τ hτ using hex
  have hinf : (((R ∪ R' : Finset ℂ) : Set ℂ)ᶜ).Infinite := (Finset.finite_toSet _).infinite_compl
  have hinj : Set.InjOn τ (((R ∪ R' : Finset ℂ) : Set ℂ)ᶜ) := by
    intro x hx y hy e
    have hx' : x ∉ R := fun h => hx (by simp [h])
    have hy' : y ∉ R := fun h => hy (by simp [h])
    have := hτ x hx'
    rw [e, hτ y hy'] at this
    exact (OnePoint.coe_injective this).symm
  have hfin : ({t : Pl K | t.val a = OnePoint.infty} ∪ {t : Pl K | t.val (a * a - a)⁻¹ = OnePoint.infty}).Finite :=
    (hP a).1.union (hP _).1
  obtain ⟨t, ⟨c, hc, rfl⟩, ht⟩ := (hinf.image hinj).exists_notMem_finite hfin
  have hcR : c ∉ R := fun h => hc (by simp [h])
  have hcR' : c ∉ R' := fun h => hc (by simp [h])
  have h1 : (τ c).val a ≠ OnePoint.infty := fun h => ht (Or.inl h)
  have h2 : (τ c).1 a = (((τ c).cv a : ℂ) : OnePoint ℂ) := by
    unfold Pl.cv Pl.val at *
    induction hv : (τ c).1 a using OnePoint.rec with
    | infty => exact absurd hv h1
    | coe x => rfl
  have h3 := ha (τ c) c hcR' (hτ c hcR)
  have h4 : (τ c).cv a * (τ c).cv a - (τ c).cv a = 0 := by
    rw [← h3]; unfold placeIndicator₂; split_ifs <;> simp
  have h5 := v_sub (τ c) (v_mul (τ c) h2 h2) h2
  rw [h4] at h5
  exact ht (Or.inr (v_inv_zero (τ c) h5 hb))

omit [IsScalarTower ℂ (RatFunc ℂ) K] in
theorem stConnFrom : StConnFrom K := by
  intro hG hC hO
  have hne : Nonempty (Pl K) := by
    obtain ⟨R, hR, -⟩ := hC
    have hN : 0 < Module.finrank (RatFunc ℂ) K := Module.finrank_pos
    obtain ⟨c, hc⟩ := (Finset.finite_toSet R).infinite_compl.nonempty
    obtain ⟨U, hU, σ, -⟩ := hR c hc
    exact ⟨σ ⟨0, hN⟩ ⟨c, mem_of_mem_nhds hU⟩⟩
  have hpre : PreconnectedSpace (Pl K) := by
    rw [preconnectedSpace_iff_clopen]
    intro A hA
    obtain ⟨a, R', ha⟩ := hG ∅ (placeIndicator₂ A) (placeIndicator₂_hol hA _) (placeIndicator₂_mod A)
      ⟨0, 1, 0, fun t c _ _ => by simpa using placeIndicator₂_norm A t⟩
    have hidem := idem_of K hC a R' ha
    have hD := dense_off hO (Finset.finite_toSet R')
    have h01 : a = 0 ∨ a = 1 := by
      have : a * (a - 1) = 0 := by rw [mul_sub, mul_one]; exact hidem
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    rcases h01 with rfl | rfl
    · left
      by_contra hA0
      obtain ⟨t, ht, c, hc, hz⟩ := hD.inter_open_nonempty A hA.isOpen (Set.nonempty_iff_ne_empty.2 hA0)
      have h := ha t c hc hz
      have hv : t.cv 0 = 0 := by
        show (t.1 0).elim 0 id = 0
        rw [v_zero]; rfl
      rw [hv] at h
      simp [placeIndicator₂, ht] at h
    · right
      by_contra hA1
      have hc' : Aᶜ.Nonempty := by
        rw [Set.nonempty_compl]; exact hA1
      obtain ⟨t, ht, c, hc, hz⟩ := hD.inter_open_nonempty _ hA.compl.isOpen hc'
      have h := ha t c hc hz
      have hv : t.cv 1 = 1 := by
        show (t.1 1).elim 0 id = 1
        rw [v_one]; rfl
      have ht' : t ∉ A := ht
      rw [hv] at h
      simp [placeIndicator₂, ht'] at h
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

end main
end PlaceIndicator
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace FibreSumHolomorphy
open RationalLocalFactorization RationalPlaceValues

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

lemma fib_finite (c : ℂ) : {t : Pl K | t.z = (c : OnePoint ℂ)}.Finite := by
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank (RatFunc ℂ) K + 1)
  have := PlaceFibreCardinality.stFibreCard K c s (fun t ht => hs ht)
  omega

def fibre (c : ℂ) : Finset (Pl K) := (fib_finite c).toFinset

lemma mem_fib {c : ℂ} {t : Pl K} : t ∈ fibre c ↔ t.z = (c : OnePoint ℂ) := by simp [fibre]

lemma fib_card (c : ℂ) : (fibre (K := K) c).card ≤ Module.finrank (RatFunc ℂ) K :=
  PlaceFibreCardinality.stFibreCard K c _ (fun _ ht => mem_fib.1 ht)

def fibreSum₄ (g F : Pl K → ℂ) (c : ℂ) : ℂ := ∑ t ∈ fibre c, g t * F t

lemma fibreSum_eq_sum {ι : Type} [Fintype ι] {c : ℂ} (σ : ι → Pl K) (hz : ∀ k, (σ k).z = (c : OnePoint ℂ))
    (hu : ∀ t : Pl K, t.z = (c : OnePoint ℂ) → ∃! k, σ k = t) (g F : Pl K → ℂ) :
    fibreSum₄ g F c = ∑ k, g (σ k) * F (σ k) := by
  classical
  have hinj : Function.Injective σ := fun a b h => (hu _ (hz b)).unique h rfl
  have e : fibre c = Finset.univ.image σ := by
    ext t; rw [mem_fib, Finset.mem_image]
    constructor
    · intro ht; obtain ⟨k, hk, -⟩ := hu t ht; exact ⟨k, Finset.mem_univ _, hk⟩
    · rintro ⟨k, -, rfl⟩; exact hz k
  rw [fibreSum₄, e, Finset.sum_image (fun a _ b _ h => hinj h)]

lemma fibreSum_const_mul (g F : Pl K → ℂ) (c a b : ℂ) :
    a * b * fibreSum₄ g F c = fibreSum₄ (fun t => a * g t) (fun t => b * F t) c := by
  rw [fibreSum₄, fibreSum₄, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

lemma norm_fibreSum_le {g F : Pl K → ℂ} {c : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ t : Pl K, t.z = (c : OnePoint ℂ) → ‖g t‖ ≤ A) (hF : ∀ t : Pl K, t.z = (c : OnePoint ℂ) → ‖F t‖ ≤ B) :
    ‖fibreSum₄ g F c‖ ≤ Module.finrank (RatFunc ℂ) K * (A * B) := by
  calc ‖fibreSum₄ g F c‖ ≤ ∑ t ∈ fibre c, ‖g t * F t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ fibre c, A * B := Finset.sum_le_sum fun t ht => by
        rw [norm_mul]; exact mul_le_mul (hg t (mem_fib.1 ht)) (hF t (mem_fib.1 ht)) (norm_nonneg _) hA
    _ = (fibre (K := K) c).card * (A * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fib_card c) (mul_nonneg hA hB)

lemma holOn_mono {W W' : Set ℂ} {F : Pl K → ℂ} (h : HolOn K W F) (hW : W' ⊆ W) : HolOn K W' F :=
  fun U σ hU hUW hσ hz => h U σ hU (hUW.trans hW) hσ hz

lemma differentiableAt_fibreSum {g F : Pl K → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : HolOn K W g) (hF : HolOn K W F)
    {c : ℂ} (hc : c ∈ W) {U : Set ℂ} (hU : U ∈ 𝓝 c) (σ : Fin (Module.finrank (RatFunc ℂ) K) → U → Pl K)
    (hσ : ∀ k, Continuous (σ k)) (hz : ∀ k u, (σ k u).z = ((u : ℂ) : OnePoint ℂ))
    (hu : ∀ (t : Pl K) (u : U), t.z = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t) :
    DifferentiableAt ℂ (fibreSum₄ g F) c := by
  set V := interior U ∩ W with hV
  have hVo : IsOpen V := isOpen_interior.inter hW
  have hcV : c ∈ V := ⟨mem_interior_iff_mem_nhds.2 hU, hc⟩
  let τ : Fin (Module.finrank (RatFunc ℂ) K) → V → Pl K := fun k v => σ k ⟨v, interior_subset v.2.1⟩
  have hτ : ∀ k, Continuous (τ k) := fun k => (hσ k).comp (by fun_prop)
  have hτz : ∀ k (v : V), (τ k v).z = ((v : ℂ) : OnePoint ℂ) := fun k v => hz k _
  have dg : ∀ k, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ ∀ x (h : x ∈ V), G x = g (τ k ⟨x, h⟩) :=
    fun k => ⟨_, hg V (τ k) hVo Set.inter_subset_right (hτ k) (hτz k), fun x h => dif_pos h⟩
  have dF : ∀ k, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ ∀ x (h : x ∈ V), G x = F (τ k ⟨x, h⟩) :=
    fun k => ⟨_, hF V (τ k) hVo Set.inter_subset_right (hτ k) (hτz k), fun x h => dif_pos h⟩
  choose Gg hGg using dg
  choose GF hGF using dF
  have hd : DifferentiableAt ℂ (fun x => ∑ k, Gg k x * GF k x) c :=
    DifferentiableAt.fun_sum fun k _ =>
      ((hGg k).1.differentiableAt (hVo.mem_nhds hcV)).fun_mul ((hGF k).1.differentiableAt (hVo.mem_nhds hcV))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hcV] with x hx
  rw [fibreSum_eq_sum (fun k => τ k ⟨x, hx⟩) (fun k => hτz k _) (fun t ht => hu t _ ht)]
  exact Finset.sum_congr rfl fun k _ => by rw [(hGg k).2 x hx, (hGF k).2 x hx]

end FibreSumHolomorphy
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace FibreSumGrowth
open RationalLocalFactorization RationalPlaceValues FibreSumHolomorphy

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

lemma ball_in {W : Set ℂ} (hW : IsOpen W) {c : ℂ} (hc : c ∈ W) : ∃ ε > 0, Metric.closedBall c ε ⊆ W := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hW c hc
  exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans h⟩

lemma meromorphicAt_fibreSum {g F : Pl K → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : ModOn K Set.univ g) (hF : ModOn K W F)
    {c : ℂ} (hc : c ∈ W) (hd : ∀ᶠ u in 𝓝[≠] c, DifferentiableAt ℂ (fibreSum₄ g F) u) :
    MeromorphicAt (fibreSum₄ g F) c := by
  obtain ⟨ε, hε, hB⟩ := ball_in hW hc
  obtain ⟨Qg, hQg, hg'⟩ := hg
  obtain ⟨Q, hQ, hF'⟩ := hF
  obtain ⟨Mg, hMg⟩ := hg' _ (isCompact_closedBall c ε) (Set.subset_univ _)
  obtain ⟨MF, hMF⟩ := hF' _ (isCompact_closedBall c ε) hB
  set G : ℂ → ℂ := fun u => Qg.eval u * Q.eval u * fibreSum₄ g F u with hG
  have hGm : MeromorphicAt G c := by
    refine MeromorphicGrowthLiouville.stMeroBound G c 0 (Module.finrank (RatFunc ℂ) K * (max Mg 0 * max MF 0)) ?_ ?_
    · filter_upwards [hd] with u hu
      exact (Qg.differentiableAt.mul Q.differentiableAt).mul hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds c hε)] with u hu
      rw [pow_zero, mul_one, hG]; dsimp only
      rw [fibreSum_const_mul]
      exact norm_fibreSum_le (le_max_right _ _) (le_max_right _ _)
        (fun t ht => (hMg t u hu ht).trans (le_max_left _ _)) (fun t ht => (hMF t u hu ht).trans (le_max_left _ _))
  have hroots : {u : ℂ | IsRoot (Qg * Q) u}.Finite := Polynomial.finite_setOfPred_isRoot (mul_ne_zero hQg hQ)
  refine (((RationalFunctionAnalytic.polynomial_eval_analyticAt (Qg * Q) c).meromorphicAt.inv).mul hGm).congr ?_
  filter_upwards [SheetFunctionAlgebra.eventually_nhdsNE_notMem_finite hroots c] with u hu
  have h0 : (Qg * Q).eval u ≠ 0 := hu
  rw [eval_mul] at h0
  simp only [Pi.mul_apply, Pi.inv_apply, hG, eval_mul]
  rw [inv_mul_eq_div]
  exact mul_div_cancel_left₀ _ h0

lemma fibreSum_polynomial_growth {g F : Pl K → ℂ}
    (hg : ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖g t‖ ≤ C * ‖c‖ ^ k)
    (hF : ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖F t‖ ≤ C * ‖c‖ ^ k) :
    ∃ (k : ℕ) (M ρ : ℝ), ∀ c : ℂ, ρ ≤ ‖c‖ → ‖fibreSum₄ g F c‖ ≤ M * ‖c‖ ^ k := by
  obtain ⟨k1, C1, ρ1, h1⟩ := hg
  obtain ⟨k2, C2, ρ2, h2⟩ := hF
  refine ⟨k1 + k2, Module.finrank (RatFunc ℂ) K * (max C1 0 * max C2 0), max ρ1 ρ2, fun c hc => ?_⟩
  have hc1 : ρ1 ≤ ‖c‖ := le_of_max_le_left hc
  have hc2 : ρ2 ≤ ‖c‖ := le_of_max_le_right hc
  have e : Module.finrank (RatFunc ℂ) K * (max C1 0 * max C2 0) * ‖c‖ ^ (k1 + k2) =
      Module.finrank (RatFunc ℂ) K * ((max C1 0 * ‖c‖ ^ k1) * (max C2 0 * ‖c‖ ^ k2)) := by ring
  rw [e]
  exact norm_fibreSum_le (mul_nonneg (le_max_right _ _) (by positivity)) (mul_nonneg (le_max_right _ _) (by positivity))
    (fun t ht => (h1 t c hc1 ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun t ht => (h2 t c hc2 ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

lemma solve {n : Type} [Fintype n] [DecidableEq n] (B E : Matrix n n ℂ) (h : E * (B.transpose * B) = 1)
    (f : n → ℂ) : B.mulVec (E.mulVec (B.transpose.mulVec f)) = f := by
  have h1 : (E * B.transpose) * B = 1 := by rw [Matrix.mul_assoc]; exact h
  have h2 : B * (E * B.transpose) = 1 := mul_eq_one_comm.1 h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.one_mulVec]

end FibreSumGrowth
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace RationalEvaluationIdentity
open RationalLocalFactorization RationalPlaceValues FibreSumHolomorphy FibreSumGrowth

def evRat (c : ℂ) (q : RatFunc ℂ) : ℂ := RatFunc.eval (RingHom.id ℂ) c q

lemma ev_eq {c : ℂ} {q : RatFunc ℂ} (h : q ∈ locAt c) : evRat c q = evAt c ⟨q, h⟩ := rfl

lemma ev_mul_one {n : Type} [Fintype n] [DecidableEq n] {c : ℂ} (A B : Matrix n n (RatFunc ℂ)) (hAB : A * B = 1)
    (hA : ∀ i j, A i j ∈ locAt c) (hB : ∀ i j, B i j ∈ locAt c) :
    Matrix.of (fun i j => evRat c (A i j)) * Matrix.of (fun i j => evRat c (B i j)) = 1 := by
  let A' : Matrix n n (locAt c) := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n (locAt c) := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have h1 : A' * B' = 1 := by
    have e : (locAt c).subtype.mapMatrix (A' * B') = (locAt c).subtype.mapMatrix 1 := by
      rw [map_mul, map_one]; exact hAB
    exact Matrix.map_injective (f := (locAt c).subtype) Subtype.val_injective e
  have h2 := congrArg (evAt c).mapMatrix h1
  rw [map_mul, map_one] at h2
  exact h2

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

def trMat (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) :
    Matrix (Fin (Module.finrank (RatFunc ℂ) K)) (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) :=
  Algebra.traceMatrix (RatFunc ℂ) b

lemma trMat_apply (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) (i j) :
    trMat b i j = Algebra.trace (RatFunc ℂ) K (b i * b j) := by
  simp [trMat, Algebra.traceMatrix_apply, Algebra.traceForm_apply]

lemma trMat_inv_mul (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) : (trMat b)⁻¹ * trMat b = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Algebra.discr_not_zero_of_basis (RatFunc ℂ) b))

lemma complexValue_eq_of_apply_eq {t : Pl K} {a : K} {x : ℂ} (h : t.1 a = x) : t.cv a = x := by
  unfold Pl.cv Pl.val; rw [h]; rfl

lemma ident (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) (F : Pl K → ℂ) {c : ℂ}
    (σ : Fin (Module.finrank (RatFunc ℂ) K) → Pl K) (hz : ∀ k, (σ k).z = (c : OnePoint ℂ))
    (hu : ∀ t : Pl K, t.z = (c : OnePoint ℂ) → ∃! k, σ k = t)
    (hv : ∀ i k, (σ k).val (b i) = (((σ k).cv (b i) : ℂ) : OnePoint ℂ))
    (htr : ∀ i j, ∃ h : Algebra.trace (RatFunc ℂ) K (b i * b j) ∈ locAt c,
      evAt c ⟨_, h⟩ = ∑ k, (σ k).cv (b i * b j))
    (hreg : ∀ i j, (trMat b)⁻¹ i j ∈ locAt c) (t : Pl K) (ht : t.z = (c : OnePoint ℂ)) :
    F t = ∑ i, (∑ j, evRat c ((trMat b)⁻¹ i j) * fibreSum₄ (fun s => s.cv (b j)) F c) * t.cv (b i) := by
  let B : Matrix (Fin (Module.finrank (RatFunc ℂ) K)) (Fin (Module.finrank (RatFunc ℂ) K)) ℂ :=
    Matrix.of fun k i => (σ k).cv (b i)
  let E : Matrix (Fin (Module.finrank (RatFunc ℂ) K)) (Fin (Module.finrank (RatFunc ℂ) K)) ℂ :=
    Matrix.of fun i j => evRat c ((trMat b)⁻¹ i j)
  have hT : ∀ i j, trMat b i j ∈ locAt c := fun i j => by rw [trMat_apply]; exact (htr i j).1
  have hBB : Matrix.of (fun i j => evRat c (trMat b i j)) = B.transpose * B := by
    ext i j
    obtain ⟨h, e⟩ := htr i j
    have e2 : evRat c (trMat b i j) = evAt c ⟨_, h⟩ := by rw [ev_eq (hT i j)]; congr 2
    rw [Matrix.of_apply, e2, e, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact complexValue_eq_of_apply_eq (v_mul (σ k) (hv i k) (hv j k))
  have hE : E * (B.transpose * B) = 1 := by rw [← hBB]; exact ev_mul_one _ _ (trMat_inv_mul b) hreg hT
  obtain ⟨k, rfl, -⟩ := hu t ht
  have := congrFun (solve B E hE (fun k => F (σ k))) k
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply, B, E]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fibreSum_eq_sum σ hz hu]

end RationalEvaluationIdentity
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace CoefficientMeromorphy
open RationalLocalFactorization RationalPlaceValues FibreSumHolomorphy FibreSumGrowth RationalEvaluationIdentity

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

lemma good (hCov : StCov K) (hCP : PlaceSpaceProperties.PlacesComputeCharpoly K)
    (b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K) :
    ∃ R : Set ℂ, R.Finite ∧ ∀ c ∉ R, (∀ i j, (trMat b)⁻¹ i j ∈ locAt c) ∧
      (∀ t : Pl K, t.z = (c : OnePoint ℂ) → ∀ i, t.val (b i) = ((t.cv (b i) : ℂ) : OnePoint ℂ)) ∧
      ∀ (F : Pl K → ℂ) (t : Pl K), t.z = (c : OnePoint ℂ) →
        F t = ∑ i, (∑ j, evRat c ((trMat b)⁻¹ i j) * fibreSum₄ (fun s => s.cv (b j)) F c) * t.cv (b i) := by
  obtain ⟨Rc, hcov, -⟩ := hCov
  choose Rf hRf using hCP
  refine ⟨(↑Rc ∪ ⋃ i, ↑(Rf (b i))) ∪ (⋃ i, ⋃ j, ↑(Rf (b i * b j))) ∪ ⋃ i, ⋃ j, {c | (trMat b)⁻¹ i j ∉ locAt c},
    ((Rc.finite_toSet.union (Set.finite_iUnion fun i => (Rf (b i)).finite_toSet)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (Rf (b i * b j)).finite_toSet)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => bad_finite _), fun c hc => ?_⟩
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_setOf_eq, not_not,
    Finset.mem_coe] at hc
  obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
  obtain ⟨U, hU, σ, -, hσz, hσu⟩ := hcov c hc0
  let s := fun k => σ k ⟨c, mem_of_mem_nhds hU⟩
  have hz : ∀ k, (s k).z = (c : OnePoint ℂ) := fun k => hσz k _
  have hu : ∀ t : Pl K, t.z = (c : OnePoint ℂ) → ∃! k, s k = t := fun t ht => hσu t _ ht
  have hinj : Function.Injective s := fun a b h => (hu _ (hz b)).unique h rfl
  have hv : ∀ i k, (s k).val (b i) = (((s k).cv (b i) : ℂ) : OnePoint ℂ) :=
    fun i k => (hRf (b i) c (hc1 i) s hinj hz).1 k
  refine ⟨hc3, fun t ht i => ?_, fun F t ht => ident b F s hz hu hv
    (fun i j => (hRf (b i * b j) c (hc2 i j) s hinj hz).2.2) hc3 t ht⟩
  obtain ⟨k, rfl, -⟩ := hu t ht
  exact hv i k

lemma differentiableAt_fibreSum₂ (hCov : StCov K) : ∃ Rc : Finset ℂ, ∀ (g F : Pl K → ℂ) (W : Set ℂ), IsOpen W → HolOn K W g →
    HolOn K W F → ∀ u ∈ W, u ∉ Rc → DifferentiableAt ℂ (fibreSum₄ g F) u := by
  obtain ⟨Rc, hcov, -⟩ := hCov
  refine ⟨Rc, fun g F W hW hg hF u hu huR => ?_⟩
  obtain ⟨U, hU, σ, h1, h2, h3⟩ := hcov u huR
  exact differentiableAt_fibreSum hW hg hF hu hU σ h1 h2 h3

lemma meromorphicAt_fibre_sum (hCov : StCov K) (a : K) (W : Set ℂ) (R₀ : Finset ℂ) (F : Pl K → ℂ) (hW : IsOpen W)
    (hF : HolOn K (W \ (R₀ : Set ℂ)) F) (hM : ModOn K W F) :
    ∃ B : Finset ℂ, (∀ c ∈ W, c ∉ B → DifferentiableAt ℂ (fibreSum₄ (fun s => s.cv a) F) c) ∧
      ∀ c ∈ W, MeromorphicAt (fibreSum₄ (fun s => s.cv a) F) c := by
  obtain ⟨Rc, hd⟩ := differentiableAt_fibreSum₂ hCov
  obtain ⟨-, -, hel⟩ := hCov
  obtain ⟨-, Ra, hHol, hMod, -⟩ := hel a
  have hW' : IsOpen ((W \ (R₀ : Set ℂ)) \ (Ra : Set ℂ)) :=
    (hW.sdiff R₀.finite_toSet.isClosed).sdiff Ra.finite_toSet.isClosed
  have key : ∀ c ∈ W, c ∉ Rc ∪ R₀ ∪ Ra → DifferentiableAt ℂ (fibreSum₄ (fun s => s.cv a) F) c := by
    intro c hc hcB
    simp only [Finset.mem_union, not_or] at hcB
    exact hd _ _ _ hW' (holOn_mono hHol fun x hx => hx.2) (holOn_mono hF fun x hx => hx.1) c
      ⟨⟨hc, hcB.1.2⟩, hcB.2⟩ hcB.1.1
  refine ⟨Rc ∪ R₀ ∪ Ra, key, fun c hc => meromorphicAt_fibreSum hW hMod hM hc ?_⟩
  filter_upwards [SheetFunctionAlgebra.eventually_nhdsNE_notMem_finite (Rc ∪ R₀ ∪ Ra).finite_toSet c,
    mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hc)] with u hu huW
  exact key u huW hu

theorem local_coefficients_of_covering (hCov : StCov K) (hCP : PlaceSpaceProperties.PlacesComputeCharpoly K) : StCoefL K := by
  intro b W R₀ F hW hF hM
  obtain ⟨R, hRf, hR⟩ := good hCov hCP b
  choose B _ hmero using fun j => meromorphicAt_fibre_sum hCov (b j) W R₀ F hW hF hM
  refine ⟨fun i c => ∑ j, evRat c ((trMat b)⁻¹ i j) * fibreSum₄ (fun s => s.cv (b j)) F c, fun i c hc => ?_,
    hRf.toFinset, fun t c _ hcR ht => (hR c (by simpa using hcR)).2.2 F t ht⟩
  exact MeromorphicAt.fun_sum fun j _ => (RationalFunctionAnalytic.stRatAn.1 _ c).fun_mul (hmero j c hc)

end CoefficientMeromorphy
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace FibreSumCoefficients
open RationalLocalFactorization RationalPlaceValues FibreSumHolomorphy FibreSumGrowth RationalEvaluationIdentity CoefficientMeromorphy

variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

theorem global_coefficients_of_covering (hCov : StCov K) (hCP : PlaceSpaceProperties.PlacesComputeCharpoly K) : StCoefG K := by
  intro R₀ F hF hM hgr
  let b := Module.finBasis (RatFunc ℂ) K
  obtain ⟨R, hRf, hR⟩ := good hCov hCP b
  have hF' : HolOn K (Set.univ \ (R₀ : Set ℂ)) F := holOn_mono hF fun x hx => hx.2
  have hrat : ∀ j, ∃ (q : RatFunc ℂ) (B' : Finset ℂ), ∀ c ∉ B', fibreSum₄ (fun s => s.cv (b j)) F c = evRat c q := by
    intro j
    obtain ⟨B, hd, hm⟩ := meromorphicAt_fibre_sum hCov (b j) Set.univ R₀ F isOpen_univ hF' hM
    obtain ⟨-, -, hel⟩ := hCov
    obtain ⟨-, -, -, -, hgj⟩ := hel (b j)
    obtain ⟨k, M, ρ, hb⟩ := fibreSum_polynomial_growth (g := fun s => s.cv (b j)) hgj hgr
    exact MeromorphicGrowthLiouville.stRatGrowth _ B k M ρ (fun c hc => hd c (Set.mem_univ c) hc) (fun c _ => hm c (Set.mem_univ c)) hb
  choose s Bs hs using hrat
  let q : Fin (Module.finrank (RatFunc ℂ) K) → RatFunc ℂ := fun i => ∑ j, (trMat b)⁻¹ i j * s j
  have hR' : (R ∪ (⋃ j, (Bs j : Set ℂ)) ∪ ⋃ j, {c | s j ∉ locAt c}).Finite :=
    (hRf.union (Set.finite_iUnion fun j => (Bs j).finite_toSet)).union (Set.finite_iUnion fun j => bad_finite _)
  refine ⟨∑ i, q i • b i, hR'.toFinset, fun t c hc ht => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_setOf_eq,
    not_not, Finset.mem_coe] at hc
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  obtain ⟨hreg, hv, hid⟩ := hR c hc0
  let q' : Fin (Module.finrank (RatFunc ℂ) K) → locAt c := fun i => ∑ j, ⟨_, hreg i j⟩ * ⟨_, hc2 j⟩
  have hq : ∀ i, ((q' i : locAt c) : RatFunc ℂ) = q i := fun i => by simp [q', q]
  have hval : t.1 (∑ i, q i • b i) = ((∑ i, evAt c (q' i) * t.cv (b i) : ℂ) : OnePoint ℂ) := by
    refine v_sum t _ _ _ fun i _ => ?_
    rw [Algebra.smul_def, ← hq i]
    exact v_mul t (v_rat t ht (q' i)) (hv t ht i)
  rw [hid F t ht, complexValue_eq_of_apply_eq hval]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [q', map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs j c (hc1 j)]; rfl

theorem stCoefFrom : PlaceSpaceProperties.StCoefFrom K := fun hCov hCP => ⟨local_coefficients_of_covering hCov hCP, global_coefficients_of_covering K hCov hCP⟩

end FibreSumCoefficients
end UniformisedCohomology
end
end
section
open Topology Filter Set CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
def LcOn {X Y : Type} [TopologicalSpace X] (O : Set X) (f : X → Y) : Prop := ∀ x ∈ O, ∀ᶠ y in 𝓝 x, f y = f x
def IsCoc {T M : Type} [TopologicalSpace T] [AddCommGroup M] {ι : Type} (U : ι → Set T) (z : ι → ι → T → M) : Prop :=
  (∀ i, IsOpen (U i)) ∧ (∀ t, ∃ i, t ∈ U i) ∧ (∀ i j, LcOn (U i ∩ U j) (z i j)) ∧
  ∀ i j k t, t ∈ U i → t ∈ U j → t ∈ U k → z i j t + z j k t = z i k t
def CocyclesBecomeCoboundaries {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] (φ : T' → T) (M : Type) [AddCommGroup M] : Prop :=
  ∀ (ι : Type) [Finite ι] (U : ι → Set T) (z : ι → ι → T → M), IsCoc U z →
  ∃ b : ι → T' → M, (∀ i, LcOn (φ ⁻¹' U i) (b i)) ∧ ∀ i j t, φ t ∈ U i → φ t ∈ U j → z i j (φ t) = b i t - b j t
def rootUnity (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
instance PlaceTower₂.tow (L : Type) [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]
    (K : IntermediateField (RatFunc ℂ) L) : IsScalarTower ℂ K L :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) L, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) K]; rfl
section kum
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
def KummerData (d : ℕ) {ι : Type} (U : ι → Set (Pl K)) (z : ι → ι → Pl K → ZMod d) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (O : Ω → Set (Pl K)) (e : Ω → ι → Pl K → ZMod d) (F : Ω → Pl K → ℂ) (G : K)
    (S : Finset ℂ), (∀ a, IsOpen (O a)) ∧ (∀ t, ∃ a, t ∈ O a) ∧ (∀ a i, LcOn (O a ∩ U i) (e a i)) ∧
  (∀ a i j t, t ∈ O a → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t) ∧ G ≠ 0 ∧
  (∀ (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t.val G ≠ OnePoint.infty ∧ t.cv G ≠ 0) ∧
  (∀ a (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t ∈ O a → F a t ^ d = t.cv G) ∧
  (∀ a b i (t : Pl K) (c : ℂ), c ∉ S → t.z = (c : OnePoint ℂ) → t ∈ O a → t ∈ O b → t ∈ U i →
    F a t = rootUnity d ^ (e a i t - e b i t).val * F b t) ∧
  ∀ a t₀, t₀ ∈ O a → ∀ δ : ℝ, 0 < δ → ∃ A : K, ∀ᶠ t in 𝓝 t₀, ∀ c : ℂ, c ∉ S → t.z = (c : OnePoint ℂ) →
    ‖F a t - t.cv A‖ ^ d ≤ δ * ‖t.cv G‖
end kum
def CyclicToTorsionCoefficients : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] (φ : C(T', T)) (n : ℕ),
  n ≠ 0 → (∀ d, d ∣ n → CocyclesBecomeCoboundaries φ (ZMod d)) → ∀ (M : Type) [AddCommGroup M], (∀ m : M, n • m = 0) → CocyclesBecomeCoboundaries φ M
def PlaceH1FiniteLevelReduction (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] : Prop := InverseLimitContinuity Λ → ConstantCoeffHOne Λ → PlacesCompactHausdorff → PlaceRestrictionContinuous → CyclicToTorsionCoefficients →
  (∀ (L : Type) [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L],
    IsAlgClosed L → Algebra.IsAlgebraic (RatFunc ℂ) L → ∀ (K : IntermediateField (RatFunc ℂ) L),
    FiniteDimensional (RatFunc ℂ) K → ∀ d, d ∣ n → CocyclesBecomeCoboundaries (Pl.res : Pl L → Pl K) (ZMod d)) → PlaceSpaceHOneVanishing Λ n
def PlacesOffFiniteSetDense : Prop := (∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K], StOpenZ K) → PlaceRestrictionContinuous → ∀ (L : Type) [Field L] [Algebra ℂ L]
  [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L], Algebra.IsAlgebraic (RatFunc ℂ) L →
  ∀ S : Finset ℂ, Dense {t : Pl L | ∃ c : ℂ, c ∉ S ∧ t.z = (c : OnePoint ℂ)}
def KummerDataGivesCoboundary : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]
  (K : IntermediateField (RatFunc ℂ) L), IsAlgClosed L → (∀ S : Finset ℂ, Dense {t : Pl L | ∃ c : ℂ, c ∉ S ∧ t.z = (c : OnePoint ℂ)}) →
  ∀ d, 0 < d → (∀ (ι : Type) [Finite ι] (U : ι → Set (Pl K)) (z : ι → ι → Pl K → ZMod d), IsCoc U z → KummerData d U z) →
  CocyclesBecomeCoboundaries (Pl.res : Pl L → Pl K) (ZMod d)
def RiemannExistenceKummerData : Prop := ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K], MeromorphicCocycleSection → StCov K → StCoefL K → StCoefG K → StOpenZ K → CHaus (Pl K) →
  ∀ d, 0 < d → ∀ (ι : Type) [Finite ι] (U : ι → Set (Pl K)) (z : ι → ι → Pl K → ZMod d), IsCoc U z → KummerData d U z
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace PlaceValueArithmetic₂
theorem lcOn_mono {X Y : Type} [TopologicalSpace X] {O O' : Set X} {f : X → Y} (h : LcOn O f) (hO : O' ⊆ O) :
    LcOn O' f := fun x hx => h x (hO hx)
variable {K : Type} [Field K] [Algebra ℂ K]
theorem val_alg (t : Pl K) (c : ℂ) : t.val (algebraMap ℂ K c) = c := t.2.alg c
theorem val_zero (t : Pl K) : t.val 0 = ((0 : ℂ) : OnePoint ℂ) := by
  have := t.2.alg 0; rw [map_zero] at this; exact this
theorem val_one (t : Pl K) : t.val 1 = ((1 : ℂ) : OnePoint ℂ) := by
  have := t.2.alg 1; rw [map_one] at this; exact this
theorem val_add (t : Pl K) {a b : K} {x y : ℂ} (ha : t.val a = x) (hb : t.val b = y) :
    t.val (a + b) = ((x + y : ℂ) : OnePoint ℂ) := t.2.add a b x y ha hb
theorem val_mul (t : Pl K) {a b : K} {x y : ℂ} (ha : t.val a = x) (hb : t.val b = y) :
    t.val (a * b) = ((x * y : ℂ) : OnePoint ℂ) := t.2.mul a b x y ha hb
theorem val_inv (t : Pl K) {a : K} (h : a ≠ 0) : t.val a⁻¹ = sphereInv (t.val a) := t.2.inv a h
theorem cv_eq_of_val_eq {t : Pl K} {a : K} {x : ℂ} (h : t.val a = x) : t.cv a = x := by
  simp only [Pl.cv, h]; rfl
theorem val_of_ne {t : Pl K} {a : K} (h : t.val a ≠ OnePoint.infty) : t.val a = ((t.cv a : ℂ) : OnePoint ℂ) := by
  unfold Pl.cv; revert h; generalize t.val a = v; intro h
  cases v using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe x => rfl
theorem val_neg (t : Pl K) {a : K} {x : ℂ} (ha : t.val a = x) : t.val (-a) = ((-x : ℂ) : OnePoint ℂ) := by
  have := val_mul t (val_alg t (-1)) ha
  rwa [← neg_one_mul a, show algebraMap ℂ K (-1) = -1 by simp, show (-1 : ℂ) * x = -x by ring] at *
theorem val_sub (t : Pl K) {a b : K} {x y : ℂ} (ha : t.val a = x) (hb : t.val b = y) :
    t.val (a - b) = ((x - y : ℂ) : OnePoint ℂ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact val_add t ha (val_neg t hb)
theorem val_pow (t : Pl K) {a : K} {x : ℂ} (ha : t.val a = x) (k : ℕ) : t.val (a ^ k) = ((x ^ k : ℂ) : OnePoint ℂ) := by
  induction k with
  | zero => simpa using val_one t
  | succ k ih => rw [pow_succ, pow_succ]; exact val_mul t ih ha
theorem val_sum (t : Pl K) {ι : Type} (s : Finset ι) (a : ι → K) (x : ι → ℂ) (h : ∀ i ∈ s, t.val (a i) = x i) :
    t.val (∑ i ∈ s, a i) = ((∑ i ∈ s, x i : ℂ) : OnePoint ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero t
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact val_add t (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem val_inv' (t : Pl K) {a : K} {x : ℂ} (ha : t.val a = x) (hx : x ≠ 0) : t.val a⁻¹ = ((x⁻¹ : ℂ) : OnePoint ℂ) := by
  have h0 : a ≠ 0 := by rintro rfl; rw [val_zero] at ha; exact hx (OnePoint.coe_injective ha).symm
  rw [val_inv t h0, ha]; simp [sphereInv, hx]
theorem val_zpow (t : Pl K) {a : K} {x : ℂ} (ha : t.val a = x) (hx : x ≠ 0) (k : ℤ) :
    t.val (a ^ k) = ((x ^ k : ℂ) : OnePoint ℂ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using val_pow t ha n
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact val_pow t (val_inv' t ha hx) n
theorem val_inv_infty (t : Pl K) {a : K} (h : a ≠ 0) (ha : t.val a⁻¹ = ((0 : ℂ) : OnePoint ℂ)) :
    t.val a = OnePoint.infty := by
  have := val_inv t (inv_ne_zero h); rw [inv_inv, ha] at this; simpa [sphereInv] using this
theorem continuous_val (a : K) : Continuous fun t : Pl K => t.val a :=
  (continuous_apply a).comp continuous_subtype_val
section ff
variable [Algebra (RatFunc ℂ) K]
theorem continuous_z : Continuous fun t : Pl K => t.z := continuous_val _
theorem val_poly (t : Pl K) {c : ℂ} (hz : t.z = (c : OnePoint ℂ)) (P : Polynomial ℂ) :
    t.val (Polynomial.aeval (zc K) P) = ((P.eval c : ℂ) : OnePoint ℂ) := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.eval_C]; exact val_alg t a
  | add p q hp hq => rw [map_add, Polynomial.eval_add]; exact val_add t hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact val_mul t (val_alg t a) (val_pow t hz _)
end ff
end PlaceValueArithmetic₂
end UniformisedCohomology
end
end
section
open Topology Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace LocalHolomorphyCoordinate
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
def zv (t : Pl K) : ℂ := t.cv (zc K)
theorem zv_eq_of_z_eq {t : Pl K} {c : ℂ} (h : t.z = (c : OnePoint ℂ)) : zv t = c := PlaceValueArithmetic₂.cv_eq_of_val_eq h
open Classical in
def sf (U : Set ℂ) (σ : U → Pl K) (F : Pl K → ℂ) (c : ℂ) : ℂ := if h : c ∈ U then F (σ ⟨c, h⟩) else 0
theorem hol_iff (W : Set ℂ) (F : Pl K → ℂ) : HolOn K W F ↔ ∀ (U : Set ℂ) (σ : U → Pl K), IsOpen U → U ⊆ W →
    Continuous σ → (∀ c, (σ c).z = ((c : ℂ) : OnePoint ℂ)) → DifferentiableOn ℂ (sf U σ F) U := Iff.rfl
theorem ev_sub {U : Set ℂ} {c : ℂ} (hc : c ∈ U) {P : U → Prop} (h : ∀ᶠ x in 𝓝 (⟨c, hc⟩ : U), P x) :
    ∀ᶠ c' in 𝓝 c, ∀ h' : c' ∈ U, P ⟨c', h'⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h] with c' hc' h' using hc' ⟨c', h'⟩ rfl
theorem hol_mono {W W' : Set ℂ} {F : Pl K → ℂ} (h : HolOn K W F) (hW : W' ⊆ W) : HolOn K W' F :=
  fun U σ hU hUW hσ hz => h U σ hU (hUW.trans hW) hσ hz
theorem pullback_section_mul (U : Set ℂ) (σ : U → Pl K) (F G : Pl K → ℂ) : sf U σ (F * G) = sf U σ F * sf U σ G := by
  funext c; by_cases h : c ∈ U <;> simp [sf, h]
theorem sf_map_add (U : Set ℂ) (σ : U → Pl K) (F G : Pl K → ℂ) : sf U σ (F + G) = sf U σ F + sf U σ G := by
  funext c; by_cases h : c ∈ U <;> simp [sf, h]
theorem hol_mul {W : Set ℂ} {F G : Pl K → ℂ} (hF : HolOn K W F) (hG : HolOn K W G) : HolOn K W (F * G) :=
  fun U σ hU hUW hσ hz => by show DifferentiableOn ℂ (sf U σ (F * G)) U; rw [pullback_section_mul]; exact (hF U σ hU hUW hσ hz).mul (hG U σ hU hUW hσ hz)
theorem hol_add {W : Set ℂ} {F G : Pl K → ℂ} (hF : HolOn K W F) (hG : HolOn K W G) : HolOn K W (F + G) :=
  fun U σ hU hUW hσ hz => by show DifferentiableOn ℂ (sf U σ (F + G)) U; rw [sf_map_add]; exact (hF U σ hU hUW hσ hz).add (hG U σ hU hUW hσ hz)
theorem hol_const (W : Set ℂ) (x : ℂ) : HolOn K W fun _ => x := fun U σ hU hUW hσ hz =>
  (differentiableOn_const x).congr fun c hc => by simp [sf, hc]
theorem hol_sum {W : Set ℂ} {ι : Type} (s : Finset ι) (F : ι → Pl K → ℂ) (h : ∀ i ∈ s, HolOn K W (F i)) :
    HolOn K W fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hol_const W 0
  | insert j s hj ih =>
    rw [show (fun t => ∑ i ∈ insert j s, F i t) = F j + fun t => ∑ i ∈ s, F i t from
      funext fun t => Finset.sum_insert hj]
    exact hol_add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem hol_pow {W : Set ℂ} {F : Pl K → ℂ} (hF : HolOn K W F) (k : ℕ) : HolOn K W fun t => F t ^ k := by
  induction k with
  | zero => simpa using hol_const W 1
  | succ k ih =>
    rw [show (fun t => F t ^ (k + 1)) = (fun t => F t ^ k) * F from funext fun t => pow_succ _ _]
    exact hol_mul ih hF
theorem hol_z {W : Set ℂ} {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ W) : HolOn K W fun t => φ (zv t) :=
  fun U σ hU hUW hσ hz => (hφ.mono hUW).congr fun c hc => by simp only [sf, dif_pos hc, zv_eq_of_z_eq (hz ⟨c, hc⟩)]
theorem hol_congr {W W' : Set ℂ} {F F' : Pl K → ℂ} (h : HolOn K W F')
    (he : ∀ (t : Pl K) (c : ℂ), c ∈ W' → t.z = (c : OnePoint ℂ) → F t = F' t) : HolOn K (W ∩ W') F :=
  fun U σ hU hUW hσ hz => (h U σ hU (fun c hc => (hUW hc).1) hσ hz).congr fun c hc => by
    simp only [sf, dif_pos hc]; exact he _ c (hUW hc).2 (hz _)
theorem hol_lc {W : Set ℂ} {F : Pl K → ℂ} (h : LcOn {t : Pl K | ∃ c ∈ W, t.z = (c : OnePoint ℂ)} F) :
    HolOn K W F := fun U σ hU hUW hσ hz c hc => by
  have h1 := ev_sub hc (hσ.continuousAt.eventually (h (σ ⟨c, hc⟩) ⟨c, hUW hc, hz _⟩))
  refine (DifferentiableAt.differentiableWithinAt ?_)
  refine (differentiableAt_const (F (σ ⟨c, hc⟩))).congr_of_eventuallyEq ?_
  filter_upwards [h1, hU.mem_nhds hc] with c' h2 h3
  simp only [sf, dif_pos h3]; exact h2 h3
theorem hol_local {W : Set ℂ} {F : Pl K → ℂ}
    (h : ∀ c ∈ W, ∃ N : Set ℂ, IsOpen N ∧ c ∈ N ∧ HolOn K (W ∩ N) F) : HolOn K W F :=
  fun U σ hU hUW hσ hz c hc => by
  obtain ⟨N, hN, hcN, hN'⟩ := h c (hUW hc)
  let σ' : (U ∩ N : Set ℂ) → Pl K := fun x => σ ⟨x, x.2.1⟩
  have hd := hN' (U ∩ N) σ' (hU.inter hN) (fun x hx => ⟨hUW hx.1, hx.2⟩)
    (hσ.comp (continuous_subtype_val.subtype_mk _)) (fun x => hz _) c ⟨hc, hcN⟩
  refine ((hd.differentiableAt ((hU.inter hN).mem_nhds ⟨hc, hcN⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hU.inter hN).mem_nhds ⟨hc, hcN⟩] with c' h'
  simp [sf, h', h'.1, σ']
end LocalHolomorphyCoordinate
end UniformisedCohomology
end
end
section
open Topology Filter Set Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace LocalPowerBounds
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
theorem modOn_local {F : Pl K → ℂ} (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (h : ∀ c₁ : ℂ, ∃ N ∈ 𝓝 c₁, ∃ M : ℝ, ∀ (t : Pl K) (c : ℂ), c ∈ N → t.z = (c : OnePoint ℂ) →
      ‖Q.eval c * F t‖ ≤ M) : ModOn K univ F := by
  choose N hN M hM using h
  refine ⟨Q, hQ, fun C hC _ => ?_⟩
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover N fun x _ => hN x
  refine ⟨∑ x ∈ s, |M x|, fun t c hc htc => ?_⟩
  have := hs hc; simp only [mem_iUnion] at this
  obtain ⟨x, hx, hcx⟩ := this
  exact (hM x t c hcx htc).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |M x|) (fun _ _ => abs_nonneg _) hx))
theorem poly_bdd (P : Polynomial ℂ) (C : Set ℂ) (hC : IsCompact C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ C, ‖P.eval c‖ ≤ B := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (P.continuous.continuousOn)
  exact ⟨|B|, abs_nonneg _, fun c hc => (hB c hc).trans (le_abs_self _)⟩
theorem modOn_common {n : ℕ} (F : Fin n → Pl K → ℂ) (h : ∀ i, ModOn K univ (F i)) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ c₁ : ℂ, ∃ M : ℝ, ∀ i (t : Pl K) (c : ℂ), c ∈ closedBall c₁ 1 →
      t.z = (c : OnePoint ℂ) → ‖Q.eval c * F i t‖ ≤ M := by
  classical
  choose Q hQ hQb using h
  refine ⟨∏ i, Q i, Finset.prod_ne_zero_iff.2 fun i _ => hQ i, fun c₁ => ?_⟩
  have hK := isCompact_closedBall c₁ 1
  choose M hM using fun i => hQb i _ hK (subset_univ _)
  choose B hB0 hB using fun i => poly_bdd (∏ j ∈ Finset.univ.erase i, Q j) _ hK
  refine ⟨∑ i, B i * |M i|, fun i t c hc htc => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Polynomial.eval_mul, mul_comm (Polynomial.eval c (Q i)), mul_assoc,
    norm_mul]
  calc ‖(∏ j ∈ Finset.univ.erase i, Q j).eval c‖ * ‖(Q i).eval c * F i t‖ ≤ B i * |M i| :=
        mul_le_mul (hB i c hc) ((hM i t c hc htc).trans (le_abs_self _)) (norm_nonneg _) (hB0 i)
    _ ≤ _ := Finset.single_le_sum (f := fun i => B i * |M i|) (fun j _ => mul_nonneg (hB0 j) (abs_nonneg _))
        (Finset.mem_univ i)
theorem growth_common {n : ℕ} (F : Fin n → Pl K → ℂ)
    (h : ∀ i, ∃ (k : ℕ) (C ρ : ℝ), ∀ (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) → ‖F i t‖ ≤ C * ‖c‖ ^ k) :
    ∃ (k : ℕ) (C ρ : ℝ), 1 ≤ ρ ∧ 0 ≤ C ∧ ∀ i (t : Pl K) (c : ℂ), ρ ≤ ‖c‖ → t.z = (c : OnePoint ℂ) →
      ‖F i t‖ ≤ C * ‖c‖ ^ k := by
  classical
  choose k C ρ hb using h
  have hs : 0 ≤ ∑ i, |ρ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨∑ i, k i, ∑ i, |C i|, 1 + ∑ i, |ρ i|, by linarith, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i t c hc htc => ?_⟩
  have hρi : ρ i ≤ ‖c‖ := by
    have := Finset.single_le_sum (f := fun i => |ρ i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (ρ i)]
  have h1 : 1 ≤ ‖c‖ := by linarith
  refine (hb i t c hρi htc).trans ?_
  calc C i * ‖c‖ ^ k i ≤ |C i| * ‖c‖ ^ (∑ i, k i) :=
        mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)) (by positivity)
theorem mero_bdd {φ : ℂ → ℂ} {c₁ : ℂ} (h : MeromorphicAt φ c₁) :
    ∃ n : ℕ, ∃ B : ℝ, ∀ᶠ c in 𝓝 c₁, ‖(c - c₁) ^ n * φ c‖ ≤ B := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ‖(c₁ - c₁) ^ n • φ c₁‖ + 1, ?_⟩
  have := hn.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖(c₁ - c₁) ^ n • φ c₁‖))
  filter_upwards [this] with c hc; rw [← smul_eq_mul]; exact hc.le
theorem pow_mono_near {c₁ c : ℂ} (hc : ‖c - c₁‖ ≤ 1) {n m : ℕ} (h : n ≤ m) (x : ℂ) :
    ‖(c - c₁) ^ m * x‖ ≤ ‖(c - c₁) ^ n * x‖ := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hc h) (norm_nonneg _)
theorem poly_low {Q : Polynomial ℂ} (hQ : Q ≠ 0) (c₀ : ℂ) :
    ∃ (k : ℕ) (κ : ℝ), 0 < κ ∧ ∀ᶠ c in 𝓝 c₀, κ * ‖c - c₀‖ ^ k ≤ ‖Q.eval c‖ := by
  obtain ⟨Q₁, hQ₁, hQ₁0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ c₀
  have h0 : Q₁.eval c₀ ≠ 0 := fun h => hQ₁0 (Polynomial.dvd_iff_isRoot.2 h)
  refine ⟨Q.rootMultiplicity c₀, ‖Q₁.eval c₀‖ / 2, by positivity, ?_⟩
  have := Q₁.continuous.continuousAt (x := c₀) |>.norm.eventually
    (lt_mem_nhds (half_lt_self (norm_pos_iff.2 h0)))
  filter_upwards [this] with c hc
  conv_rhs => rw [hQ₁]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left hc.le (by positivity)
end LocalPowerBounds
end UniformisedCohomology
end
end
section
open Topology Filter Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCohomology
namespace RootOfUnityTransitionFunction
theorem rootUnity_isPrimitiveRoot {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (rootUnity d) d := by
  unfold rootUnity; exact Complex.isPrimitiveRoot_exp d hd.ne'
theorem rootUnity_pow_eq_one {d : ℕ} (hd : 0 < d) : rootUnity d ^ d = 1 := (rootUnity_isPrimitiveRoot hd).pow_eq_one
theorem norm_rootUnity {d : ℕ} (hd : 0 < d) : ‖rootUnity d‖ = 1 := (rootUnity_isPrimitiveRoot hd).norm'_eq_one hd.ne'
theorem rootUnity_ne_zero {d : ℕ} (hd : 0 < d) : rootUnity d ≠ 0 := by
  intro h; have := norm_rootUnity hd; rw [h, norm_zero] at this; exact zero_ne_one this
theorem rootUnity_pow_mod {d : ℕ} (hd : 0 < d) (m : ℕ) : rootUnity d ^ (m % d) = rootUnity d ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m d, pow_add, pow_mul, rootUnity_pow_eq_one hd, one_pow, mul_one]
theorem rootUnity_pow_val_add {d : ℕ} (hd : 0 < d) (x y : ZMod d) : rootUnity d ^ (x + y).val = rootUnity d ^ x.val * rootUnity d ^ y.val := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_add, rootUnity_pow_mod hd, pow_add]
theorem rootUnity_pow_val_inj {d : ℕ} (hd : 0 < d) {x y : ZMod d} (h : rootUnity d ^ x.val = rootUnity d ^ y.val) : x = y := by
  haveI : NeZero d := ⟨hd.ne'⟩
  exact ZMod.val_injective d ((rootUnity_isPrimitiveRoot hd).pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)
theorem norm_rootUnity_pow {d : ℕ} (hd : 0 < d) (m : ℕ) : ‖rootUnity d ^ m‖ = 1 := by rw [norm_pow, norm_rootUnity hd, one_pow]
theorem rootUnity_pow_pow_eq_one {d : ℕ} (hd : 0 < d) (m : ℕ) : (rootUnity d ^ m) ^ d = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, rootUnity_pow_eq_one hd, one_pow]
section phi
variable {X ι Ω : Type} [TopologicalSpace X] {d : ℕ} (U : ι → Set X) (hU : ∀ t, ∃ i, t ∈ U i)
  (O : Ω → Set X) (e : Ω → ι → X → ZMod d)
def ix (t : X) : ι := (hU t).choose
theorem mem_cover_ix (t : X) : t ∈ U (ix U hU t) := (hU t).choose_spec
def Phi (a b : Ω) (t : X) : ℂ := rootUnity d ^ (e a (ix U hU t) t - e b (ix U hU t) t).val
variable {U O e}
theorem diff_indep {z : ι → ι → X → ZMod d}
    (he : ∀ a i j t, t ∈ O a → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
    {a b : Ω} {i j : ι} {t : X} (ha : t ∈ O a) (hb : t ∈ O b) (hi : t ∈ U i) (hj : t ∈ U j) :
    e a i t - e b i t = e a j t - e b j t := by
  have h1 := he a i j t ha hi hj; have h2 := he b i j t hb hi hj
  rw [h1] at h2; linear_combination h2
theorem phi_eq {z : ι → ι → X → ZMod d}
    (he : ∀ a i j t, t ∈ O a → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
    {a b : Ω} {i : ι} {t : X} (ha : t ∈ O a) (hb : t ∈ O b) (hi : t ∈ U i) :
    Phi U hU e a b t = rootUnity d ^ (e a i t - e b i t).val := by
  unfold Phi; rw [diff_indep he ha hb (mem_cover_ix U hU t) hi]
theorem phi_mul (hd : 0 < d) (a b c : Ω) (t : X) :
    Phi U hU e a b t * Phi U hU e b c t = Phi U hU e a c t := by
  unfold Phi; rw [← rootUnity_pow_val_add hd]; congr 2; ring
theorem phi_norm (hd : 0 < d) (a b : Ω) (t : X) : ‖Phi U hU e a b t‖ = 1 := norm_rootUnity_pow hd _
theorem phi_pow (hd : 0 < d) (a b : Ω) (t : X) : Phi U hU e a b t ^ d = 1 := rootUnity_pow_pow_eq_one hd _
theorem phi_self (a : Ω) (t : X) : Phi U hU e a a t = 1 := by simp [Phi]
theorem phi_lc {z : ι → ι → X → ZMod d}
    (he : ∀ a i j t, t ∈ O a → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
    (hO : ∀ a, IsOpen (O a)) (hUo : ∀ i, IsOpen (U i)) (hl : ∀ a i, LcOn (O a ∩ U i) (e a i)) (a b : Ω) :
    LcOn (O a ∩ O b) (Phi U hU e a b) := by
  intro t ⟨ha, hb⟩
  have hi := mem_cover_ix U hU t
  filter_upwards [hl a _ t ⟨ha, hi⟩, hl b _ t ⟨hb, hi⟩, (hO a).mem_nhds ha, (hO b).mem_nhds hb,
    (hUo _).mem_nhds hi] with t' h1 h2 h3 h4 h5
  rw [phi_eq hU he h3 h4 h5, phi_eq hU he ha hb hi, h1, h2]
end phi
end RootOfUnityTransitionFunction
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
def CocycleTrivialNearFibres : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
  [T2Space Y] (q : X → Y), Continuous q → (∀ y, (q ⁻¹' {y}).Finite) → ∀ (ι : Type) [Finite ι] (M : Type)
  [AddCommGroup M] (U : ι → Set X) (z : ι → ι → X → M), IsCoc U z → ∀ y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
  ∃ e : ι → X → M, (∀ i, LcOn (q ⁻¹' B ∩ U i) (e i)) ∧ ∀ i j x, q x ∈ B → x ∈ U i → x ∈ U j → z i j x = e i x - e j x
def MeromorphicFiniteSingularities : Prop := ∀ (f : ℂ → ℂ) (W C : Set ℂ), IsOpen W → IsCompact C → C ⊆ W → MeromorphicOn f W →
  {c ∈ C | ¬ AnalyticAt ℂ f c}.Finite
def LaurentTruncationFinite : Prop := ∀ (φ : ℂ → ℂ) (c₀ : ℂ), MeromorphicAt φ c₀ → ∀ m : ℕ, ∃ (n : ℕ) (P : Polynomial ℂ) (C : ℝ),
  ∀ᶠ c in 𝓝[≠] c₀, ‖(c - c₀) ^ n * φ c - P.eval c‖ ≤ C * ‖c - c₀‖ ^ (n + m)
def LaurentTruncationInfinity : Prop := ∀ (φ : ℂ → ℂ) (ρ : ℝ), (∀ c : ℂ, ρ < ‖c‖ → AnalyticAt ℂ φ c) →
  (∃ (k : ℕ) (C ρ' : ℝ), ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖φ c‖ ≤ C * ‖c‖ ^ k) → ∀ m : ℕ,
  ∃ (n : ℕ) (P : Polynomial ℂ) (C ρ'' : ℝ), ∀ c : ℂ, ρ'' ≤ ‖c‖ → ‖c ^ n * φ c - P.eval c‖ * ‖c‖ ^ m ≤ C * ‖c‖ ^ n
def BasisIndependentOnFibres : Prop := ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K], CHaus (Pl K) → StCov K → StCoefL K →
  ∀ b : Module.Basis (Fin (Module.finrank (RatFunc ℂ) K)) (RatFunc ℂ) K, ∃ R : Finset ℂ, ∀ c₁ : ℂ, c₁ ∉ R →
  ∃ V ∈ 𝓝 c₁, ∃ E : Finset ℂ, ∀ c ∈ V, c ∉ E → ∀ x : Fin (Module.finrank (RatFunc ℂ) K) → ℂ,
    (∀ t : Pl K, t.z = (c : OnePoint ℂ) → ∑ i, x i * t.cv (b i) = 0) → x = 0
end UniformisedCohomology
end
end
section
open Topology Filter Set
namespace UniformisedCohomology
theorem meromorphicFiniteSingularities_holds : MeromorphicFiniteSingularities := by
  intro f W C _ hC hCW hf
  refine hC.induction_on (p := fun s => {c ∈ s | ¬ AnalyticAt ℂ f c}.Finite) (by simp) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.subset (fun c hc => ⟨hst hc.1, hc.2⟩)
  · intro s t hs ht
    exact (hs.union ht).subset
      (fun c hc => hc.1.elim (fun h => Or.inl ⟨h, hc.2⟩) (fun h => Or.inr ⟨h, hc.2⟩))
  · intro x hx
    have h := (hf x (hCW hx)).eventually_analyticAt
    refine ⟨{y | y ≠ x → AnalyticAt ℂ f y},
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h), ?_⟩
    refine (finite_singleton x).subset ?_
    rintro c ⟨hc1, hc2⟩
    by_contra hne
    exact hc2 (hc1 hne)
end UniformisedCohomology
end
