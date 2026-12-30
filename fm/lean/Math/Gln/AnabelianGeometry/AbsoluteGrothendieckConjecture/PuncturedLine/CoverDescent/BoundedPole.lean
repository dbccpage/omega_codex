import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.IntegralElements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial
noncomputable section
variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K[X] L]

def dnI : K →+* L := (algebraMap K[X] L).comp C
def lineCoordinate₂ : L := algebraMap K[X] L X
def invCoordinateEval : K[X] →+* L := eval₂RingHom (dnI K L) (lineCoordinate₂ K L)⁻¹
def boundedPoleFunctions₂ (N : ℕ) : Set (integralClosure K[X] L) := {z | (invCoordinateEval K L).IsIntegralElem ((z : L) * (lineCoordinate₂ K L)⁻¹ ^ N)}
def pointsOverFibre (a : K) : Set (integralClosure K[X] L →+* K) := {φ | ∀ q : K[X], φ (algebraMap K[X] _ q) = q.eval a}

theorem dn_ev : eval₂RingHom (dnI K L) (lineCoordinate₂ K L) = algebraMap K[X] L := by
  apply Polynomial.ringHom_ext <;> simp [dnI, lineCoordinate₂]

theorem eval2_lineCoordinate_eq_algebraMap (q : K[X]) : eval₂ (dnI K L) (lineCoordinate₂ K L) q = algebraMap K[X] L q := RingHom.congr_fun (dn_ev K L) q

theorem sub_C_mul_mem_boundedPoleFunctions (N : ℕ) (a : integralClosure K[X] L) (ha : a ∈ boundedPoleFunctions₂ K L N) (b : integralClosure K[X] L)
    (hb : b ∈ boundedPoleFunctions₂ K L N) (c : K) : a - algebraMap K[X] _ (C c) * b ∈ boundedPoleFunctions₂ K L N := by
  have h := RingHom.IsIntegralElem.sub _ ha ((RingHom.isIntegralElem_map (invCoordinateEval K L) (x := C c)).mul _ hb)
  have h1 : invCoordinateEval K L (C c) = algebraMap K[X] L (C c) := by simp [invCoordinateEval, dnI]
  rw [h1, ← mul_assoc, ← sub_mul] at h
  exact h

theorem boundedPoleFunctions_mono (N M : ℕ) (h : N ≤ M) (a : integralClosure K[X] L) (ha : a ∈ boundedPoleFunctions₂ K L N) : a ∈ boundedPoleFunctions₂ K L M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h := RingHom.IsIntegralElem.mul _ ha (RingHom.isIntegralElem_map (invCoordinateEval K L) (x := X ^ d))
  have h1 : invCoordinateEval K L (X ^ d) = (lineCoordinate₂ K L)⁻¹ ^ d := by simp [invCoordinateEval]
  rw [h1, mul_assoc, ← pow_add] at h
  exact h

variable {K L}
theorem isIntegral_semilinear_map (S : L →+* L) (σ : K →+* K) (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map σ))
    (z : L) (hz : IsIntegral K[X] z) : IsIntegral K[X] (S z) :=
  dn_tr (algebraMap K[X] L) S (mapRingHom σ) h z hz

theorem isIntegralElem_invCoordinateEval_semilinear_map (S : L →+* L) (σ : K →+* K) (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map σ))
    (z : L) (N : ℕ) (hz : (invCoordinateEval K L).IsIntegralElem (z * (lineCoordinate₂ K L)⁻¹ ^ N)) :
    (invCoordinateEval K L).IsIntegralElem (S z * (lineCoordinate₂ K L)⁻¹ ^ N) := by
  have ht : S (lineCoordinate₂ K L) = lineCoordinate₂ K L := by rw [lineCoordinate₂, h, map_X]
  have h1 : S.comp (invCoordinateEval K L) = (invCoordinateEval K L).comp (mapRingHom σ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [invCoordinateEval, dnI] using h (C a)
    · simp [invCoordinateEval, ht]
  have := dn_tr (invCoordinateEval K L) S (mapRingHom σ) (RingHom.congr_fun h1) _ hz
  rwa [map_mul, map_pow, map_inv₀, ht] at this

variable (K L) [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L]
theorem dn_inj : Function.Injective (algebraMap K[X] L) := by
  rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) L]
  exact (algebraMap (RatFunc K) L).injective.comp (IsFractionRing.injective K[X] (RatFunc K))

theorem dn_T0 : lineCoordinate₂ K L ≠ 0 := (map_ne_zero_iff _ (dn_inj K L)).2 X_ne_zero

theorem invCoordinateEval_injective : Function.Injective (invCoordinateEval K L) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h := dn_refl (dnI K L) (lineCoordinate₂ K L)⁻¹ (inv_ne_zero (dn_T0 K L)) q _ le_rfl
  rw [inv_inv, dn_ev, show eval₂ (dnI K L) (lineCoordinate₂ K L)⁻¹ q = 0 from hq, zero_mul] at h
  exact reflect_eq_zero_iff.1 ((map_eq_zero_iff _ (dn_inj K L)).1 h.symm)

variable [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L]
theorem pointsOverFibre_finite (a : K) : (pointsOverFibre K L a).Finite := by
  have h1 : Module.Finite K[X] (integralClosure K[X] L) := IsIntegralClosure.finite K[X] (RatFunc K) L _
  have h0 : FaithfulSMul K[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2 (dn_inj K L)
  have h2 : Module.Free K[X] (integralClosure K[X] L) := IsIntegralClosure.module_free K[X] (RatFunc K) L _
  let A : Algebra K[X] K := (evalRingHom a).toAlgebra
  have h3 : Finite (integralClosure K[X] L →ₐ[K[X]] K) := inferInstance
  refine (Set.finite_range fun φ : integralClosure K[X] L →ₐ[K[X]] K => φ.toRingHom).subset fun φ hφ => ?_
  exact ⟨⟨φ, hφ⟩, rfl⟩

variable {K L}
theorem dn_gal (g : L ≃ₐ[RatFunc K] L) (q : K[X]) : g (algebraMap K[X] L q) = algebraMap K[X] L q := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L, AlgEquiv.commutes]

theorem dn_pol (z : L) (hz : IsIntegral K[X] z) (h : ∀ g : L ≃ₐ[RatFunc K] L, g z = z) :
    ∃ q : K[X], algebraMap K[X] L q = z := by
  obtain ⟨f, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed z).2 h
  obtain ⟨q, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := K[X]) (K := RatFunc K)
    ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (RatFunc K) L).injective).1 hz)
  exact ⟨q, IsScalarTower.algebraMap_apply _ _ _ _⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
