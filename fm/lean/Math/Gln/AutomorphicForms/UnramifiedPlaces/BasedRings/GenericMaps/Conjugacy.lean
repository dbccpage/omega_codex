import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.GenericMaps.SubexponentialRay
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.G
open Finset Filter Polynomial ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ} {B : Br}
abbrev GenericField₂ (n : ℕ) := AlgebraicClosure (FractionRing (WeightLaurentPolynomials n))
instance : FaithfulSMul (WeightLaurentPolynomials n) (GenericField₂ n) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
  rw [IsScalarTower.algebraMap_eq _ (FractionRing (WeightLaurentPolynomials n))]; exact (algebraMap (FractionRing (WeightLaurentPolynomials n)) (GenericField₂ n)).injective.comp (IsFractionRing.injective (WeightLaurentPolynomials n) _))
instance : Algebra.IsAlgebraic (WeightLaurentPolynomials n) (GenericField₂ n) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (WeightLaurentPolynomials n))).2 inferInstance
section
variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [IsAlgClosed L] {R : Subring A} (al : Algebra.IsAlgebraic R A)
include al
theorem lift (φ : R →+* L) (h : Function.Injective φ) : ∃ σ : A →+* L, Function.Injective σ ∧ ∀ r : R, σ r = φ r := by
  let := φ.toAlgebra
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  let σ := IsAlgClosed.lift (R := R) (S := A) (M := L)
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower R A L := .of_algHom σ
  exact ⟨σ.toRingHom, Algebra.IsAlgebraic.injective_tower_top A h, σ.commutes⟩
theorem fix [CharZero A] [Algebra A L] [FaithfulSMul A L] [Algebra.IsAlgebraic A L] (f : A)
    (h : ∀ σ : A →+* L, Function.Injective σ → (∀ r ∈ R, σ r = algebraMap _ _ r) → σ f = algebraMap _ _ f) : ∃ r ∈ R, ∃ r' ∈ R, r ≠ 0 ∧ r * f = r' := by
  have ai := FaithfulSMul.algebraMap_injective A L
  let F := FractionRing R
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).2 (ai.comp Subtype.val_injective)
  let := FractionRing.liftAlgebra R L
  have : Algebra.IsAlgebraic R L := .trans R A _
  have : Algebra.IsAlgebraic F L := .extendScalars (IsFractionRing.injective R F)
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  have : IsAlgClosure F L := ⟨inferInstance, inferInstance⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (algebraMap _ L f)).2 fun γ =>
    h (γ.toRingEquiv.toRingHom.comp (algebraMap _ _)) (γ.injective.comp ai) fun r m => (γ.restrictScalars R).commutes ⟨r, m⟩
  obtain ⟨r', r, b0, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have r0 : r.1 ≠ 0 := fun z => nonZeroDivisors.ne_zero b0 (Subtype.ext z)
  refine ⟨r, r.2, r', r'.2, r0, ai ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hx
  rw [map_mul, ← hx]
  exact mul_div_cancel₀ _ ((map_ne_zero_iff _ ai).2 r0)
end
variable (D : BasedRingDeepChamberStatement) (T : BasedRingLatticeTheorem₂) (P : BasedRingPsiStatement) (S : BasedRingSubStatement)
include D T P S
theorem emb {Φ Φ' : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) (g' : B.IsGenericMap₂ Φ') (σ : WeightLaurentPolynomials n →+* GenericField₂ n) (inj : Function.Injective σ) (e : ∀ r, σ (Φ r) = algebraMap _ _ (Φ' r)) :
    ∃ w : CoordinatePermutations n, ∀ f, σ f = algebraMap _ _ ((gl n).act w f) := by
  suffices kt : ∀ i, ∃ M ≠ 0, ∃ a : WeightLattice n, σ (tm (Pi.single i 1)) ^ M = algebraMap _ _ (tm a) by
    obtain ⟨w, hw⟩ := K.perm _ kt (by rw [← map_sum, ← map_sum, ← esymm_one_eq_sum_monomial, ← g.1, e, g.1, g'.1])
    refine ⟨w.symm, fun f => ?_⟩
    rw [K.eq_sum f]; simp only [map_sum, map_mul, map_intCast]
    refine sum_congr rfl fun a _ => congrArg _ ((K.map_tm_eq_prod_zpow σ a).trans (Eq.trans (prod_congr rfl fun i _ => ?_) (K.map_tm_eq_prod_zpow ((algebraMap _ (GenericField₂ n)).comp ((gl n).act w.symm)) a).symm))
    rw [RingHom.comp_apply, act_e, ← hw, Equiv.apply_symm_apply]
  intro i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let w : CoordinatePermutations (n + 1) := Equiv.swap 0 i
    have ww : ∀ f, (gl (n + 1)).act w ((gl (n + 1)).act w f) = f := fun f => by
      rw [K.eq_sum f]; simp [permutation_act_monomial, w, Function.comp_def]
    obtain ⟨u, ⟨c, c0, Q, oc⟩, sb⟩ := ray D T P S (generic_act_comp g w)
    refine K.exists_pow_eq_monomial_of_subexponential ((K.isUnit_monomial _).map σ).ne_zero (c := σ ((gl _).act w c)) (fun z => c0 ?_) (fun m => Φ' (B.b (u m))) Q.support (fun k => σ ((gl _).act w (Q.coeff k))) (fun m => ?_) fun ε un r r1 => ?_
    · rw [← ww c, inj (z.trans (map_zero σ).symm), map_zero]
    · have := congrArg (fun f => σ ((gl _).act w f)) (oc m)
      simpa only [ap, Polynomial.sum, map_sum, map_mul, map_pow, act_e, RingHom.comp_apply, ww, e, w, Equiv.swap_apply_left] using this
    · refine (sb r r1).imp fun C h m => (ev_le ε _ (g'.2.2.1 _) fun a _ => (un a).le).trans ?_
      rw [mul_one, mass_map_eq_d_of_Gn g']; exact h m
theorem gg1 {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) : (∀ Φ', B.IsGenericMap₂ Φ' → ∃ w : CoordinatePermutations n, ∀ r, Φ' r = (gl n).act w (Φ r)) ∧
    ∀ f, (∀ w : CoordinatePermutations n, (∀ r, (gl n).act w (Φ r) = Φ r) → (gl n).act w f = f) → ∃ r r', Φ r ≠ 0 ∧ Φ r * f = Φ r' := by
  have ai := FaithfulSMul.algebraMap_injective (WeightLaurentPolynomials n) (GenericField₂ n)
  obtain ⟨⟨v, hv⟩, k⟩ := generic_algebraicIndependent_and_ker_le D T P g
  let R := Φ.range
  have al : Algebra.IsAlgebraic R (WeightLaurentPolynomials n) := ⟨fun y => by
    obtain ⟨F, F0, hF⟩ := rel (fun _ => id) hv y
    exact ⟨F.map Φ.rangeRestrict, fun z => F0 (by rw [← Polynomial.map_zero R.subtype, ← z, Polynomial.map_map]; rfl), by rw [aeval_def, eval₂_map]; exact hF⟩⟩
  refine ⟨fun Φ' g' => ?_, fun f hf => ?_⟩
  · let φ : R →+* GenericField₂ n := Φ.rangeRestrict.liftOfSurjective Φ.rangeRestrict_surjective ⟨(algebraMap _ _).comp Φ', fun r z => by
      rw [RingHom.mem_ker, RingHom.comp_apply, k Φ' g' r (congrArg Subtype.val z), map_zero]⟩
    have e : ∀ r, φ (Φ.rangeRestrict r) = algebraMap _ _ (Φ' r) := fun r => RingHom.liftOfSurjective_comp_apply _ _ _ _
    have fi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun s z => by
      obtain ⟨r, rfl⟩ := Φ.rangeRestrict_surjective s
      exact Subtype.ext ((generic_algebraicIndependent_and_ker_le D T P g').2 Φ g r (ai ((e r).symm.trans (z.trans (map_zero _).symm))))
    obtain ⟨σ, si, hσ⟩ := lift al φ fi
    exact (emb D T P S g g' σ si fun r => (hσ (Φ.rangeRestrict r)).trans (e r)).imp fun w h r => ai (by rw [← h, ← e]; exact (hσ _).symm)
  · obtain ⟨_, ⟨r, rfl⟩, _, ⟨r', rfl⟩, h⟩ := fix (L := GenericField₂ n) al f fun σ si c => by
      obtain ⟨w, h⟩ := emb D T P S g g σ si fun r => c _ ⟨r, rfl⟩
      exact (h f).trans (by rw [hf w fun r => ai ((h _).symm.trans (c _ ⟨r, rfl⟩))])
    exact ⟨r, r', h⟩
theorem _root_.UnramifiedPlaces.BasedRingRigidity.gg : GG := fun _ _ _ g => ⟨(gg1 D T P S g).1, fun k => (gg1 D T P S g).2 _ fun w _ => act_es_eq_self w k⟩
end UnramifiedPlaces.BasedRingRigidity.G
