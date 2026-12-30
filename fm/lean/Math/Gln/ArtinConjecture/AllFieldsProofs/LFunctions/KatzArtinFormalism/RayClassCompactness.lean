import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors
namespace ArtinAllFieldsLemmas.RayClassCompactness
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K]

theorem v_ne_zero (v : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) : Valued.v (y.val v) ≠ 0 :=
  ((y.isUnit.map (ArtinSoluble.Z.K.Ad.ev v)).map Valued.v).ne_zero

def ord (v : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) : ℤ := -WithZero.log (Valued.v (y.val v))

theorem finite_ord (y : (FiniteAdeles₆ K)ˣ) : {v : FinitePlaceType K | ord v y ≠ 0}.Finite := by
  refine (eventually_cofinite.mp (y.val.2.and (y⁻¹).val.2)).subset fun v hv h => hv ?_
  have e : y.val v * (y⁻¹).val v = 1 := (map_mul (ArtinSoluble.Z.K.Ad.ev v) y.val (y⁻¹).val).symm.trans (by simp)
  have e' := congrArg Valued.v e
  rw [map_mul, map_one] at e'
  have : Valued.v (y.val v) = 1 := le_antisymm h.1 (le_of_eq_of_le e'.symm (mul_le_of_le_one_right' h.2))
  simp [ord, this]

def ideal (y : (FiniteAdeles₆ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : FinitePlaceType K, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ord v y

theorem ideal_ne_zero (y : (FiniteAdeles₆ K)ˣ) : ideal y ≠ 0 := by
  unfold ideal
  refine finprod_induction (fun I => I ≠ 0) one_ne_zero (fun a b ha hb => mul_ne_zero ha hb) fun v => ?_
  exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

theorem count_ideal (v : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) : FractionalIdeal.count K v (ideal y) = ord v y :=
  FractionalIdeal.count_finprod K v _ (eventually_cofinite.mpr (finite_ord y))

def content (y : (FiniteAdeles₆ K)ˣ) : ClassGroup (𝓞 K) := ClassGroup.mk K (Units.mk0 (ideal y) (ideal_ne_zero y))

theorem count_int (v : FinitePlaceType K) {r : 𝓞 K} (hr : r ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K r)) =
      -WithZero.log (v.valuation K (algebraMap (𝓞 K) K r)) := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K v (by simpa using hr),
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hr, WithZero.log_exp, neg_neg]

theorem count_principal (v : FinitePlaceType K) {x : K} (hx : x ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) = -WithZero.log (v.valuation K x) := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have d0 : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero hd
  have d1 : algebraMap (𝓞 K) K d ≠ 0 := by simpa using d0
  have n0 : n ≠ 0 := by rintro rfl; simp at hx
  have n1 : algebraMap (𝓞 K) K n ≠ 0 := by simpa using n0
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.spanSingleton_inv,
    FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr n1) (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr d1)),
    FractionalIdeal.count_inv, count_int v n0, count_int v d0, map_mul, map_inv₀,
    WithZero.log_mul (by simpa using n1) (inv_ne_zero (by simpa using d1)), WithZero.log_inv]
  omega

theorem exists_principal {y r : (FiniteAdeles₆ K)ˣ} (h : content r = content y) :
    ∃ x : Kˣ, ∀ v : FinitePlaceType K, Valued.v (y.val v) = v.valuation K (x : K) * Valued.v (r.val v) := by
  set I := Units.mk0 (ideal y) (ideal_ne_zero y)
  set J := Units.mk0 (ideal r) (ideal_ne_zero r)
  have h1 : ClassGroup.mk K (I * J⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]; exact h.symm
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 h1)
  have e : ideal y = FractionalIdeal.spanSingleton (𝓞 K)⁰ x * ideal r := by
    rw [← hx, Units.val_mul, mul_assoc]
    simp [I, J, ideal_ne_zero r]
  have x0 : x ≠ 0 := by rintro rfl; exact ideal_ne_zero y (by simpa using e)
  refine ⟨Units.mk0 x x0, fun v => ?_⟩
  have c := congrArg (FractionalIdeal.count K v) e
  rw [FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x0) (ideal_ne_zero r), count_ideal, count_ideal,
    count_principal v x0, ord, ord] at c
  have a : v.valuation K x ≠ 0 := by simpa using x0
  have b : Valued.v (y.val v) = v.valuation K x * Valued.v (r.val v) := by
    rw [← WithZero.exp_log (v_ne_zero v y), ← WithZero.exp_log (mul_ne_zero a (v_ne_zero v r)),
      WithZero.log_mul a (v_ne_zero v r)]
    congr 1
    omega
  exact b

theorem cls_principal (S : Set (FinitePlaceType K)) (x : Kˣ) : cls K S (x.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨x, rfl⟩))

theorem compactSpace_gal (S : Set (FinitePlaceType K)) : CompactSpace (Gal K S) := by
  let rep : ClassGroup (𝓞 K) → (FiniteAdeles₆ K)ˣ := Function.invFun (content (K := K))
  let U : Set (FiniteAdeles₆ K)ˣ := ((ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toSubmonoid.units : Set (FiniteAdeles₆ K)ˣ)
  have hU : IsCompact U := Submonoid.units_isCompact ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  refine ⟨(isCompact_iUnion fun c : ClassGroup (𝓞 K) =>
    (hU.image (continuous_const_mul (rep c))).image (f := cls K S) continuous_quot_mk).of_isClosed_subset
      isClosed_univ fun g _ => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x, hx⟩ := exists_principal (r := rep (content y)) (Function.invFun_eq ⟨y, rfl⟩)
  set X := x.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom with hX
  have hu : ∀ v, ArtinSoluble.Z.K.Ad.val v (((rep (content y))⁻¹ * X⁻¹ * y : (FiniteAdeles₆ K)ˣ) : FiniteAdeles₆ K) = 1 := fun v => by
    have a : v.valuation K (x : K) ≠ 0 := by simp
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, map_units_inv, map_units_inv, hX, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ArtinSoluble.Z.K.Ad.val_alg]
    show (Valued.v ((rep (content y)).val v))⁻¹ * _ * Valued.v (y.val v) = 1
    rw [hx v]
    field_simp [a, v_ne_zero v (rep (content y))]
  refine Set.mem_iUnion.2 ⟨content y, rep (content y) * ((rep (content y))⁻¹ * X⁻¹ * y), ⟨(rep (content y))⁻¹ * X⁻¹ * y, ?_, rfl⟩, ?_⟩
  · exact ⟨fun v => (hu v).le, fun v => by rw [Units.coeHom_apply, map_units_inv, hu v]; simp⟩
  · rw [show rep (content y) * ((rep (content y))⁻¹ * X⁻¹ * y) = X⁻¹ * y by group]
    show QuotientGroup.mk (X⁻¹ * y) = QuotientGroup.mk y
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [show (QuotientGroup.mk X : Gal K S) = 1 from cls_principal S x]
    simp

theorem t2Space_gal (S : Set (FinitePlaceType K)) : T2Space (Gal K S) := by
  have : IsClosed (clKer K S : Set (FiniteAdeles₆ K)ˣ) := Subgroup.isClosed_topologicalClosure _
  infer_instance

theorem card_chars (p : ℕ) [Fact p.Prime] {G A : Type} [Group G] [CommGroup A] [Finite A] (f : G →* A)
    (hf : Function.Surjective f) :
    Nat.card {α : G →* ℂ_[p]ˣ // f.ker ≤ α.ker} = Nat.card A := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ_[p]) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  rw [Nat.card_congr (f.liftOfSurjective hf)]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p]

end ArtinAllFieldsLemmas.RayClassCompactness

open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.B.headCount_holds : ArtinAllFieldsProofs.Z.B.HeadCount := by
  unfold ArtinAllFieldsProofs.Z.B.HeadCount
  intro hR p _ K _ _ K₁ _ _ _ hAb hC S hS hU N hN
  obtain ⟨rec, surj, ker, -⟩ := hR K K₁ hAb hC S hS hU N hN
  have := ArtinAllFieldsLemmas.RayClassCompactness.compactSpace_gal (above K K₁ S)
  have := ArtinAllFieldsLemmas.RayClassCompactness.t2Space_gal S
  have cl : IsClosed (N.toMonoidHom.range : Set (Gal K S)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (map_continuous N)).isClosed
  have hk : rec.ker = N.toMonoidHom.range := le_antisymm
    (fun g hg => cl.closure_eq.subset ((ker g).1 hg))
    (fun g hg => (ker g).2 (Subgroup.le_topologicalClosure _ hg))
  let : CommGroup (K₁ ≃ₐ[K] K₁) :=
    { (inferInstance : Group (K₁ ≃ₐ[K] K₁)) with mul_comm := IsMulCommutative.is_comm.comm }
  refine Eq.trans ?_ (IsGalois.card_aut_eq_finrank K K₁)
  refine Eq.trans ?_ (ArtinAllFieldsLemmas.RayClassCompactness.card_chars p rec surj)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun α => ?_)
  rw [hk]
  constructor
  · rintro h _ ⟨g, rfl⟩
    exact h g
  · exact fun h g => h ⟨g, rfl⟩
