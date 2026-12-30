import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.BoundedStatement
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.PrincipalLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Part03
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.FunctionDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.IsomorphismTransport
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace UltraproductLimitPlaces

open B UltralimitFunctionField

theorem vlt_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < V.valuation x := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, fun _ hinv => ?_⟩
    have h2 := (V.valuation_le_one_iff _).2 hinv
    rw [map_inv₀] at h2
    exact absurd h (not_lt.2 ((inv_le_one₀ hp).1 h2))
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne ((V.valuation_le_one_iff x).2 h1) (fun heq => h2 hx ?_)
    rw [← V.valuation_le_one_iff, map_inv₀, heq, inv_one]

theorem val_zero_of {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {y : F}
    (hy : y ∉ V.1) : valueAtPlace V y = 0 := by
  unfold valueAtPlace
  rw [dif_neg]
  rintro ⟨a, ha⟩
  apply hy
  have h1 : y - algebraMap K F a ∈ V.1 := (V.1.valuation_le_one_iff _).1 ha.le
  have h2 := V.1.add_mem _ _ h1 (V.2.1 a)
  simpa using h2

variable {U : Ultrafilter ℕ} {k N : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (N i)]
  [∀ i, Algebra (k i) (N i)] {S : IntermediateField (UP U k) (UP U N)}
  {pl : (∀ i, HPlace (k i) (N i)) → HPlace (UP U k) S}

theorem memPl (hS : (S : Set (UP U N)) = BoundedDegreeClasses (k := k) U) (h3 : A3 S pl) (P : ∀ i, HPlace (k i) (N i))
    (x : S) {f : ∀ i, N i} (hf : mk U f = (x : UP U N)) :
    x ∈ (pl P).1 ↔ ∀ᶠ i in (U : Filter ℕ), f i ∈ (P i).1 := by
  rw [h3.1 P x]; exact UltraproductMembership.mem_limitPlaceSet_iff hS P x hf

theorem limitPlace_valuation_lt (hS : (S : Set (UP U N)) = BoundedDegreeClasses (k := k) U) (h3 : A3 S pl) (P : ∀ i, HPlace (k i) (N i))
    (x : S) {f : ∀ i, N i} (hf : mk U f = (x : UP U N)) :
    (pl P).1.valuation x < 1 ↔ ∀ᶠ i in (U : Filter ℕ), (P i).1.valuation (f i) < 1 := by
  have hinv : mk U (fun i => (f i)⁻¹) = ((x⁻¹ : S) : UP U N) := by
    rw [UltraproductMembership.mk_inv, hf]; simp
  have hne : x ≠ 0 ↔ ∀ᶠ i in (U : Filter ℕ), f i ≠ 0 := by
    rw [← UltraproductMembership.ne_zero_iff, hf]; simp
  rw [vlt_iff, memPl hS h3 P x hf, memPl hS h3 P _ hinv, hne]
  have e : ∀ i, (P i).1.valuation (f i) < 1 ↔ f i ∈ (P i).1 ∧ (f i ≠ 0 → (f i)⁻¹ ∉ (P i).1) :=
    fun i => vlt_iff _ _
  rw [Filter.eventually_congr (Filter.Eventually.of_forall e), Filter.eventually_and]
  refine and_congr Iff.rfl ?_
  rw [Ultrafilter.eventually_imp (p := fun i => f i ≠ 0) (q := fun i => (f i)⁻¹ ∉ (P i).1),
    Ultrafilter.eventually_not (p := fun i => (f i)⁻¹ ∈ (P i).1)]

theorem limitPlace_value (hS : (S : Set (UP U N)) = BoundedDegreeClasses (k := k) U) (h3 : A3 S pl)
    (hres : ∀ i (V : HPlace (k i) (N i)) (y : N i), y ∈ V.1 → ∃ a : k i, V.1.valuation (y - algebraMap (k i) (N i) a) < 1)
    (P : ∀ i, HPlace (k i) (N i)) (x : S) {f : ∀ i, N i} (hf : mk U f = (x : UP U N)) :
    valueAtPlace (pl P) x = mk U (fun i => valueAtPlace (P i) (f i)) := by
  by_cases hx : x ∈ (pl P).1
  · have hf' := (memPl hS h3 P x hf).1 hx
    apply PlaceTransportAlgEquiv.val_eq
    have hrep : mk U (fun i => f i - algebraMap (k i) (N i) (valueAtPlace (P i) (f i))) =
        ((x - algebraMap (UP U k) S (mk U (fun i => valueAtPlace (P i) (f i))) : S) : UP U N) := by
      show _ = (x : UP U N) - ((algebraMap (UP U k) S (mk U (fun i => valueAtPlace (P i) (f i))) : S) : UP U N)
      rw [UltraproductMembership.coe_algebraMap_mk, ← hf]
      exact map_sub (Ideal.Quotient.mk _) f _
    rw [limitPlace_valuation_lt hS h3 P _ hrep]
    filter_upwards [hf'] with i hi
    exact PlaceTransportAlgEquiv.val_spec _ _ (hres i _ _ hi)
  · rw [val_zero_of _ hx]
    have hn : ∀ᶠ i in (U : Filter ℕ), f i ∉ (P i).1 := by
      rw [Ultrafilter.eventually_not]; exact fun h => hx ((memPl hS h3 P x hf).2 h)
    symm
    rw [UltraproductMembership.mk_eq_zero_iff]
    filter_upwards [hn] with i hi
    exact val_zero_of _ hi

theorem aut_symm {K M : Type} [Field K] [Field M] [Algebra K M] {Q : Type} [Group Q]
    (ρ : Q →* (M ≃ₐ[K] M)) (q : Q) (z : M) : (ρ q).symm z = ρ q⁻¹ z := by
  rw [map_inv]; rfl

theorem placeImage₂ (hS : (S : Set (UP U N)) = BoundedDegreeClasses (k := k) U) (h3 : A3 S pl)
    {Q : Type} [Group Q] (ρi : ∀ i, Q →* (N i ≃ₐ[k i] N i)) (ρs : Q →* (S ≃ₐ[UP U k] S))
    (hρ : ∀ q (y : ∀ i, N i) (hy : mk U y ∈ S), ((ρs q ⟨mk U y, hy⟩ : S) : UP U N) = mk U (fun i => ρi i q (y i)))
    (q : Q) (P : ∀ i, HPlace (k i) (N i)) :
    HPlace.push (algEquivToConstAut (ρs q)) (pl P) = pl (fun i => HPlace.push (algEquivToConstAut (ρi i q)) (P i)) := by
  apply Subtype.ext
  ext x
  obtain ⟨f, hf⟩ := UltraproductMembership.rep (U := U) (x : UP U N)
  have hx : x = ⟨mk U f, hf ▸ x.2⟩ := Subtype.ext hf.symm
  change (algEquivToConstAut (ρs q)).σ.symm x ∈ (pl P).1 ↔ x ∈ (pl _).1
  have e1 : (algEquivToConstAut (ρs q)).σ.symm x = ρs q⁻¹ x := aut_symm ρs q x
  have e2 : ((ρs q⁻¹ x : S) : UP U N) = mk U (fun i => ρi i q⁻¹ (f i)) := by
    rw [hx]; exact hρ q⁻¹ f _
  rw [e1, memPl hS h3 P _ e2.symm, memPl hS h3 _ x hf]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
  change _ ↔ (algEquivToConstAut (ρi i q)).σ.symm (f i) ∈ (P i).1
  rw [show (algEquivToConstAut (ρi i q)).σ.symm (f i) = ρi i q⁻¹ (f i) from aut_symm (ρi i) q (f i)]

theorem fdeg_le_sum_toNat_of_mem_LSp {K F : Type} [Field K] [Field F] [Algebra K F] (hK : IsAlgClosed K)
    (hF : IsFunField K F) {r : ℕ} (Q : Fin r → HPlace K F) (n : Fin r → ℤ) {f : F}
    (hf : f ∈ LSp (∑ j, Finsupp.single (Q j) (n j))) : functionDegree₂ K F f ≤ ∑ j, (n j).toNat := by
  classical
  have := hK
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField K F hF
  rw [FunctionDegreePoleDivisor.fdeg_le_iff_exists_le hK hF hg f]
  let Dp : HDiv K F := ∑ j, Finsupp.single (Q j) ((n j).toNat : ℤ)
  have hle : ∀ V, (∑ j, Finsupp.single (Q j) (n j) : HDiv K F) V ≤ Dp V := by
    intro V
    simp only [Dp, Finsupp.finsetSum_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hnn : ∀ V, 0 ≤ Dp V := by
    intro V
    simp only [Dp, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hsum : Dp.sum (fun _ m => m) = ((∑ j, (n j).toNat : ℕ) : ℤ) := by
    simp only [Dp]
    rw [← Finsupp.sum_finsetSum_index (h := fun (_ : HPlace K F) (m : ℤ) => m) (fun _ => rfl) (fun _ _ _ => rfl)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finsupp.sum_single_index rfl
  obtain ⟨Q', hQ'⟩ := DivisorDegreeElementary.eff_decomp _ Dp hnn hsum
  refine ⟨_, le_rfl, Q', ?_⟩
  rw [← hQ']
  exact UltralimitFunctionField.riemannRochSpace_mono_divisor hle hf
