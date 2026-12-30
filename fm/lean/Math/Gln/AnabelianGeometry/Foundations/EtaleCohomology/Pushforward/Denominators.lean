import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Purity
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ClosureAutomorphism
noncomputable section
open Classical Matrix Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Push0A
open GenericPurity FibrationGenerators InducedMatrices PushforwardCyclotomicCharacter SpecializationOpenStabilizer RigD PtsA
variable {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
theorem ind (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (hc : Continuous r) (hi : Function.Injective r) (ho : IsOpen (r.range : Set (FractionFieldGaloisGroup A))) (R : LadicGaloisSystem l B) {ι : Type} [Fintype ι] (q : ι → FractionFieldGaloisGroup A) (h : IsLeftTransversal r.range q) :
    ∃ (R' : LadicGaloisSystem l A) (f : FractionFieldGaloisGroup A → PadicAlgCl l), (∀ g, f (r g) = (GenericPurity.M R g).trace) ∧ (∀ g ∉ r.range, f g = 0) ∧ (∀ g, (GenericPurity.M R' g).trace = ∑ i, f ((q i)⁻¹ * g * q i)) ∧
      ∀ g, (∀ x, ∃ w, r w = x⁻¹ * g * x ∧ GenericPurity.M R w = 1) → GenericPurity.M R' g = 1 := by
  let f := Function.extend r (GenericPurity.M R) 0
  have f1 : ∀ g, f (r g) = GenericPurity.M R g := hi.extend_apply _ _
  have f2 : ∀ g, ex r.range f (r g) = GenericPurity.M R g := fun g => (if_pos ⟨g, rfl⟩).trans (f1 g)
  have f3 : ∀ g ∉ r.range, ex r.range f g = 0 := fun g h => if_neg h
  have h1 : ∀ g, (∀ x, ∃ w, r w = x⁻¹ * g * x ∧ GenericPurity.M R w = 1) → bm r.range f q q g = 1 := fun g H => inducedBlockMatrix_eq_one h g fun x => by
    obtain ⟨w, e, e'⟩ := H x; exact e ▸ ⟨⟨w, rfl⟩, (f1 w).trans e'⟩
  have f4 : HasGoodMatrixEntries (ex r.range f) := fun i j => ⟨continuous_iff_continuousAt.2 fun g => by
    by_cases hg : g ∈ r.range
    · obtain ⟨w, rfl⟩ := hg
      refine (IsOpenEmbedding.continuousAt_iff ⟨(hc.isClosedEmbedding hi).isEmbedding, ho⟩).1 (Continuous.continuousAt ?_)
      exact (R.cont i j).congr fun g => (congrFun₂ (f2 g) i j).symm
    · exact (continuousAt_const (y := 0)).congr (Filter.mem_of_superset ((isCompact_range hc).isClosed.isOpen_compl.mem_nhds hg) fun g hg => (congrFun₂ (f3 g hg) i j).symm),
    R.fin.imp fun E H => ⟨H.1, fun g => by
      by_cases hg : g ∈ r.range
      · obtain ⟨w, rfl⟩ := hg
        simp only [f2]; exact H.2 w i j
      · simp only [f3 g hg]; exact zero_mem E⟩⟩
  let e := (Fintype.equivFin (ι × Fin R.d)).symm
  refine ⟨mk ⟨⟨fun g => (bm r.range f q q g).submatrix e e, by rw [h1 1 fun x => ⟨1, by simp, by simp⟩, submatrix_one_equiv]⟩, fun a b => by
    rw [submatrix_mul_equiv, inducedBlockMatrix_mul₃ ⟨by simpa using f1 1, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← map_mul, f1, f1, f1, map_mul]⟩ _ h]⟩
      fun i j => finiteExtensionValued_comp (f4 _ _) ((continuous_const.mul continuous_id).mul continuous_const),
    fun g => (ex r.range f g).trace, fun g => by simp only [f2], fun g h => by simp only [f3 g h, trace_zero], fun g => ?_, fun g H => ?_⟩
  · refine (e.sum_comp fun a => bm r.range f q q g a a).trans ?_
    simp [trace, bm, blk, Fintype.sum_prod_type]
  · show (bm r.range f q q g).submatrix e e = 1
    rw [h1 g H, submatrix_one_equiv]
theorem lift {S T F : Type} [CommRing S] [CommRing T] [Field F] (t : S →+* T) (hi : Function.Injective t) (a : S) (h : ∀ y, ∃ (m : ℕ) (x : S), t a ^ m * y = t x)
    (ph : S →+* F) (h0 : ph a ≠ 0) : ∃! Φ : T →+* F, ∀ x, Φ (t x) = ph x := by
  choose m x e using h
  have k : ∀ y n z, t a ^ n * y = t z → ph (x y) / ph a ^ m y = ph z / ph a ^ n := fun y n z e' => by
    rw [div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0), ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    exact congrArg ph (hi (by simp only [map_mul, map_pow, ← e, ← e']; ring))
  have k0 : ∀ z, ph (x (t z)) / ph a ^ m (t z) = ph z := fun z => by simpa using k _ 0 z (by simp)
  refine ⟨⟨⟨⟨fun y => ph (x y) / ph a ^ m y, by simpa using k0 1⟩, fun y z => ?_⟩, by simpa using k0 0, fun y z => ?_⟩, k0, fun Φ H => RingHom.ext fun y => ?_⟩
  · exact (k _ (m y + m z) (x y * x z) (by simp only [map_mul, ← e]; ring)).trans (by rw [map_mul, pow_add, ← div_mul_div_comm])
  · refine (k _ (m y + m z) (a ^ m z * x y + a ^ m y * x z) (by simp only [map_add, map_mul, map_pow, ← e]; ring)).trans ?_
    simp only [map_add, map_mul, map_pow, pow_add]; field_simp
  · exact eq_div_of_mul_eq (pow_ne_zero _ h0) (by rw [← H, ← H, ← e, map_mul, map_pow, mul_comm])
variable (A) in
def IntegralAwayFromElement (a : A) : Subalgebra A (FractionFieldClosure A) where
  carrier := {c | ∃ m : ℕ, IsIntegral A (algebraMap A _ a ^ m * c)}
  mul_mem' := fun ⟨m, x⟩ ⟨n, y⟩ => ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact x.mul y⟩
  add_mem' := fun ⟨m, x⟩ ⟨n, y⟩ => ⟨m + n, by
    have := ((isIntegral_algebraMap (x := a)).pow n |>.mul x).add ((isIntegral_algebraMap (x := a)).pow m |>.mul y)
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm n, ← mul_add] at this⟩
  algebraMap_mem' := fun x => ⟨0, by simpa using isIntegral_algebraMap⟩
theorem dn_ex (s : Set (FractionFieldClosure A)) (hs : s.Finite) : ∃ a : A, a ≠ 0 ∧ ∀ a', a ∣ a' → ∀ c ∈ s, c ∈ IntegralAwayFromElement A a' := by
  have := isAlgebraic_fractionField_closure (A := A)
  obtain ⟨a, h0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples A hs.toFinset
  refine ⟨a, h0, ?_⟩
  rintro _ ⟨b, rfl⟩ c hc
  exact ⟨1, by rw [pow_one, ← Algebra.smul_def, mul_comm, mul_smul]; exact (h c (hs.mem_toFinset.2 hc)).smul b⟩
theorem dn_int {a : A} (ha : a ≠ 0) {c : FractionFieldClosure A} (h : IsIntegral (IntegralAwayFromElement A a) c) : c ∈ IntegralAwayFromElement A a := by
  have h0 : algebraMap A (FractionFieldClosure A) a ≠ 0 := (map_ne_zero_iff _ inj).2 ha
  let : Algebra (Localization.Away a) (FractionFieldClosure A) := (IsLocalization.Away.lift a (Ne.isUnit h0)).toAlgebra
  have : IsScalarTower A (Localization.Away a) (FractionFieldClosure A) := .of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq a _ x).symm
  have h1 : (IntegralAwayFromElement A a).toSubring ≤ (integralClosure (Localization.Away a) (FractionFieldClosure A)).toSubring := fun c ⟨m, hc⟩ => by
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow m
    have := (isIntegral_algebraMap (x := u⁻¹.val)).mul hc.tower_top
    rwa [map_units_inv, hu, map_pow, ← IsScalarTower.algebraMap_apply, inv_mul_cancel_left₀ (pow_ne_zero _ h0)] at this
  have h2 : IsIntegral (integralClosure (Localization.Away a) (FractionFieldClosure A)) c := IsIntegral.map_of_comp_eq (Subring.inclusion h1) (RingHom.id _) rfl h
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (isIntegral_trans (R := Localization.Away a) c h2).exists_multiple_integral_of_isLocalization (Submonoid.powers a)
  exact ⟨m, by simpa [Algebra.smul_def, Submonoid.smul_def] using hm⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.Push0A
