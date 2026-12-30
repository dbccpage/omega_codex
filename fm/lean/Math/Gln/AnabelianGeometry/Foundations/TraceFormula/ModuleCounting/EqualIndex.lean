import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IdealOfRationalPoint
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.FrobeniusOrder
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)} {C : CoordinateChart K} {S : ValuationSubringSet K}

theorem exists_isUnif_of_isFunField₂ (hF : B.IsFunField ka K) (x : P ka K) : ∃ t, B.IsUnif x t := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF x
  exact ⟨t, ht⟩

theorem valuation_algebraMap_eq_of_over {x : P ka K} {V} (h : liesOverPlace₄ X x V) {a b : K} (e : x.1.valuation a = x.1.valuation b) :
    V.1.valuation (algebraMap K X.L a) = V.1.valuation (algebraMap K X.L b) := le_antisymm (valuation_algebraMap_le_of_over h e.le) (valuation_algebraMap_le_of_over h e.ge)

theorem valuation_algebraMap_unif_eq_of_ov (h : E0) (hX : X.IsValidConstantExtension) {x : P ka K} {V} (hV : liesOverPlace₄ X x V) {t t'} (ht : B.IsUnif x t) (ht' : B.IsUnif V t') :
    V.1.valuation (algebraMap K X.L t) = V.1.valuation t' :=
  have := (localExtensionProperties_of_isUnif h hX ht).up V hV
  le_antisymm (ht'.2 _ this.1) (this.2 _ ht'.1)

def BoundedAtSubmodule (X : Ce ka K) (T : Finset (P ka K)) (u : P ka K → K) : Submodule X.kb X.L where
  carrier := {w | ∀ x ∈ T, ∀ V, liesOverPlace₄ X x V → V.1.valuation w ≤ V.1.valuation (algebraMap K X.L (u x))}
  add_mem' := fun h h' x hx V hV => Valuation.map_add_le _ (h x hx V hV) (h' x hx V hV)
  zero_mem' := fun _ _ _ _ => by simp
  smul_mem' := fun c w h x hx V hV => by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (h x hx V hV)

theorem mul_mem_boundedAtSubmodule {u u' : P ka K → K} {w w'} (h : w ∈ BoundedAtSubmodule X T u) (h' : w' ∈ BoundedAtSubmodule X T u') : w * w' ∈ BoundedAtSubmodule X T (u * u') := fun x hx V hV => by
  rw [Pi.mul_apply, map_mul, map_mul, map_mul]; exact mul_le_mul' (h x hx V hV) (h' x hx V hV)

theorem exists_boundedAtSubmodule_polynomialFamily (T : Finset (P ka K)) {σ I : Type} [Fintype I] {f : I → (X : Ce ka K) → (σ → X.kb) → X.L} (h : ∀ i, IsPolynomialFamily₂ ka σ (f i)) :
    ∃ u : P ka K → K, (∀ x, u x ≠ 0) ∧ ∀ i X a, X.IsValidConstantExtension → f i X a ∈ BoundedAtSubmodule X T u := by
  obtain ⟨e, b, p, hp⟩ := exists_common_polyFamily_coords h
  choose o ho using fun x : P ka K => Finite.exists_max fun o : Option (Fin e) => x.1.valuation (o.elim 1 b)
  refine ⟨fun x => (o x).elim 1 b, fun x h0 => ?_, fun i X a hX => ?_⟩
  · have := ho x none
    simp only [h0] at this
    simp at this
  · rw [hp i X a hX]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ fun x _ V hV => valuation_algebraMap_le_of_over hV (ho x (some j))

theorem exists_basis_boundedAtSubmodule (H : DefinabilityHypotheses ka C S T) (u : P ka K → K) (hu : ∀ x, u x ≠ 0) : ∃ (e : ℕ) (b : Fin e → K), ∀ X : Ce ka K, X.IsValidConstantExtension →
    (Function.Injective fun y : Fin e → X.kb => ∑ i, y i • algebraMap K X.L (b i)) ∧
    ∀ w ∈ RegularFunctionsOff X T, w ∈ BoundedAtSubmodule X T u → ∃ y : Fin e → X.kb, ∑ i, y i • algebraMap K X.L (b i) = w := by
  have hF := H.ok.2.2.2.1
  choose n hn using fun x => IdeleDivisorExistence.ord_ex hF x (u x) (hu x)
  let E : B.HDiv ka K := Finsupp.onFinset T (fun x => if x ∈ T then -n x else 0) fun x h => (ite_ne_right_iff.1 h).1
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  have := (hg.1 E).1
  let b := Module.finBasis ka (B.LSp E)
  refine ⟨_, fun i => (b i : K), fun X hX => ⟨?_, fun w hw hw' => ?_⟩⟩
  · exact fun y y' e => _root_.funext (Fintype.linearIndependent_iffₛ.1 ((H.e0 ka K X ℚ 1 hX le_rfl).2.2.2.2.1 _ _ (b.linearIndependent.map' (B.LSp E).subtype (Submodule.ker_subtype _))) y y' e)
  obtain ⟨E', h1, -, h2⟩ := (H.e1 ka K X ℚ 1 hX le_rfl).1 E
  have h3 : w ∈ B.LSp E' := Submodule.subset_span fun V t' ht' => by
    obtain ⟨x, hx, hu⟩ := ((H.e0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
    rw [h1 x V hx, Finsupp.onFinset_apply]
    split_ifs with hT
    · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF x
      rw [neg_neg, ← valuation_algebraMap_unif_eq_of_ov H.e0 hX hx ht ht', ← map_zpow₀, ← map_zpow₀, ← valuation_algebraMap_eq_of_over hx (a := u x) (by rw [hn x t ht, map_zpow₀])]
      exact hw' x hT V hx
    · rw [neg_zero, zpow_zero]
      exact (V.1.valuation_le_one_iff _).2 (mem_ar_iff_not_ov.1 hw V fun y hy ho => hT (hu y ho ▸ hy))
  rw [h2] at h3
  refine (Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.span_le.2 ?_ h3)
  rintro _ ⟨c, hc, rfl⟩
  have := congrArg (fun z : B.LSp E => algebraMap K X.L z.1) (b.sum_repr ⟨c, hc⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, Algebra.smul_def, map_mul, ← hX.2.2.2.2.1] at this
  rw [← this]
  exact sum_mem fun i _ => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem bounded_and_valuation_det_of_weightData (h : E0) (hX : X.IsValidConstantExtension) {D : WeightData ka K HR.Qb k} (hD : D.IsValidWeightData) {r : ℤ} {W' x δ} (hx : x ∈ D.T) (hw : bx X D r W' x δ ≠ 0) {V} (hV : liesOverPlace₄ X x V) :
    (∀ a b, V.1.valuation (δ.val a b) ≤ V.1.valuation (algebraMap K X.L (if x = D.z then (D.t : K) ^ (-(D.M * r)) else 1))) ∧
    V.1.valuation δ.val.det = V.1.valuation (algebraMap K X.L (if x = D.z then (D.t : K) ^ (-(D.M * r)) else 1)) ^ k := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hX.2.1 x
  have h1 : OnePlusExtendedSubalgebra X (D.J x) ≤ Kx k V := (Subgroup.closure_le _).2 fun g hg => mem_Kx_of_sub_one_mem_constantExtensionSpan (localExtensionProperties_of_isUnif h hX ht) (hD.2.2.2.2 x hx).2.1 hg hV
  have h2 := h1 (ite_ne_right_iff.1 hw).1
  generalize hg : (if x = D.z then io X (sc k (D.t ^ (D.M * r))) * δ else δ) = g at h2
  have h3 : δ.val = algebraMap K X.L (if x = D.z then (D.t : K) ^ (-(D.M * r)) else 1) • g.val := by
    rw [← hg]
    split_ifs
    · rw [_root_.zpow_neg, ← Units.val_zpow_eq_zpow_val]
      generalize D.t ^ (D.M * r) = s
      ext a b
      simp [io, sc, Matrix.mul_apply, Matrix.diagonal_apply, apply_ite]
    · simp
  have h4 : V.1.valuation g.val.det = 1 := by
    obtain ⟨u, rfl⟩ := h2
    have := V.1.valuation_unit (GeneralLinearGroup.det u)
    rw [← this]; congr 1
    exact (V.1.subtype.map_det u.val).symm
  rw [h3]
  refine ⟨fun a b => ?_, by rw [det_smul, map_mul, h4, mul_one, map_pow, Fintype.card_fin]⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_of_le_one_right' (mem_boundedValuationMatrices_one_of_mem_Kx h2 a b)

theorem mulVec_mem_iff_of_hasCodimension (H : DefinabilityHypotheses ka C S T) (hX : X.IsValidConstantExtension) {D : WeightData ka K HR.Qb k} (hD : D.IsValidWeightData) (hT : D.T = T) {r : ℤ} {W' δ} (hw : ∀ x ∈ T, bx X D r W' x δ ≠ 0)
    {a b : ℕ} {A A' : AffineRingSubmodule X T k} (hA : HasCodimension X T a A) (hA' : HasCodimension X T b A') (hab : (a : ℤ) - b = D.b * r) (h : ∀ v ∈ A', δ.val *ᵥ v ∈ A) :
    ∀ v, δ.val *ᵥ v ∈ A ↔ v ∈ A' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro v
    rw [Subsingleton.elim v 0, mulVec_zero]; exact iff_of_true (zero_mem _) (zero_mem _)
  subst hT
  obtain ⟨E', h1, h2, -⟩ := (H.e1 ka K X ℚ 1 hX le_rfl).1 (Finsupp.single D.z (-(D.M * r) * k))
  refine H.ix ka K X ℚ k hX hk _ A A' δ E' a b ⟨_, hD.1⟩ hA.1 hA'.1 hA.2 hA'.2 (fun V t ht => ?_) ?_ h
  · split_ifs with h3
    · obtain ⟨x, hx, hV⟩ := h3
      rw [(bounded_and_valuation_det_of_weightData H.e0 hX hD hx (hw x hx) hV).2, h1 x V hV]
      by_cases e : x = D.z
      · subst e
        rw [if_pos rfl, Finsupp.single_eq_same, map_zpow₀, map_zpow₀, valuation_algebraMap_unif_eq_of_ov H.e0 hX hV hD.2.1 ht, _root_.zpow_mul, zpow_natCast]
      · simp [e]
    · obtain ⟨x, hx, -⟩ := ((H.e0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
      rw [h1 x V hx, Finsupp.single_eq_of_ne fun e : x = D.z => h3 ⟨x, e ▸ hD.1, hx⟩]
  · rw [h2, B.HDiv.deg, Finsupp.sum_single_index (zero_mul _), ← neg_sub, hab, WeightData.b]
    push_cast; ring
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
