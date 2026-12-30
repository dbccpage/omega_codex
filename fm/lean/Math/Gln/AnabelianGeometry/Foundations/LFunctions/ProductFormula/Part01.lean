import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.RankOneSystem
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ConductorRepartitions
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection RankOneTwistsPart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K}
theorem nonempty_hPlace_of_isFunField (hF : B.IsFunField ka K) : Nonempty (B.HPlace ka K) := by
  obtain ⟨t, ht, -⟩ := hF.2.1
  obtain ⟨V, hV, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ka K).toSubring) fun h => ht (IsIntegral.isAlgebraic h)
  exact ⟨⟨V, fun c => hV (isIntegral_algebraMap (R := ka) (A := K) (x := c)), fun e => h (e ▸ ValuationSubring.mem_top _)⟩⟩
theorem exists_det_inv_character_sat_eq_frobenius (ok : IsAdmissibleCurveCoordinates C ka S) (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) (W : Sys C l S) (c1 : W.c = 1) (d1 : W.d = 1) : ∃ et : GK K →* (PadicAlgClosure₃ l)ˣ,
    (∀ g, ∃ g' : ConstantExtensionFixingSubgroup C W.c, g'.1 = g ∧ (et g : PadicAlgClosure₃ l) = (W.ρ g').val.det⁻¹) ∧ ((Set.range W.ρ).Finite → IsOpen (et.ker : Set (GK K))) ∧
    ∀ V : P ka K, ∃ g, IsFrobeniusOverPlace V g ∧ W.sat ka V = {(et g : PadicAlgClosure₃ l)} := by
  obtain ⟨c, d, hc, ρ, cont, fin, unr⟩ := W
  subst c1 d1
  obtain ⟨hp, -, _, _, hK⟩ := hB
  let i : GK K →* ConstantExtensionFixingSubgroup C 1 := (MonoidHom.id _).codRestrict _ (TestFunctionLocalConstancy.gc_one ok)
  let et : GK K →* (PadicAlgClosure₃ l)ˣ := (Matrix.GeneralLinearGroup.det.comp ρ).comp i
  refine ⟨et⁻¹, fun g => ⟨i g, rfl, by simp [et]⟩, fun hf => ?_, fun V => ?_⟩
  · have ce : Continuous fun g => (et g : PadicAlgClosure₃ l) := by
      simpa [et, Function.comp_def] using (cont 0 0).comp (show Continuous i from continuous_id.subtype_mk _)
    convert ((hf.image fun A => A.val.det).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl.preimage ce using 1
    ext g
    have : (et g : PadicAlgClosure₃ l) ∈ (fun A => A.val.det) '' Set.range ρ := ⟨_, ⟨_, rfl⟩, rfl⟩
    simp [this, -Set.mem_image, -Matrix.det_unique]
  have e : ∃ g : ConstantExtensionFixingSubgroup C 1, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s := ⟨i _, isFrobeniusOverPlace_chosenFrobenius hp hK V⟩
  refine ⟨_, e.choose_spec, ?_⟩
  rw [Sys.sat, dif_pos e, Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Polynomial.roots_X_sub_C, MonoidHom.inv_apply, ← map_inv]
  exact congrArg _ (Matrix.det_unique _).symm
theorem valuation_derivation_of_pole [CharP ka p] {v : B.HPlace ka K} {t φ : K} (ht : B.IsUnif v t) {n : ℕ} (hp : ¬ p ∣ n + 1) (u : v.1.valuation φ * v.1.valuation t ^ (n + 1) = 1)
    {δ : Derivation ka K K} (d1 : δ t = 1) (d2 : ∀ x ∈ v.1, δ x ∈ v.1) : v.1.valuation (δ φ) = v.1.valuation t ^ (-(n + 2 : ℕ) : ℤ) := by
  rw [← map_pow, ← map_mul] at u
  have n1 : v.1.valuation ((n + 1 : ℕ) : K) = 1 := by
    rw [← map_natCast (algebraMap ka K)]
    have n0 : ((n + 1 : ℕ) : ka) ≠ 0 := fun z => hp ((CharP.cast_eq_zero_iff ka p _).1 z)
    refine le_antisymm ((v.1.valuation_le_one_iff _).2 (v.2.1 _)) ?_
    have := (v.1.valuation_le_one_iff _).2 (v.2.1 ((n + 1 : ℕ) : ka)⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by rwa [Valuation.ne_zero_iff, _root_.map_ne_zero]))] at this
  have q : v.1.valuation (δ φ * t ^ (n + 2)) = v.1.valuation (-((n + 1 : ℕ) * (φ * t ^ (n + 1)))) := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    have : δ φ * t ^ (n + 2) - -((n + 1 : ℕ) * (φ * t ^ (n + 1))) = δ (φ * t ^ (n + 1)) * t := by
      simp [d1]; ring
    rw [this, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, n1, u, one_mul]
    exact (mul_le_of_le_one_left' ((v.1.valuation_le_one_iff _).2 (d2 _ ((v.1.valuation_le_one_iff _).1 u.le)))).trans_lt ht.1
  rw [Valuation.map_neg, map_mul, map_mul, n1, u, one_mul, map_pow] at q
  rw [eq_inv_of_mul_eq_one_left q, ← zpow_natCast, ← zpow_neg]
theorem characterFormulaOfDerivations_holds : CharacterFormulaOfDerivations := by
  intro hD hR hA hG l _ ka K _ _ _ C _ S _ _ ok hl _ M pi hM hpi
  obtain ⟨hp, hc, _, hK, -⟩ := id ok
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hc)
  have hB : IsFunctionFieldCharPrimeToEll l C.p ka K := ⟨hp, hl, ‹_›, ‹_›, hK⟩
  have r : ∀ mu : Sys C l S, ∃ n : ℕ, mu.c = 1 → mu.d = 1 → (Set.range mu.ρ).Finite → ∃ (f : B.HDiv ka K) (μ : Ide ka K →* (PadicAlgClosure₃ l)ˣ), IsHeckeCharacterModDivisor f μ ∧ f.support ⊆ M ∧
      (∀ v, f v ≤ n) ∧ ∀ V ∉ M, mu.sat ka V = {(μ (piE pi (Finsupp.single V 1)) : PadicAlgClosure₃ l)} := fun mu => by
    by_cases h : mu.c = 1 ∧ mu.d = 1 ∧ (Set.range mu.ρ).Finite
    swap
    · exact ⟨0, fun a b c => (h ⟨a, b, c⟩).elim⟩
    obtain ⟨et, e1, e2, e3⟩ := exists_det_inv_character_sat_eq_frobenius ok hB mu h.1 h.2.1
    obtain ⟨f, μ, a1, a2, -, -, a3⟩ := hR l _ ka K hB pi M et hpi (e2 h.2.2) fun s hs q g hg => by
      obtain ⟨g, rfl, e⟩ := e1 g
      obtain ⟨v, hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) hs
      rw [mu.unr s hs (fun z => q v ((hM v).2 (hv ▸ z)) hv.symm) g hg] at e
      exact Units.ext (by simpa using e)
    obtain ⟨b, hb⟩ := f.finite_range.bddAbove
    refine ⟨b.toNat, fun _ _ _ => ⟨f, μ, a1.1, a2, fun v => (hb ⟨v, rfl⟩).trans (Int.self_le_toNat b), fun V hV => ?_⟩⟩
    obtain ⟨g, hg, e⟩ := e3 V
    rw [e, a3 V (fun z => hV (a2 z)) g hg]
  choose m₀ r using r
  refine ⟨m₀, ?_⟩
  rintro m ch D hm ⟨c1, d1, hpm, φ, y, ψ₀, h1, hy, h2, h3⟩
  obtain ⟨η, e1, -, e3⟩ := exists_det_inv_character_sat_eq_frobenius ok hB ch c1 d1
  obtain ⟨n, hn⟩ : ∃ n, 2 * m - 1 = n + 1 := ⟨2 * m - 2, by omega⟩
  rw [hn] at h3 hpm
  simp only [← hM] at h3
  have t0 := fun v => B.Voc_unif_ne_zero v (hpi v)
  have fv : ∀ v, ((2 * m) • FunctionFieldLFunctionRoots.fD M) v = if v ∈ M then (2 * m : ℤ) else 0 := fun v => by
    rw [Finsupp.smul_apply, indicatorDivisor_apply]; split_ifs <;> simp
  generalize (2 * m) • FunctionFieldLFunctionRoots.fD M = F at fv ⊢
  have kv : ∀ v ∈ M, (D - F) v = -(2 * m) := fun v z => by rw [Finsupp.sub_apply, fv, if_pos z, ((h3 v _ (hpi v)).1 z).1, zero_sub]
  have dv : ∀ v, ∃ δ : Derivation ka K K, δ (pi v) = 1 ∧ v.1.valuation (δ φ) = v.1.valuation (pi v : K) ^ (D - F) v := fun v => by
    obtain ⟨δ, a, b, -⟩ := hD l _ ka K hB v _ (hpi v)
    refine ⟨δ, a, ?_⟩
    by_cases z : v ∈ M
    · rw [valuation_derivation_of_pole (hpi v) hpm ((h3 v _ (hpi v)).1 z).2 a b, kv v z]; congr 1; omega
    · rw [Finsupp.sub_apply, fv, if_neg z, sub_zero]; exact ((h3 v _ (hpi v)).2 z).2 δ a
  have po : ∀ v ∈ M, ∀ t, B.IsUnif v t → v.1.valuation φ = v.1.valuation t ^ (1 - 2 * m : ℤ) := fun v z t ht => by
    rw [eq_inv_of_mul_eq_one_left ((h3 v t ht).1 z).2, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  obtain ⟨g, K0, om, ψ, f, c, b1, b2, b3, b4, b5, b6⟩ := hA l _ ka K hB pi M φ y ψ₀⁻¹ η hpi
    (fun v => ⟨fun z => by
      rw [← ValuationSubring.valuation_le_one_iff, not_le, po v z _ (hpi v)]
      exact one_lt_zpow_of_neg₀ (zero_lt_iff.2 (t0 v)) (hpi v).1 (by omega), fun z => by_contra fun e => z ((h3 v _ (hpi v)).2 e).1⟩)
    ((nonempty_hPlace_of_isFunField hK).elim fun v => (dv v).imp fun δ h e => zpow_ne_zero _ (t0 v) (by rw [← h.2, e, map_zero])) hy
    (by simpa [AddChar.map_neg_eq_inv] using h1) fun g => by
      obtain ⟨g, rfl, e⟩ := e1 g
      rw [e, h2, AddChar.inv_apply, AddChar.map_neg_eq_inv]
  obtain rfl : D - F = K0 := Finsupp.ext fun v => by
    obtain ⟨δ, a, b⟩ := dv v
    exact zpow_right_injective₀ (zero_lt_iff.2 (t0 v)) (hpi v).1.ne (b.symm.trans (b2 v δ a))
  have b7 : ∀ u : Ide ka K, (∀ v, if v ∈ M then Og v (ideleComponentFamily u v - 1) m else ideleComponentFamily u v = 1) → (c u : PadicAlgClosure₃ l) = ψ (om fun v => ideleComponentFamily u v - 1) := fun u hu =>
    b6 u (fun _ => m) fun v => by
      have := hu v
      split_ifs at this ⊢ with z
      exacts [⟨this, fun t ht => (po v z t ht).le⟩, this]
  refine ⟨g, om, ψ, b1, fun mu u1 u2 u3 u4 => ?_⟩
  obtain ⟨f₂, μ, a1, a2, a3, a4⟩ := r mu u1 u2 u3
  have q := (hG l _ hp hl ka K g _ om ψ pi b1 M (fun _ => m) f 0 f₂ c 1 μ b3 b4 b7 ConductorBound₂.p0 (by simp) a1 a2 fun v z => by
    have := a3 v; simp only [kv v z]; omega).1
  rw [mul_one] at q
  refine ⟨c * μ, ?_, fun V hV => ?_, fun z hz x x1 x2 => ?_⟩
  · convert q using 1
    ext v
    rw [zero_sub, Finsupp.neg_apply, Finsupp.filter_apply, fv]
    split_ifs with z
    · rw [kv v z, neg_neg]
    · rfl
  · obtain ⟨g, hg, e⟩ := e3 V
    simp [Sat.mul, e, a4 V hV, b5.2.2 V hV g hg]
  have o : ∀ v, Og v (ideleComponentFamily x v - 1) m := fun v => by
    by_cases e : v = z
    · exact e ▸ x2
    · rw [x1 v e, sub_self]; exact zero
  rw [MonoidHom.mul_apply, a1.2.2.2 x (Subgroup.subset_closure ⟨fun v => v1 ⟨_, hpi v⟩ (by omega) (map_one _) (o v),
    fun v => mono (o v) (by have := a3 v; omega)⟩), mul_one, b7 x fun v => by
      split_ifs with e
      exacts [o v, x1 v fun q => e (q ▸ hz)]]
  congr 2
  funext v
  by_cases e : v = z
  · rw [e, Pi.single_eq_same]
  · rw [x1 v e, sub_self, Pi.single_eq_of_ne e]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
