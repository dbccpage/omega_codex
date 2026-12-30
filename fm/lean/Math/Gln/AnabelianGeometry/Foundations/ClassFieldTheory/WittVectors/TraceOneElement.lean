import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.UnitTrace
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part05
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.IntegralElements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.ConjugacyOfPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
section
variable {p : ℕ} [hp : Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
theorem valuation_algebraMap_lt_one_of_below {V : ValuationSubring K} {s : ClosureValuationSubring K} (hs : below s = V) {a : K} (ha : V.valuation a < 1) :
    s.valuation (algebraMap K _ a) < 1 := (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 (by subst hs; exact ha)
theorem exists_pow_bound_valuation_mul_lt_one (hK : B.IsFunField ka K) (z : B.HPlace ka K) (t : K) (ht : B.IsUnif z t) (b : Cl K) :
    ∃ n : ℕ, ∀ e : K, z.1.valuation e ≤ z.1.valuation t ^ n → ∀ s : ClosureValuationSubring K, below s = z.1 →
      s.valuation (algebraMap K _ e * b) < 1 := by
  have ha : IsAlgebraic z.1 b := (IsFractionRing.isAlgebraic_iff z.1 K (Cl K)).2 (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨y, hy, hi⟩ := ha.exists_integral_multiple
  have hy' : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pole_order_bound hK (y : K)⁻¹
  refine ⟨n + 1, fun e he s hs => ?_⟩
  have h1 : y • b ∈ s := mem_valuationSubring_of_isIntegral_comap z.1 s hs hi
  have h2 : z.1.valuation ((y : K)⁻¹ * e) < 1 := by
    rw [map_mul]
    calc _ ≤ z.1.valuation (y : K)⁻¹ * z.1.valuation t ^ (n + 1) := by gcongr
      _ = (z.1.valuation (y : K)⁻¹ * z.1.valuation t ^ n) * z.1.valuation t := by rw [pow_succ, mul_assoc]
      _ ≤ z.1.valuation t := mul_le_of_le_one_left zero_le (hn z t ht)
      _ < 1 := ht.1
  have e1 : algebraMap K (Cl K) e * b = algebraMap K _ ((y : K)⁻¹ * e) * y • b := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply z.1 K (Cl K), ← mul_assoc, ← map_mul]
    congr 2
    show e = (y : K)⁻¹ * e * y
    field_simp
  rw [e1, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((s.valuation_le_one_iff _).2 h1)) (valuation_algebraMap_lt_one_of_below hs h2)
theorem smul_out_apply_of_fixed (H : Subgroup (GK K)) {b : Cl K} (hb : ∀ h ∈ H, h b = b) (g : GK K) (q : GK K ⧸ H) :
    (g • q).out b = g (q.out b) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
  have : g • q = QuotientGroup.mk (g * q.out) := by
    conv_lhs => rw [← q.out_eq]
    rfl
  rw [this, e, AlgEquiv.mul_apply, hb _ h.2, AlgEquiv.mul_apply]
theorem apply_sum_out_eq_sum_out (H : Subgroup (GK K)) [Fintype (GK K ⧸ H)] {b : Cl K} (hb : ∀ h ∈ H, h b = b) (g : GK K) :
    g (∑ q : GK K ⧸ H, q.out b) = ∑ q : GK K ⧸ H, q.out b := by
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) (fun q : GK K ⧸ H => q.out b)]
  exact Finset.sum_congr rfl fun q _ => (smul_out_apply_of_fixed H hb g q).symm
theorem below_comap_galois (σ : GK K) (s : ClosureValuationSubring K) : below (s.comap (σ : Cl K →+* Cl K)) = below s := by
  ext a
  show σ (algebraMap K _ a) ∈ s ↔ _
  rw [σ.commutes]; rfl
include hp in
theorem exists_integral_sum_out_not_lt_one [CharP K p] (hK : B.IsFunField ka K) (M : Finset (B.HPlace ka K)) (H : Subgroup (GK K)) [H.Normal]
    [Fintype (GK K ⧸ H)] (ho : IsOpen (H : Set (GK K))) (hI : ∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → i ∈ H) :
    ∃ b, (∀ h ∈ H, h b = b) ∧ (∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → b ∈ s) ∧
      ∀ x ∈ M, ∃ s : ClosureValuationSubring K, below s = x.1 ∧ ¬ s.valuation (∑ q : GK K ⧸ H, q.out b) < 1 := by
  have hb := base_holds ka K hK
  choose t ht using hb.1
  choose s0 hs0 using fun x : B.HPlace ka K => liftEx_holds K x.1
  have h1 : ∀ x ∈ M, ∃ b, (∀ h ∈ H, h b = b) ∧ (∀ s : ClosureValuationSubring K, below s = x.1 → b ∈ s) ∧
      ¬ (s0 x).valuation (∑ q : GK K ⧸ H, q.out b) < 1 ∧ ∀ z ∈ M, z ≠ x → ∀ s : ClosureValuationSubring K, below s = z.1 → s.valuation b < 1 := by
    intro x hx
    obtain ⟨b, b1, b2, b3⟩ := exists_fixed_integral_trace_valuation_not_lt_one (p := p) H ho (s0 x) (hI x hx _ (hs0 x))
    choose n hn using fun z => exists_pow_bound_valuation_mul_lt_one hK z _ (ht z) b
    obtain ⟨e, he⟩ := hb.2.2.2.2.2.2.2.1 M (fun z => if z = x then 1 else 0) t (M.sup n + 1 : ℕ) (fun V _ => ht V)
    simp only [zpow_natCast] at he
    have e1 : ∀ s : ClosureValuationSubring K, below s = x.1 → s.valuation (algebraMap K _ e) = 1 := fun s hs => by
      have := valuation_algebraMap_lt_one_of_below hs (lt_of_le_of_lt (he x hx) (pow_lt_one₀ zero_le (ht x).1 (Nat.succ_ne_zero _)))
      rw [if_pos rfl, map_sub, map_one] at this
      rw [← map_one s.valuation]
      exact Valuation.map_eq_of_sub_lt _ (by rwa [map_one])
    refine ⟨algebraMap K _ e * b, fun h hh => by rw [map_mul, h.commutes, b1 h hh], fun s hs => ?_, ?_, fun z hz hzx => hn z e ?_⟩
    · obtain ⟨g, rfl⟩ := PuncturedLineFrobeniusOrbits.placesOverConjugate_holds K (s0 x) s ((hs0 x).trans hs.symm)
      exact mul_mem ((ValuationSubring.valuation_le_one_iff _ _).1 (e1 _ hs).le) (b2 g.symm)
    · simp only [map_mul, AlgEquiv.commutes, ← Finset.mul_sum, e1 _ (hs0 x), one_mul]
      exact b3
    · have := he z hz
      rw [if_neg hzx, sub_zero] at this
      exact this.trans (pow_le_pow_right_of_le_one' (ht z).1.le ((Finset.le_sup hz).trans (Nat.le_succ _)))
  choose! b b1 b2 b3 b4 using h1
  refine ⟨∑ x ∈ M, b x, fun h hh => by rw [map_sum]; exact Finset.sum_congr rfl fun x hx => b1 x hx h hh,
    fun z hz s hs => sum_mem fun x hx => ?_, fun z hz => ⟨s0 z, hs0 z, fun h => b3 z hz ?_⟩⟩
  · by_cases h : z = x
    · exact b2 x hx s (h ▸ hs)
    · exact (s.valuation_le_one_iff _).1 (b4 x hx z hz h s hs).le
  · have : (s0 z).valuation (∑ q : GK K ⧸ H, q.out (∑ x ∈ M.erase z, b x)) < 1 := by
      simp only [map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun q _ => Valuation.map_sum_lt _ one_ne_zero fun x hx => ?_
      exact (valuation_comap_lt_one_iff₅ (q.out : Cl K →+* Cl K) _ _).1 (b4 x (Finset.mem_of_mem_erase hx) z hz
        (Finset.ne_of_mem_erase hx).symm _ ((below_comap_galois _ _).trans (hs0 z)))
    have h2 := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h this)
    simpa only [← Finset.add_sum_erase M b hz, map_add, Finset.sum_add_distrib, add_sub_cancel_right] using h2
include hp in
theorem exists_integral_trace_eq_one [CharP K p] (hK : B.IsFunField ka K) (M : Finset (B.HPlace ka K)) (H : Subgroup (GK K)) [H.Normal]
    [Fintype (GK K ⧸ H)] (ho : IsOpen (H : Set (GK K))) (hI : ∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → i ∈ H) :
    ∃ b, (∀ h ∈ H, h b = b) ∧ (∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → b ∈ s) ∧ ∑ q : GK K ⧸ H, q.out b = 1 := by
  obtain ⟨b, b1, b2, b3, b4⟩ : ∃ b, (∀ h ∈ H, h b = b) ∧ (∀ x ∈ M, ∀ s : ClosureValuationSubring K, below s = x.1 → b ∈ s) ∧
      (∀ x ∈ M, ∃ s : ClosureValuationSubring K, below s = x.1 ∧ ¬ s.valuation (∑ q : GK K ⧸ H, q.out b) < 1) ∧ ∑ q : GK K ⧸ H, q.out b ≠ 0 := by
    rcases M.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨b, b1, -, b3⟩ := exists_fixed_integral_trace_valuation_not_lt_one (p := p) H ho ⊤ (fun i hi => by
        have : i = 1 := AlgEquiv.ext fun a => by_contra fun h =>
          (valuation_lt_one_iff_inv_notMem₂ _ _).1 (hi.2 a trivial) (sub_ne_zero.2 h) trivial
        exact this ▸ H.one_mem)
      exact ⟨b, b1, by simp, by simp, fun h => b3 (by simp [h])⟩
    · obtain ⟨b, b1, b2, b3⟩ := exists_integral_sum_out_not_lt_one (p := p) hK M H ho hI
      obtain ⟨s, -, hs⟩ := b3 x hx
      exact ⟨b, b1, b2, b3, fun h => hs (by simp [h])⟩
  have hT := apply_sum_out_eq_sum_out H b1
  refine ⟨(∑ q : GK K ⧸ H, q.out b)⁻¹ * b, fun h hh => by rw [map_mul, map_inv₀, hT, b1 h hh], fun x hx s hs => ?_, ?_⟩
  · obtain ⟨s0, h0, h1⟩ := b3 x hx
    refine mul_mem ?_ (b2 x hx s hs)
    obtain ⟨g, rfl⟩ := PuncturedLineFrobeniusOrbits.placesOverConjugate_holds K s0 s (h0.trans hs.symm)
    show g.symm _ ∈ s0
    rw [map_inv₀, hT]
    exact by_contra fun h => h1 ((valuation_lt_one_iff_inv_notMem₂ _ _).2 fun _ => h)
  · simp only [map_mul, map_inv₀, hT, ← Finset.mul_sum]
    exact inv_mul_cancel₀ b4
end

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
