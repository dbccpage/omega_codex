import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.RightConvolution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace PoincareSeriesCoefficients


variable {p l : ℕ} {Ω C : Set (G k m)} {A : G k m → ℂ} {γ δ : GL (Fin m) k}

theorem mem_Q : γ ∈ Subgroup.closure {γ : GL (Fin m) k | IsUnipotentFromRow p γ} ↔ IsUnipotentFromRow p γ := by
  have M := (reductionTheory_matrix_holds k m).qs p
  exact ⟨fun h => Subgroup.closure_induction (fun _ h => h) M.1 (fun a b _ _ => M.2.1 a b) (fun a _ => M.2.2 a) h, fun h => Subgroup.subset_closure h⟩
def mk (p : ℕ) (γ : GL (Fin m) k) : RationalCosetSpace k m p := Quotient.mk _ γ
theorem mk_eq : mk p γ = mk p δ ↔ IsUnipotentFromRow p (δ * γ⁻¹) := Quotient.eq.trans (QuotientGroup.rightRel_apply.trans mem_Q)
@[simp] theorem mk_out (c : RationalCosetSpace k m p) : mk p c.out = c := c.out_eq
theorem out_mk (p) (γ : GL (Fin m) k) : ∃ δ, IsUnipotentFromRow p δ ∧ (mk p γ).out = δ * γ := ⟨(mk p γ).out * γ⁻¹, mk_eq.1 (mk_out _).symm, by simp⟩
theorem mk_mul (h : IsUnipotentFromRow p δ) : mk p (δ * γ) = mk p γ := (mk_eq.2 (by simpa using h)).symm

theorem partialMirabolic_mono {R : Type} [CommRing R] {g : GL (Fin m) R} (h : p ≤ l) (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow l g := fun a b e => hg a b (h.trans e)
theorem partialUnipotent_anti {R : Type} [CommRing R] {g : GL (Fin m) R} (h : p ≤ l) (hg : IsUnipotentTrivialColumns₂ l g) : IsUnipotentTrivialColumns₂ p g := ⟨hg.1, fun a b e => hg.2 a b (e.trans_le h)⟩
theorem scalarMatrix_unit_one {R : Type} [CommRing R] : (blockScalarDiagonal m (1 : Rˣ) : GL (Fin m) R) = 1 := Units.ext (by simp [Base.scalarMatrix_val₃])
theorem scalarMatrix_inv₃ {R : Type} [CommRing R] (c : Rˣ) : (blockScalarDiagonal m c⁻¹ : GL (Fin m) R) = (blockScalarDiagonal m c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Base.scalarMatrix_mul₅, inv_mul_cancel, scalarMatrix_unit_one])
theorem memScalarMulPartialMirabolic_of_partialMirabolic (h : IsUnipotentFromRow l γ) : MemScalarMulPartialMirabolic l γ := ⟨1, by rwa [scalarMatrix_unit_one, one_mul]⟩
theorem memScalarMulPartialMirabolic_mul (h : MemScalarMulPartialMirabolic l γ) (h' : MemScalarMulPartialMirabolic l δ) : MemScalarMulPartialMirabolic l (γ * δ) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, h'⟩ := h'
  refine ⟨c * d, ?_⟩
  have := ((reductionTheory_matrix_holds k m).qs l).2.1 _ _ h h'
  rwa [mul_assoc, ← mul_assoc γ, ← (Base.scalarMatrix_commute₃ d γ).eq, mul_assoc, ← mul_assoc, ← Base.scalarMatrix_mul₅] at this
theorem memScalarMulPartialMirabolic_inv (h : MemScalarMulPartialMirabolic l γ) : MemScalarMulPartialMirabolic l γ⁻¹ := by
  obtain ⟨c, h⟩ := h
  refine ⟨c⁻¹, ?_⟩
  have := ((reductionTheory_matrix_holds k m).qs l).2.2 _ h
  rwa [_root_.mul_inv_rev, ← scalarMatrix_inv₃, ← (Base.scalarMatrix_commute₃ _ _).eq] at this
theorem memScalarMulPartialMirabolic_mul_left_iff (h : MemScalarMulPartialMirabolic l δ) : MemScalarMulPartialMirabolic l (δ * γ) ↔ MemScalarMulPartialMirabolic l γ := ⟨fun e => by simpa using memScalarMulPartialMirabolic_mul (memScalarMulPartialMirabolic_inv h) e, memScalarMulPartialMirabolic_mul h⟩
theorem memScalarMulPartialMirabolic_mul_right_iff (h : MemScalarMulPartialMirabolic l δ) : MemScalarMulPartialMirabolic l (γ * δ) ↔ MemScalarMulPartialMirabolic l γ := ⟨fun e => by simpa using memScalarMulPartialMirabolic_mul e (memScalarMulPartialMirabolic_inv h), fun e => memScalarMulPartialMirabolic_mul e h⟩
theorem memScalarMulPartialMirabolic_top : MemScalarMulPartialMirabolic m γ := memScalarMulPartialMirabolic_of_partialMirabolic ((reductionTheory_matrix_holds k m).z0 γ).2.2.2.2.1
theorem memScalarMulPartialMirabolic_mono (h : p ≤ l) (e : MemScalarMulPartialMirabolic p γ) : MemScalarMulPartialMirabolic l γ := e.imp fun _ => partialMirabolic_mono h

def term (l : ℕ) (A : G k m → ℂ) (γ : GL (Fin m) k) (g : G k m) : ℂ := if MemScalarMulPartialMirabolic l γ then A (rat γ * g) else 0
theorem term_mk (h : IsInvariantRationalUnipotentFromRow p A) (hl : p ≤ l) (g) : term l A (mk p γ).out g = term l A γ g := by
  obtain ⟨δ, hδ, e⟩ := out_mk p γ
  simp only [e, term, memScalarMulPartialMirabolic_mul_left_iff (memScalarMulPartialMirabolic_of_partialMirabolic (partialMirabolic_mono hl hδ)), map_mul, mul_assoc, h δ _ hδ]
theorem term_ne {g} (h : term l A γ g ≠ 0) : A (rat γ * g) ≠ 0 := fun e => h (by simp [term, e])
theorem term_cont (h : Continuous A) : Continuous (term l A γ) := by
  unfold term; split_ifs; exacts [h.comp (continuous_const_mul _), continuous_const]

theorem fin (h : Depth p Ω A) (hC : IsCompact C) : {γ : RationalCosetSpace k m p | ∃ g ∈ C, A (rat γ.out * g) ≠ 0}.Finite := by
  refine ((RamanujanBound.Change.finite_moves hC h.2.2.1).image (mk p)).subset ?_
  rintro c ⟨g, hg, e⟩
  obtain ⟨δ, hδ, e⟩ := h.2.2.2.2 _ e
  exact ⟨δ * c.out, ⟨g, hg, by rwa [map_mul, mul_assoc]⟩, by rw [mk_mul hδ, mk_out]⟩

theorem ser_eq (h : Depth p Ω A) (hC : IsCompact C) : ∃ T : Finset (RationalCosetSpace k m p), ∀ T' ⊇ T, ∀ l, ∀ g ∈ C, ser p l A g = ∑ c ∈ T', term l A c.out g :=
  ⟨(fin h hC).toFinset, fun _ e _ g hg => finsum_eq_sum_of_support_subset _ fun _ hc => e ((fin h hC).mem_toFinset.2 ⟨g, hg, term_ne hc⟩)⟩

theorem ser_cont (h : Depth p Ω A) : Continuous (ser p l A) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨T, e⟩ := ser_eq h hC
  exact (continuous_finsetSum T fun c _ => term_cont (l := l) (γ := c.out) h.1).continuousAt.congr (mem_of_superset hg fun x hx => (e T subset_rfl l x hx).symm)

theorem ser_inv (h : IsInvariantRationalUnipotentFromRow p A) (hl : p ≤ l) (hγ : MemScalarMulPartialMirabolic l γ) (g) : ser p l A (rat γ * g) = ser p l A g := by
  have e (γ δ : GL (Fin m) k) : mk p ((mk p δ).out * γ) = mk p (δ * γ) := by
    obtain ⟨η, hη, e⟩ := out_mk p δ
    rw [e, mul_assoc, mk_mul hη]
  refine finsum_eq_of_bijective (fun c => mk p (c.out * γ)) (Function.bijective_iff_has_inverse.2
    ⟨fun c => mk p (c.out * γ⁻¹), fun c => by simp [e], fun c => by simp [e]⟩) fun c => Eq.trans ?_ (term_mk h hl g).symm
  simp only [term, memScalarMulPartialMirabolic_mul_right_iff hγ, map_mul, mul_assoc]

theorem ser_le (h : Depth p Ω A) (g) : ‖ser p l A g‖ₑ ≤ ∑' c : RationalCosetSpace k m p, ‖term l A c.out g‖ₑ := by
  obtain ⟨T, e⟩ := ser_eq h (isCompact_singleton (x := g))
  rw [e T subset_rfl l g rfl]
  exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum T)

theorem ser_le' (h : Depth p Ω A) (g) : ‖ser p l A g‖ₑ ≤ ∑' c : RationalCosetSpace k m p, ‖A (rat c.out * g)‖ₑ :=
  (ser_le h g).trans (ENNReal.tsum_le_tsum fun c => by unfold term; split_ifs <;> simp)

theorem tsum_le (h : Depth p Ω A) {B : ℝ} (hB : ∀ g, ‖A g‖ ≤ B) (g) : ∑' c : RationalCosetSpace k m p, ‖A (rat c.out * g)‖ₑ ≤
    .ofReal B * ∑' γ, (Ω ∩ Function.support A).indicator 1 (rat γ * g) := by
  have (c : RationalCosetSpace k m p) : ∃ γ, mk p γ = c ∧ ‖A (rat c.out * g)‖ₑ ≤ .ofReal B * (Ω ∩ Function.support A).indicator 1 (rat γ * g) := by
    by_cases e : A (rat c.out * g) = 0
    · exact ⟨c.out, mk_out c, by simp [e]⟩
    obtain ⟨δ, hδ, e'⟩ := h.2.2.2.2 _ e
    refine ⟨δ * c.out, by rw [mk_mul hδ, mk_out], ?_⟩
    rw [map_mul, mul_assoc, Set.indicator_of_mem (Set.mem_inter e' (by rwa [Function.mem_support, h.2.1 _ _ hδ])), Pi.one_apply, mul_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB _)
  choose s hs e using this
  rw [← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum e).trans (ENNReal.tsum_comp_le_tsum_of_injective (Function.LeftInverse.injective hs)
    fun γ => .ofReal B * (Ω ∩ Function.support A).indicator 1 (rat γ * g))

theorem mult (hΩ : IsCompact Ω) : ∃ N : ℕ, ∀ g, ∑' γ, Ω.indicator (1 : G k m → ℝ≥0∞) (rat γ * g) ≤ N := by
  obtain ⟨N, h⟩ := RamanujanBound.Change.exists_multiplicity hΩ
  refine ⟨N, fun g => ?_⟩
  have := tsum_subtype {γ : GL (Fin m) k | rat γ * g ∈ Ω} fun _ => (1 : ℝ≥0∞)
  rw [ENNReal.tsum_set_one] at this
  refine le_trans (le_of_eq this.symm) ?_
  exact_mod_cast h g

theorem bound (Ω : Set (G k m)) : ∃ C : ℝ, ∀ p A (B : ℝ), Depth p Ω A → (∀ g, ‖A g‖ ≤ B) →
    ModulusSumsBounded p A (.ofReal (C * B)) ∧ Arcs.n2 (ser p m A) ^ 2 ≤ .ofReal (C * B ^ 2) * Measure.haar (Ω ∩ Function.support A) := by
  by_cases hΩ : IsCompact Ω
  swap
  · exact ⟨0, fun _ _ _ h => (hΩ h.2.2.1).elim⟩
  obtain ⟨N, hN⟩ := mult hΩ
  refine ⟨N, fun p A B h hB => ?_⟩
  have sb : ModulusSumsBounded p A (.ofReal (N * B)) := fun g => (tsum_le h hB g).trans <| by
    rw [ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast, mul_comm]
    refine mul_le_mul_left (le_trans (ENNReal.tsum_le_tsum fun γ => ?_) (hN g)) _
    exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le) _
  have hm : MeasurableSet (Ω ∩ Function.support A) := hΩ.measurableSet.inter h.1.isOpen_support.measurableSet
  refine ⟨sb, ?_⟩
  rw [Cv.n2_sq (ser_cont h), ← lintegral_indicator_one hm, ← RamanujanBound.Change.lintegral_unfold (measurable_one.indicator hm),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  simp only []
  rw [pow_two, pow_two, ← mul_assoc, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul' ((ser_le' h g).trans (sb g)) ((ser_le' h g).trans (tsum_le h hB g))

theorem bc (h : Depth p Ω A) : Arcs.Bc A := by
  obtain ⟨B, hB⟩ := h.2.2.1.exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨h.1, max B 0, fun g => ?_⟩
  by_cases e : A g = 0
  · simp [e]
  obtain ⟨δ, hδ, e⟩ := h.2.2.2.2 _ e
  exact le_max_of_le_left (h.2.1 _ _ hδ ▸ hB _ e)

theorem boundedContinuous_poincareSeries (h : Depth p Ω A) : Arcs.Bc (ser p l A) := by
  obtain ⟨-, B, hB⟩ := bc h
  obtain ⟨C, hC⟩ := bound Ω
  refine ⟨ser_cont h, max (C * B) 0, fun g => ?_⟩
  have := (ser_le' (l := l) h g).trans ((hC p A B h hB).1 g)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff'] at this
  exact le_max_iff.2 this

end PoincareSeriesCoefficients
end GeneralLinearForms.Steinberg
