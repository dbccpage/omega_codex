import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PolarDivisor
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Points
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.IndexAndDegree
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_riemannRoch_space_le_of_mul_stable [Finite ka] (hF : B.IsFunField ka K) {T : Finset (P ka K)} {t : K} (t0 : t ≠ 0) (ht : ∀ V : P ka K, t ∈ V.1 ↔ V ∉ T) {D : B.HDiv ka K} (h1 : 1 ≤ D.deg)
    (hD : ∀ (j : ℕ) a, a ∈ B.LSp (j • D) ↔ ∀ V : P ka K, V.1.valuation a ≤ if V ∈ T then V.1.valuation t ^ j else 1) :
    ∃ j₀ : ℕ, ∀ N : Submodule ka K, (∀ a ∈ N, t * a ∈ N) → B.LSp (j₀ • D) ≤ N → ∀ j : ℕ, B.LSp (j • D) ≤ N := by
  have fd := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.1
  obtain ⟨g, c, h⟩ := riemann_roch_large_degree₂ hF
  have mono : Monotone fun j : ℕ => B.LSp (j • D) := fun i j ij a ha => (hD j a).2 fun V => ((hD i a).1 ha V).trans (by
    split_ifs with q
    · exact pow_le_pow_right₀ (not_le.1 fun e => (ht V).1 ((V.1.valuation_le_one_iff _).1 e) q).le ij
    · exact le_rfl)
  have inj : Function.Injective (LinearMap.mulLeft ka t) := mul_right_injective₀ t0
  have rk : ∀ U : Submodule ka K, Module.finrank ka (U.map (LinearMap.mulLeft ka t)) = Module.finrank ka U := fun U => (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm
  have dm : ∀ j : ℕ, c < j → (Module.finrank ka (B.LSp (j • D)) : ℤ) = j * D.deg + 1 - g := fun j hj => by
    rw [h, divisor_deg_nsmul₃]
    rw [divisor_deg_nsmul₃]
    exact hj.trans_le (le_mul_of_one_le_right (by positivity) h1)
  have step : ∀ j : ℕ, c < j → (B.LSp ((j + 1) • D)).map (LinearMap.mulLeft ka t) ⊔ B.LSp ((j + 1) • D) = B.LSp ((j + 2) • D) := fun j hj => by
    refine Submodule.eq_of_le_of_finrank_le (sup_le ?_ (mono (by omega))) ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine (hD _ _).2 fun V => ?_
      have := (hD _ _).1 ha V
      rw [LinearMap.mulLeft_apply, map_mul]
      split_ifs at this ⊢ with q
      · rw [pow_succ']; gcongr
      · exact mul_le_one' ((V.1.valuation_le_one_iff _).2 ((ht V).2 q)) this
    · have e1 := Submodule.finrank_sup_add_finrank_inf_eq ((B.LSp ((j + 1) • D)).map (LinearMap.mulLeft ka t)) (B.LSp ((j + 1) • D))
      have e2 : (B.LSp ((j + 1) • D)).map (LinearMap.mulLeft ka t) ⊓ B.LSp ((j + 1) • D) ≤ (B.LSp (j • D)).map (LinearMap.mulLeft ka t) := by
        rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
        refine ⟨a, (hD _ _).2 fun V => ?_, rfl⟩
        have p1 := (hD _ _).1 ha V
        have p2 := (hD _ _).1 hb V
        split_ifs at p1 p2 ⊢ with q
        · rw [LinearMap.mulLeft_apply, map_mul, pow_succ'] at p2
          exact le_of_mul_le_mul_left p2 (zero_lt_iff.2 (by simpa using t0))
        · exact p1
      have e3 := Submodule.finrank_mono e2
      rw [rk] at e1 e3
      have a0 := dm j hj
      have a1 := dm (j + 1) (by omega)
      have a2 := dm (j + 2) (by omega)
      push_cast at a1 a2
      zify at e1 e3 ⊢
      linarith
  refine ⟨c.natAbs + 1 + 1, fun N tN hN j => (mono (show j ≤ c.natAbs + 1 + j + 1 by omega)).trans ?_⟩
  induction j with
  | zero => exact hN
  | succ j ih =>
    show B.LSp ((c.natAbs + 1 + j + 2) • D) ≤ N
    rw [← step _ (by omega)]
    refine sup_le ?_ ih
    rintro _ ⟨a, ha, rfl⟩
    exact tN a (ih ha)

def PolynomialSpan (ka : Type) [Field ka] [Algebra ka K] (t : K) {ρ : ℕ} (ω : Fin ρ → K) : Submodule ka K where
  carrier := {a | ∃ f : Fin ρ → ka[X], a = ∑ i, aeval t (f i) * ω i}
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by simp [add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨c • f, by simp [Finset.smul_sum]⟩

def PlaceSubalgebra₂ (V : P ka K) : Subalgebra ka K := { V.1.toSubring with algebraMap_mem' := V.2.1 }

theorem affineRingBasis_of_constantExtension : E0 → E1 → AffineRingFree := by
  intro hE hE1 ka K _ _ _ C _ S T h hT
  have := h.2.2.1
  have hF := h.2.2.2.1
  have ne := places_finset_nonempty h hT
  obtain ⟨t, ht⟩ := exists_poles_exactly_on_finset hF T
  obtain ⟨D, D1, D0, D2, hD⟩ := exists_poleDivisor_mem_riemannRochSpace_iff hF ne ht
  have tr : Transcendental ka t := fun q => by
    obtain ⟨c, rfl⟩ := hF.2.2 t q
    exact (ht _).1 (ne.choose.2.1 c) ne.choose_spec
  obtain ⟨j₀, hj⟩ := exists_riemannRoch_space_le_of_mul_stable hF (t := t) (fun e => tr (e ▸ isAlgebraic_zero)) ht D2 hD
  have := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.1 (j₀ • D)
  obtain ⟨ρ, ω, w1, w2, w3⟩ := exists_polynomial_basis tr (B.LSp (j₀ • D))
  have w4 := hj (PolynomialSpan ka t ω) (by
    rintro _ ⟨f, rfl⟩
    exact ⟨fun i => Polynomial.X * f i, by simp [Finset.mul_sum, mul_assoc]⟩) w2
  refine ⟨t, ρ, ω, ht, fun X hX a => ?_⟩
  obtain ⟨-, -, -, -, li, bl, -⟩ := hE ka K X ℚ 1 hX le_rfl
  have := hX.1
  rw [mem_ar_iff_not_oT]
  refine ⟨fun ha => existsUnique_of_exists_of_unique ?_ fun f f' e e' => ?_, fun ⟨f, e, _⟩ V hV => ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_riemannRoch_space_of_le hX.2.2.1 _ a ha
    obtain ⟨D', p1, -, p2⟩ := (hE1 ka K X ℚ 1 hX le_rfl).1 (j • D)
    have := hj D' (fun V ⟨x, hx, o⟩ => by
      rw [p1 x V o, Finsupp.smul_apply, nsmul_eq_mul]; exact le_mul_of_one_le_right (by positivity) (D1 x hx)) fun V => by
      obtain ⟨x, o, -⟩ := (bl V).1
      rw [p1 x V o, Finsupp.smul_apply]; exact nsmul_nonneg (D0 x) j
    rw [p2] at this
    refine (Submodule.span_le (p := PolynomialSpan X.kb (algebraMap K X.L t) fun i => algebraMap K X.L (ω i))).2 ?_ this
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨f, rfl⟩ := w4 j hb
    refine ⟨fun i => (f i).map (algebraMap ka X.kb), ?_⟩
    have e : (algebraMap X.kb X.L).comp (algebraMap ka X.kb) = (algebraMap K X.L).comp (algebraMap ka K) := RingHom.ext hX.2.2.2.2.1
    simp only [map_sum, map_mul, aeval_def, eval₂_map, e, hom_eval₂]
  · refine sub_eq_zero.1 (eq_zero_of_sum_aeval_mul_eq_zero (t := algebraMap K X.L t) (ω := fun i => algebraMap K X.L (ω i)) (by simpa using li _ _ w3) _ ?_)
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, ← e, ← e', sub_self]
  · obtain ⟨x, o, -⟩ := (bl V).1
    have hx : x ∉ T := fun q => hV ⟨x, q, o⟩
    have up : ∀ b ∈ x.1, algebraMap K X.L b ∈ V.1 := fun b hb => by rw [← o] at hb; exact hb
    rw [e]
    refine sum_mem fun i _ => mul_mem ?_ (up _ (w1 (PlaceSubalgebra₂ x) ((ht x).2 hx) (fun b hb => ?_) i))
    · exact Algebra.adjoin_le (S := PlaceSubalgebra₂ V) (Set.singleton_subset_iff.2 (up _ ((ht x).2 hx))) (aeval_mem_adjoin_singleton _ _)
    · have := (hD _ _).1 hb x
      rw [if_neg hx] at this
      exact (x.1.valuation_le_one_iff _).1 this

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
