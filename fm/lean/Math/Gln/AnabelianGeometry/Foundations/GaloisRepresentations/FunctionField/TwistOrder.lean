import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.Poles
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.PadicComplexIsomorphism
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.TwistOrder
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation LFunctionPoleBound
theorem pack (pk : BoundedSeparatedVectorsPacking) {I X : Type} [Fintype X] (v : I → X → ℂ) (tw : I → I → Prop) {C b t : ℝ} (b0 : 0 ≤ b) (ht : 2 * b + 1 ≤ t) (h0 : ∀ i, ∑ x, ‖v i x‖ ^ 2 ≤ C)
    (h1 : ∀ i, tw i i) (h2 : ∀ i j, tw i j → v i = v j) (h3 : ∀ i j, ∃ m : ℕ, ‖∑ x, v i x * star (v j x) - m * (t ^ 2 : ℝ)‖ ≤ b * t ∧ (m = 0 ↔ ¬ tw i j)) :
    (Set.range v).Finite ∧ ∀ i j, v i = v j → tw i j := by
  have s : ∀ i, t ^ 2 - b * t ≤ (∑ x, v i x * star (v i x)).re := fun i => by
    obtain ⟨m, a, c⟩ := h3 i i
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero fun k => c.1 k (h1 i)
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans a)).1
    rw [Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at this
    nlinarith [sq_nonneg t]
  have d : ∀ i j, ¬ tw i j → 1 ≤ ∑ x, ‖v i x - v j x‖ ^ 2 := fun i j k => by
    obtain ⟨m, a, c⟩ := h3 i j
    rw [c.2 k, Nat.cast_zero, zero_mul, sub_zero] at a
    have := (Complex.re_le_norm _).trans a
    have e : ∑ x, ‖v i x - v j x‖ ^ 2 = (∑ x, v i x * star (v i x)).re + (∑ x, v j x * star (v j x)).re - 2 * (∑ x, v i x * star (v j x)).re := by
      simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    nlinarith [s i, s j]
  refine ⟨Set.finite_coe_iff.1 (pk X (Set.range v) Subtype.val C ?_ ?_), fun i j e => by_contra fun k => ?_⟩
  · rintro ⟨_, i, rfl⟩; exact h0 i
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ k
    exact d i j fun c => k (Subtype.ext (h2 i j c))
  · have := d i j k
    simp [e] at this
    linarith
theorem reps {I Y : Type} (f : I → Y) (h : (Set.range f).Finite) : ∃ (n : ℕ) (τ : Fin n → I), ∀ i, ∃ j, f i = f (τ j) := by
  obtain ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin _ h.to_subtype
  exact ⟨n, fun j => (e.symm j).2.choose, fun i => ⟨e ⟨_, i, rfl⟩, by rw [(e.symm _).2.choose_spec, e.symm_apply_apply]⟩⟩
theorem nonempty_ringHom_padicAlgClosure_complex (l : ℕ) [Fact l.Prime] : Nonempty (ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, -⟩ := padic_complex_isomorphism_holds l (IsAlgClosed.lift (R := ℚ) (S := HR.Qb)).toRingHom (IsAlgClosed.lift (R := ℚ) (S := HR.Qb)).toRingHom
  exact ⟨e.toRingHom⟩
variable {l p d f : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {σ τ : Gal K l d} {S : Finset (P ka K)}
  {A A' : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} {io : ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ}
theorem ip (V : P ka K) (h : ∀ a ∈ A' V, ‖io a‖ = 1) (n : ℕ) : io (psm (A.mul A'.inv V) n) = io (psm (A V) n) * star (io (psm (A' V) n)) := by
  have e : psm (A.mul A'.inv V) n = psm (A V) n * psm (A'.inv V) n := by
    simp only [psm, Sat.mul, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  rw [e, map_mul]; congr 1
  refine Eq.trans ?_ (map_psm ((starRingEnd ℂ).comp io) _ _).symm
  rw [map_psm, Sat.inv, Multiset.map_map]
  exact congrArg (psm · n) (Multiset.map_congr rfl fun a ha => (map_inv₀ io a).trans (Complex.inv_eq_conj (h a ha)))
theorem ord (hB : IsFunctionFieldCharPrimeToEll l p ka K) {V : P ka K} {M : ℕ} (h : σ.HasFrobeniusRootsAt V (A V)) (h' : τ.HasFrobeniusRootsAt V (A' V)) (e : ∀ g, (σ.ρ g).val.det ^ M = 1) (e' : ∀ g, (τ.ρ g).val.det ^ M = 1)
    {c} (t : A V = A'.tw c V) : c ^ (V.deg * d * M) = 1 := by
  have := congrArg (fun a => a.prod ^ M) t
  simp only [Sat.tw] at this
  rw [Multiset.prod_map_mul (g := fun x => x), Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', card_eq_of_trivialZeroRoots hB h', mul_pow] at this
  rw [(iv_and_eq_charpoly_roots_of_rt hB h).2, (iv_and_eq_charpoly_roots_of_rt hB h').2, ← Matrix.det_eq_prod_roots_charpoly, ← Matrix.det_eq_prod_roots_charpoly, e, e', mul_one] at this
  rw [pow_mul, pow_mul, ← this]
end PadicSections.G.PurityGeneralLinear.TwistOrder
