import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Main

open NumberField Filter RamanujanSelberg Polynomial
open GeneralLinearForms.Link hiding normalised
open scoped ComplexConjugate

namespace GeneralLinearForms.MainStatements₂.Varieties
open Variety
variable {K : Type} [Field K] [NumberField K]

theorem scale_norm (α : Pl K → ℕ → Multiset ℂ) (i : ℕ) (v : Pl K) : (normalised α i v).map ((√(q v) : ℂ) ^ i * ·) = α v i := by
  rw [normalised, Multiset.map_map]
  refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
  have := Var.sqrt_ne v
  simp only [Function.comp, q, id] at this ⊢
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero _ this)]

theorem weil (X : Variety K) : ∃ α, X.Counts α := by
  obtain ⟨_, _, _, _, -, h⟩ := varietiesAreParameters
  exact (h K _ _ _ (Var.smooth X)).1

theorem pure_unique {ℓ d : ℕ} [Fact ℓ.Prime] {j} {r : Recip.Adic K ℓ d} {w a a'} (h : Recip.PureOf j r w a) (h' : Recip.PureOf j r w a') : a =ᶠ[cofinite] a' := by
  filter_upwards [h.2, h'.2] with v h h'
  obtain ⟨s, e⟩ := Recip.charpoly r v
  have := congrArg (fun f => f.roots.map j) ((e _ h).symm.trans (e _ h'))
  simp only [Recip.monic_map, roots_multiset_prod_X_sub_C] at this
  exact Reciprocity.ArithmeticRepresentations₂.Weighted.weighted_inj (w := w) (show Recip.weighted w a v = Recip.weighted w a' v by simpa using this)

theorem inDegree (X : Variety K) (α) (c : X.Counts α) (i) (l : i ≤ 2 * X.d) : InDegree X α i := by
  have s := Var.smooth X
  have H (ℓ : ℕ) [Fact ℓ.Prime] := Reciprocity.ArithmeticRepresentations₂.cohomologies K ℓ _ _ _ s
  refine ⟨fun α' c' => ?_, fun τ => ?_, ?_, fun ℓ _ j₀ b V h => ((H ℓ).2 j₀ b V h i l).imp_right fun k => k α c, (Reciprocity.galoisSide K).1 _ _ _ s α c i l⟩
  · obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv 2
    obtain ⟨⟨b, V, -, h⟩, k⟩ := H 2
    have k := (k j b V (h j) i l).2
    filter_upwards [pure_unique (a := normalised α' i) (a' := normalised α i) (k α' c' j).1 (k α c j).1] with v e
    rw [← scale_norm α, ← e, scale_norm]
  · have := (varietiesBetti K _ _ _ s α c i l τ).2
    cases i <;> exact this
  · obtain ⟨h, b, E, P, _, e, r⟩ := varietiesAreAlgebraic K _ _ _ s α c i l
    obtain ⟨f, h⟩ := h.choice
    refine ⟨b, f, h.mono fun v h => h.trans ?_, fun ℓ _ => ?_⟩
    · rw [← scale_norm α]
      simp only [FiniteCoverTheory.Statement.polynomial, monic, normalised, Multiset.map_map]
      rfl
    · let μ : E →ₐ[ℚ] PadicAlgCl ℓ := IsAlgClosed.lift
      obtain ⟨r, k⟩ := r ℓ μ.toRingHom
      refine ⟨r, ?_⟩
      filter_upwards [h, e, k] with v h e k
      have : P v = (f v).map (Int.castRingHom E) := map_injective _ E.subtype.injective (by
        rw [e, ← h, Polynomial.map_map]; exact congrArg (Polynomial.map · _) (RingHom.ext_int _ _))
      rw [this, Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)] at k
      exact k

theorem geometric {ℓ n : ℕ} [Fact ℓ.Prime] {r : Recip.Adic K ℓ n} : FromGeometry r → Arithmetic r ∧ ∃ w, ∀ j, ∃ a, Recip.PureOf j r w a :=
  fun ⟨X, j, b, H, i, m, t, h⟩ => ((Reciprocity.galoisSide K).2 ℓ).2.2.2.2.2 n r ⟨_, _, _, j, b, H, i, m, t, Var.smooth X, h⟩

theorem hodgeTheorem (X : Variety K) (τ) (j) (l : j ≤ 2 * X.d) : FiniteDimensional ℂ (DeRham.cohomology (X.cone τ) j) ∧ (DeRham.cohomology (X.cone τ) j = ⨆ a, DeRham.piece (X.cone τ) j a) ∧
    betti X τ j = ∑ a ∈ Finset.range (j + 1), hodge X τ j a ∧ ∀ a ≤ j, hodge X τ j (j - a) = hodge X τ j a := by
  obtain ⟨α, c⟩ := weil X
  obtain ⟨x, y, z⟩ := (varietiesBetti K _ _ _ (Var.smooth X) α c j l τ).1
  have := (GeneralLinearForms.DeRham.s_forms _ (coneAt X.S τ) j fun h => h.1 rfl).2.2.1
  cases j <;> exact ⟨x, y, z, this⟩

theorem law (J : Type) [Fintype J] (a : J → Pl K → Multiset ℂ) (h : ∀ i, OfVariety (a i)) : ∃ (n : J → ℕ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))), CompactSpace Γ ∧
    ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = a i v) ∧ Equidistributed g := by
  obtain ⟨n, Γ, c, g, e, q⟩ := ST.joinLawAt K J a fun i => let ⟨X, α, j, c, l, e⟩ := h i; ⟨_, _, _, α, j, Var.smooth X, c, l, e⟩
  exact ⟨n, Γ, c, g, e, q.1, q.2⟩

theorem counts (ra : ∀ π : CuspidalRep K, Ramanujan π) (fo : Foundations K) {X : Variety K} {P} (h : X.IsAutomorphic P) {α} (c : X.Counts α) (i) (l : i ≤ 2 * X.d) :
    (P i).roots =ᶠ[cofinite] normalised α i := by
  let β (v : Pl K) (j : ℕ) : Multiset ℂ := if j ≤ 2 * X.d then ((P j).roots v).map ((√(q v) : ℂ) ^ j * ·) else 0
  have u (j) : ∀ᶠ v in cofinite, ∀ z ∈ (P j).roots v, ‖z‖ = 1 := by
    classical
    filter_upwards [(eventually_all_finset (P j).toFinset).2 fun π _ => (fo.invariants π).unramified] with v h z m
    obtain ⟨π, a, b⟩ := Multiset.mem_bind.1 m
    exact (ra π).unramified v (h π (Multiset.mem_toFinset.2 a)).1 z b
  have cβ : X.Counts β := by
    filter_upwards [h.count, (eventually_all_finset (Finset.range (2 * X.d + 1))).2 fun j _ => u j] with v h u
    refine ⟨fun j a m => ?_, fun F _ _ φ m k n => (h F φ m k n).trans (Finset.sum_congr rfl fun j hj => ?_)⟩
    · simp only [β] at m
      split_ifs at m with hj
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 m
        rw [norm_mul, u j (Finset.mem_range.2 (by omega)) z hz, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm, pow_mul,
          Real.sq_sqrt (Reciprocity.q_pos v).le, q]
      · simp at m
    · simp only [β, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), powerSum, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, mul_assoc, pow_mul]
  filter_upwards [(inDegree X α c i l).unique β cβ] with v e
  simp only [β, ite_eq_left l] at e
  exact Multiset.map_injective (mul_right_injective₀ (pow_ne_zero i (Var.sqrt_ne v))) (e.trans (scale_norm α i v).symm)

end GeneralLinearForms.MainStatements₂.Varieties
