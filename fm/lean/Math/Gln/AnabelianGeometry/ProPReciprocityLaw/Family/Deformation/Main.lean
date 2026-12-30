import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Deformation.Polar

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Finset Module

namespace Deformation

variable {g : ℕ} {k : Type} [Field k] {θ q : Level g 16 → k} {u : Level g (2 * 16) → k}
  {B : Level g 16 → Level g 16 → k} {κ χ : Fin g → ZMod 2}

theorem block_eq_sum (T : Level g 16 → Level g 16 → k) (a b : Fin g → ℤ) {s t : Fin g → ℤ}
    (hs : s = a + b) (ht : t = a - b) (hκ : toLevel 2 s = κ) :
    block T κ χ (toLevel _ s) (toLevel _ t) =
      ∑ η, charSign χ η * T (toLevel 16 a + shift 16 8 η) (toLevel 16 b + shift 16 8 η) := by
  subst hs ht hκ
  exact block_toLevel ..

theorem exists_indices {s t : Level g (2 * 16)} (hs : parity s = κ) (ht : parity t = κ) :
    ∃ a b, s = toLevel _ (a + b) ∧ t = toLevel _ (a - b) ∧ toLevel 2 (a + b) = κ := by
  obtain ⟨a, b, rfl, rfl⟩ := exists_add_sub (hs.trans ht.symm)
  exact ⟨a, b, rfl, rfl, by rwa [parity_toLevel (by decide)] at hs⟩

theorem exists_half {a b c d : Fin g → ℤ} (h : toLevel 2 (a + b) = κ) (h' : toLevel 2 (c + d) = κ) :
    ∃ m, a + b + c + d = m + m := by
  obtain ⟨m, hm⟩ := toLevel_eq_iff.1 (h.trans h'.symm)
  exact ⟨c + d + m, by rw [hm]; abel⟩

theorem sum_charSign_mul_sum (f : (Fin g → ZMod 2) → (Fin g → ZMod 2) → k)
    (h : (Fin g → ZMod 2) → k) : ∑ ε, charSign χ ε * ∑ η, f (ε + η) η * h η =
      ∑ η, (∑ ε, charSign χ ε * f ε η) * (charSign χ η * h η) := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun η _ => Fintype.sum_equiv (Equiv.addRight η) _ _ fun ε => ?_
  simp only [Equiv.coe_addRight, charSign_add_right]
  linear_combination -(charSign χ ε * f (ε + η) η * h η) * charSign_mul_self (R := k) χ η

theorem sum_hadamardSum (T T' : Level g 16 → Level g 16 → k) {a b c d m : Fin g → ℤ}
    (hκ : toLevel 2 (a + b) = κ) (h : a + b + c + d = m + m) :
    ∑ ε, charSign χ ε * hadamardSum T T' (toLevel 16 b + shift 16 8 ε) (toLevel 16 c) (toLevel 16 d)
      (toLevel 16 m + shift 16 8 ε) = block T κ χ (toLevel _ (a + b)) (toLevel _ (c + d)) *
        block T' κ χ (toLevel _ (a - b)) (toLevel _ (c - d)) := by
  rw [block_eq_sum T m (m - c - d) (by linear_combination h) (by ring) hκ,
    block_eq_sum T' (m - b - d) (m - b - c) (by linear_combination h) (by ring)
      (.trans (toLevel_eq_iff.2 ⟨-b, by abel⟩) hκ), mul_sum, ← sum_charSign_mul_sum]
  refine sum_congr rfl fun ε _ => congrArg _ ?_
  rw [hadamardSum, pairSum_apply]
  refine sum_congr rfl fun η _ => ?_
  simp only [toLevel_sub, shift_add (n := 16) (k := 8) rfl]
  congr 2 <;> abel

theorem IsPolar.wedge_eq_zero (hB : IsPolar θ q 0) (hu : IsLift θ u) (h2 : (2 : k) ≠ 0) :
    wedge q θ = 0 := by
  have h0 (b c d m) : hadamardSum (wedge q θ) (square θ) b c d m = 0 := by
    simpa [pairSum, h2] using hB.identity (m + m - b - c - d) b c d m (by ring)
  refine eq_of_block_eq h2.isUnit ?_
  ext κ χ s t
  by_cases hst : parity s = κ ∧ parity t = κ
  swap
  · rw [block_eq_zero (h := hst), block_eq_zero (h := hst)]
  obtain ⟨r, hr⟩ := hu.exists_ne_zero κ χ
  have hκ : parity r = κ := by_contra fun h => hr (ite_eq_right h)
  obtain ⟨a, b, hs, hab, hκ₁⟩ := exists_indices hst.1 hκ
  obtain ⟨c, d, ht, hcd, hκ₂⟩ := exists_indices hst.2 hκ
  obtain ⟨m, hm⟩ := exists_half hκ₁ hκ₂
  have := sum_hadamardSum (χ := χ) (wedge q θ) (square θ) hκ₁ hm
  rw [← hs, ← ht, ← hab, ← hcd, hu.block_eq] at this
  rw [show block (0 : Level g 16 → Level g 16 → k) κ χ s t = 0 by simp [block]]
  simpa [h0, hr] using this

theorem IsPolar.odd_part (hB : IsPolar θ q B) (h2 : (2 : k) ≠ 0) (hθ : ∀ a, θ (-a) = θ a)
    (a : Level g 16) {b c d m : Level g 16} (h : a + b + c + d = m + m) :
    hadamardSum (wedge q θ) (square θ) b c d m - hadamardSum (wedge q θ) (square θ) b (-c) d (m - c) =
      ∑ η, symmetricProduct (B (c + shift 16 8 η)) θ (a + shift 16 8 η) (b + shift 16 8 η) *
        θ (d + shift 16 8 η) := by
  refine mul_left_cancel₀ h2 ?_
  rw [mul_sub, ← hB.identity a b c d m h, ← hB.identity a b (-c) d (m - c) (by linear_combination h)]
  simp only [pairSum_apply, square, symmetricProduct, neg_add_shift, hθ, hB.odd, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun η _ => ?_
  rw [hB.comm (c + _) (a + _), hB.comm (c + _) (b + _)]
  ring

theorem IsPolar.exists_sum_block_eq (hB : IsPolar θ q B) (hu : IsLift θ u) (h2 : (2 : k) ≠ 0)
    (hθ : ∀ a, θ (-a) = θ a) {c d : Fin g → ℤ} (hκ : toLevel 2 (c + d) = κ) (s : Level g (2 * 16)) :
    ∃ r, ∀ t, ∑ η, block (symmetricProduct (B (toLevel 16 c + shift 16 8 η)) θ) κ χ s t *
      (charSign χ η * θ (toLevel 16 d + shift 16 8 η)) = r * classPart u κ χ t := by
  by_cases hs : parity s = κ
  swap
  · exact ⟨0, fun t => by simp [block, hs]⟩
  refine ⟨block (wedge q θ) κ χ s (toLevel _ (c + d)) * classPart u κ χ (toLevel _ (c - d)) -
    block (wedge q θ) κ χ s (toLevel _ (-c + d)) * classPart u κ χ (toLevel _ (-c - d)), fun t => ?_⟩
  by_cases ht : parity t = κ
  swap
  · rw [show classPart u κ χ t = 0 from ite_eq_right ht, mul_zero]
    simp [block, ht]
  obtain ⟨a, b, rfl, rfl, hab⟩ := exists_indices hs ht
  obtain ⟨m, hm⟩ := exists_half hab hκ
  have h₁ := sum_hadamardSum (χ := χ) (wedge q θ) (square θ) hab hm
  have h₂ := sum_hadamardSum (χ := χ) (wedge q θ) (square θ) hab
    (show a + b + -c + d = m - c + (m - c) by linear_combination hm)
  rw [hu.block_eq] at h₁ h₂
  refine Eq.trans ?_ ((congrArg₂ (· - ·) h₁ h₂).trans (by ring))
  simp only [block_eq_sum (k := k) _ a b rfl rfl hab]
  rw [← sum_charSign_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ε _ => ?_
  have hm' := congrArg (toLevel 16) hm
  simp only [toLevel_add] at hm'
  rw [← mul_sub, toLevel_neg, toLevel_sub, sub_add_eq_add_sub,
    hB.odd_part h2 hθ (toLevel 16 a + shift 16 8 ε) (by linear_combination hm')]
  simp only [shift_add (n := 16) (k := 8) rfl, add_assoc]

theorem eq_zero_of_block_eq_zero (h2 : (2 : k) ≠ 0) (hn : IsNondegenerate θ) {v : Level g 16 → k}
    (h : ∀ c d, toLevel 2 (c + d) = κ → ∑ η, charSign χ η *
      (v (toLevel 16 c + shift 16 8 η) * θ (toLevel 16 d + shift 16 8 η)) = 0) : v = 0 := by
  have h0 (s t) : block (fun a b => v a * θ b) κ χ s t = 0 := by
    by_cases hst : parity s = κ ∧ parity t = κ
    · obtain ⟨c, d, rfl, rfl, hκ⟩ := exists_indices hst.1 hst.2
      rw [block_eq_sum _ c d rfl rfl hκ, h c d hκ]
    · rw [block_eq_zero (h := hst)]
  refine eq_of_classPart_eq h2.isUnit ?_
  ext c ψ a
  obtain ⟨b, hb⟩ := isNondegenerate_iff.1 hn (κ - c) (χ - ψ)
  have := classPart_mul_mem_span c ψ (by decide) v θ (κ - c) (χ - ψ) a b
  simp only [add_sub_cancel, Function.uncurry_def, h0, Set.range_const, Submodule.span_zero_singleton,
    Submodule.mem_bot] at this
  rw [(mul_eq_zero.1 this).resolve_right hb]
  simp [classPart]

theorem IsPolar.isTangent (hB : IsPolar θ q B) (hu : IsLift θ u) (h2 : (2 : k) ≠ 0)
    (hθ : ∀ a, θ (-a) = θ a) (hn : IsNondegenerate θ) (a : Level g 16) : IsTangent θ (B a) := by
  rw [IsTangent, ← pairSum_symmetricProduct_left, ← pairSum_symmetricProduct_right]
  refine hu.isHadamardPair h2 fun κ χ s t t' => sub_eq_zero.1 ?_
  refine congrFun (eq_zero_of_block_eq_zero (κ := κ) (χ := χ) h2 hn
    (v := fun a => block (symmetricProduct (B a) θ) κ χ s t * classPart u κ χ t' -
      block (symmetricProduct (B a) θ) κ χ s t' * classPart u κ χ t) fun c d hκ => ?_) a
  obtain ⟨r, hr⟩ := hB.exists_sum_block_eq (χ := χ) hu h2 hθ hκ s
  refine Eq.trans ?_ (sub_eq_zero.2 (mul_right_comm r (classPart u κ χ t) (classPart u κ χ t')))
  rw [← hr, ← hr, sum_mul, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun η _ => by ring

theorem exists_determining_points {ι : Type} [Fintype ι] (V : Submodule k (ι → k)) :
    ∃ n ≤ finrank k V, ∃ I : Fin n → ι, ∀ v ∈ V, (∀ i, v (I i) = 0) → v = 0 := by
  let e (a : ι) : Dual k V := LinearMap.proj a ∘ₗ V.subtype
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range e)
  choose I hI using hf
  refine ⟨_, (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le, I,
    fun v hv h => funext fun a => ?_⟩
  have : Submodule.span k (Set.range f) ≤ LinearMap.ker (Dual.eval k V ⟨v, hv⟩) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hI i ▸ h i)
  exact this (hspan.ge (Submodule.subset_span ⟨a, rfl⟩))

theorem span_odd_lt (h2 : (2 : k) ≠ 0) (hθ : IsNull θ) {a : Level g 16} (ha : θ a ≠ 0) :
    Submodule.span k {v | IsTangent θ v ∧ ∀ a, v (-a) = -v a} <
      Submodule.span k {v | IsTangent θ v} := by
  refine SetLike.lt_iff_le_and_exists.2 ⟨Submodule.span_mono fun v hv => hv.1, θ,
    Submodule.subset_span fun a m h => congrArg (fun x => x + x) (hθ.riemann a m h), fun h => ?_⟩
  let e (a : Level g 16) : Dual k (Level g 16 → k) := LinearMap.proj a
  have : θ (-a) = -θ a := LinearMap.eqOn_span (f := e (-a)) (g := -e a) (fun v hv => hv.2 a) h
  exact mul_ne_zero h2 ha (by linear_combination this - hθ.even a)

end Deformation

open Deformation in
theorem deformationBound (H : TangentBound) : DeformationBound := by
  intro g k _ _ θ h2 hθ hn
  obtain ⟨u, hu⟩ := exists_isLift h2 hθ hn
  obtain ⟨a₀, ha₀⟩ : ∃ a, θ a ≠ 0 := by
    by_contra! h
    simpa [classPart, h] using isNondegenerate_iff.1 hn 0 0
  obtain ⟨n, hle, I, hI⟩ :=
    exists_determining_points (Submodule.span k {v | IsTangent θ v ∧ ∀ a, v (-a) = -v a})
  have hng : n ≤ g := hle.trans <| Nat.le_of_lt_succ <|
    (Submodule.finrank_lt_finrank_of_lt (span_odd_lt h2 hθ ha₀)).trans_le (H g k θ h2 hθ hn)
  let f : polarPairs θ →ₗ[k] (Sym2 (Fin n) → k) × k :=
    { toFun x := (Sym2.lift ⟨fun i j => x.1.2 (I i) (I j), fun _ _ => x.2.comm _ _⟩, x.1.1 a₀)
      map_add' _ _ := Prod.ext (funext (Sym2.ind fun _ _ => rfl)) rfl
      map_smul' _ _ := Prod.ext (funext (Sym2.ind fun _ _ => rfl)) rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 ?_
    rintro ⟨⟨q, B⟩, hB : IsPolar θ q B⟩ h
    have hrow (a) := hI (B a) (Submodule.subset_span ⟨hB.isTangent hu h2 hθ.even hn a, hB.odd a⟩)
    obtain rfl : B = 0 := funext fun a => hrow a fun i => (hB.comm _ _).trans <|
      congrFun (hrow (I i) fun j => congrArg (·.1 s(i, j)) h) a
    have hq : q a₀ = 0 := congrArg Prod.snd h
    obtain rfl : q = 0 := funext fun a => by
      simpa [wedge, hq, ha₀] using congrFun₂ (hB.wedge_eq_zero hu h2) a a₀
    rfl
  calc finrank k (Submodule.span k {q | IsDeformation θ q})
      ≤ finrank k ((polarPairs θ).map (LinearMap.fst k _ _)) :=
        Submodule.finrank_mono <| Submodule.span_le.2 fun q hq =>
          (hu.exists_isPolar h2 hθ.even hq).elim fun B hB => ⟨(q, B), hB, rfl⟩
    _ ≤ finrank k ((Sym2 (Fin n) → k) × k) :=
      (Submodule.finrank_map_le _ _).trans (f.finrank_le_finrank_of_injective hf)
    _ = n * (n + 1) / 2 + 1 := by simp [Sym2.card, Nat.choose_two_right, mul_comm]
    _ ≤ g * (g + 1) / 2 + 1 := by gcongr

end MainClauses.AnabelianReciprocity.ProP.Family
