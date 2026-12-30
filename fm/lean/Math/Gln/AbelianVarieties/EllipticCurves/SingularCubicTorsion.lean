import Gln.AbelianVarieties.EllipticCurves.LocalPolynomial

namespace Map
open WeierstrassCurve Function
open scoped Classical
variable {k : Type*} [Field k] {a : k}

lemma node_ne_zero {P : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point} (h : P ≠ 0) :
    xc P ≠ 0 ∧ yc P ≠ 0 ∧ yc P + a * xc P ≠ 0 := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact absurd rfl h
  rw [Affine.nonsingular_iff, Affine.equation_iff] at hP
  simp only [xc, yc]
  grind

lemma one_add_ne_zero (P : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point) :
    1 + a * (xc P / yc P) ≠ 0 := by
  obtain rfl | h := eq_or_ne P 0
  · simp [show xc (0 : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point) = 0 from rfl]
  have := node_ne_zero h
  grind

lemma node_add (P Q : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point) :
    xc (P + Q) / yc (P + Q) = xc P / yc P + xc Q / yc Q + a * (xc P / yc P * (xc Q / yc Q)) := by
  have z : xc (0 : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point) = 0 := rfl
  obtain rfl | hP := eq_or_ne P 0
  · simp [z]
  obtain rfl | hQ := eq_or_ne Q 0
  · simp [z]
  obtain ⟨⟨-, p, p'⟩, -, q, -⟩ := And.intro (node_ne_zero hP) (node_ne_zero hQ)
  obtain rfl | h := eq_or_ne Q (-P)
  · rw [add_neg_cancel, z, xCoord_neg₆, yCoord_neg hP]
    grind
  have h0 : P + Q ≠ 0 := mt eq_neg_of_add_eq_zero_right h
  obtain ⟨l, n, e₁, e₂, e₃, e₄, e₅⟩ := chord hP hQ (neg_ne_zero.2 h0) (add_neg_cancel _)
  obtain ⟨-, r, r'⟩ := node_ne_zero h0
  have e := equation hP
  rw [xCoord_neg₆] at *
  rw [yCoord_neg h0] at e₃
  simp only at e e₃ e₄ e₅
  have e₆ : xc P * xc Q * xc (P + Q) = n ^ 2 := by
    rw [e₁] at e
    linear_combination xc P * e₅ - xc P ^ 2 * e₄ - e
  field_simp
  rw [e₁, e₂, show yc (P + Q) = -(l * xc (P + Q) + n) - a * xc (P + Q) by linear_combination -e₃]
  linear_combination n ^ 2 * e₄ + (2 * l * n + a * n) * e₅ + (3 * l ^ 2 + 3 * a * l + a ^ 2) * e₆

lemma exists_node_point {t : k} (h : 1 + a * t ≠ 0) :
    ∃ P : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point, xc P / yc P = t := by
  obtain rfl | h0 := eq_or_ne t 0
  · exact ⟨0, zero_div _⟩
  refine ⟨.some ((1 + a * t) / t ^ 2) ((1 + a * t) / t ^ 3) ?_, by simp only [xc, yc]; field⟩
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  grind

lemma torsion_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) {ℓ m : ℕ}
    (h : Nat.card {b : B // ℓ • b = 0} = m ∧ Surjective fun b : B => ℓ • b) :
    Nat.card {a : A // ℓ • a = 0} = m ∧ Surjective fun a : A => ℓ • a :=
  ⟨h.1 ▸ Nat.card_congr (e.subtypeEquiv fun a => by simp [← map_nsmul]), fun a =>
    have ⟨b, hb⟩ := h.2 (e a)
    ⟨e.symm b, by simp [← map_nsmul, show ℓ • b = e a from hb]⟩⟩

theorem card_torsion_singular [IsAlgClosed k] {W : WeierstrassCurve k} (hΔ : W.Δ = 0) {ℓ : ℕ}
    (hℓ : (ℓ : k) ≠ 0) : Nat.card {P : W.toAffine.Point // ℓ • P = 0} = (if W.c₄ = 0 then 1 else ℓ) ∧
      Surjective fun P : W.toAffine.Point => ℓ • P := by
  obtain ⟨a, b, r, t, rfl⟩ := exists_node hΔ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (.X ^ 2 + .C a * .X - .C b : Polynomial k) (by
    rw [show Polynomial.degree _ = 2 by compute_degree!]; norm_num)
  obtain ⟨a, e⟩ : ∃ a', (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k) =
      (⟨1, 0, -s, 0⟩ : VariableChange k) • ⟨a', 0, 0, 0, 0⟩ :=
    ⟨a + 2 * s, by ext <;> simp [variableChange_def] at hs ⊢; linear_combination -hs⟩
  rw [e, ← mul_smul, variableChange_c₄]
  refine torsion_congr (exists_pointEquiv _ _).choose ?_
  have inj (P : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point) (h : xc P / yc P = 0) :
    P = 0 := of_not_not fun h0 => div_ne_zero (node_ne_zero h0).1 (node_ne_zero h0).2.1 h
  obtain rfl | ha := eq_or_ne a 0
  · refine torsion_congr (.ofBijective (AddMonoidHom.mk' (fun P => xc P / yc P) fun P Q => by
      simpa using node_add P Q) ⟨(injective_iff_map_eq_zero _).2 inj, fun t =>
      exists_node_point (by simp)⟩) ⟨by simp [c₄, b₂, b₄, hℓ], fun t => ⟨t / ℓ, by simp [mul_div_cancel₀, hℓ]⟩⟩
  have := NeZero.mk hℓ
  have := NeZero.of_neZero_natCast k (n := ℓ)
  let f : (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point →+ Additive kˣ := .mk'
    (fun P => .ofMul (.mk0 _ (one_add_ne_zero P))) fun P Q => congrArg Additive.ofMul <|
      Units.ext (show 1 + a * _ = (1 + _) * (1 + _) by rw [node_add]; ring)
  refine torsion_congr (.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun P h => inj P ?_,
    fun u => ?_⟩) ⟨?_, fun u => ?_⟩
  · exact (mul_eq_zero.1 (add_eq_left.1 (congrArg (·.toMul.1) h))).resolve_left ha
  · have e : 1 + a * ((u.toMul - 1) / a) = u.toMul := by field
    obtain ⟨P, hP⟩ := exists_node_point (e ▸ u.toMul.ne_zero)
    exact ⟨P, Additive.toMul.injective (Units.ext ((congrArg (1 + a * ·) hP).trans e))⟩
  · rw [if_neg (by simp [c₄, b₂, b₄, ha])]
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity k ℓ
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : k) (NeZero.pos ℓ)
    exact ⟨.ofMul (Units.mk0 z fun e => u.toMul.ne_zero (by rw [← hz, e, zero_pow (NeZero.ne ℓ)])),
      Additive.toMul.injective (Units.ext hz)⟩

end Map
