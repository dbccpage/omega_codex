import Gln.AbelianVarieties.EllipticCurves.Reduction
import Gln.AbelianVarieties.EllipticCurves.LiouvilleTheorem

namespace Map
open WeierstrassCurve Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve K}

@[simp] lemma baseChange_a {R : Type*} [CommRing R] [Algebra R K] (V : WeierstrassCurve R) :
    (V.baseChange K).a₁ = algebraMap R K V.a₁ ∧ (V.baseChange K).a₂ = algebraMap R K V.a₂ ∧
      (V.baseChange K).a₃ = algebraMap R K V.a₃ ∧ (V.baseChange K).a₄ = algebraMap R K V.a₄ ∧
      (V.baseChange K).a₆ = algebraMap R K V.a₆ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

instance instIsEllipticMinimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] : (W.minimal R).IsElliptic :=
  inferInstanceAs (_ • W).IsElliptic

instance instIsEllipticBaseChange_abelianVarieties [W.IsElliptic] : (W.baseChange F).IsElliptic := inferInstanceAs (W.map _).IsElliptic

@[simp] lemma xCoord_ptMap {L : Type*} [Field L] [Algebra K L] (f : F →ₐ[K] L) (P : Pt W F) :
    xc (ptMap W f P) = f (xc P) := by
  cases P
  · exact (map_zero f).symm
  · rfl

@[simp] lemma yCoord_ptMap {L : Type*} [Field L] [Algebra K L] (f : F →ₐ[K] L) (P : Pt W F) :
    yc (ptMap W f P) = f (yc P) := by
  cases P
  · exact (map_zero f).symm
  · rfl

lemma ptMap_injective {L : Type*} [Field L] [Algebra K L] (f : F →ₐ[K] L) :
    Function.Injective (ptMap W f) :=
  Affine.Point.map_injective (W' := W.toAffine) f

lemma ptMap_ptMap {L M : Type*} [Field L] [Algebra K L] [Field M] [Algebra K M] (f : F →ₐ[K] L)
    (g : L →ₐ[K] M) (P : Pt W F) : ptMap W g (ptMap W f P) = ptMap W (g.comp f) P := by
  cases P <;> rfl

lemma mem_range_ptMap {L : Type*} [Field L] [Algebra K L] (f : F →ₐ[K] L) {P : Pt W L}
    (hx : xc P ∈ f.range) (hy : yc P ∈ f.range) : P ∈ (ptMap W f).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact zero_mem _
  obtain ⟨x, rfl : f x = _⟩ := hx
  obtain ⟨y, rfl : f y = _⟩ := hy
  exact ⟨.some x y ((W.toAffine.baseChange_nonsingular f.injective ..).1 h), rfl⟩

variable (W F) in
noncomputable def incl : W.toAffine.Point →+ Pt W F := ptMap W (Algebra.ofId K F)

@[simp] lemma xCoord_incl (P : W.toAffine.Point) : xc (incl F W P) = algebraMap K F (xc P) :=
  xCoord_ptMap ..

@[simp] lemma yCoord_incl (P : W.toAffine.Point) : yc (incl F W P) = algebraMap K F (yc P) :=
  yCoord_ptMap ..

variable (W) in
lemma exists_equation [IsAlgClosed K] (x : K) : ∃ y, W.toAffine.Equation x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) (by
      rw [show degree _ = 2 by compute_degree!]; norm_num)
  refine ⟨y, (W.toAffine.equation_iff x y).2 ?_⟩
  simp only [IsRoot.def, eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_C] at hy
  linear_combination hy

lemma exists_xCoord_eq [IsAlgClosed K] [W.IsElliptic] (x : K) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ xc P = x :=
  have ⟨y, hy⟩ := exists_equation W x
  ⟨.some x y (Affine.equation_iff_nonsingular.1 hy), nofun, rfl⟩

lemma exists_pow_eq [PerfectField K] {p : ℕ} (hp : p.Prime) (h : (p : K) = 0) (a : K) :
    ∃ s, s ^ p = a :=
  have := (CharP.charP_iff_prime_eq_zero hp).2 h
  have : ExpChar K p := .prime hp
  surjective_frobenius K p a

section
variable {A : Type*} [CommRing A]

def nodeX (W : WeierstrassCurve A) : A := 18 * W.b₆ - W.b₂ * W.b₄

def nodeY (W : WeierstrassCurve A) : A :=
  W.b₂ * (W.a₁ * W.a₄ - 2 * W.a₂ * W.a₃) + 3 * (W.a₁ * (W.a₃ ^ 2 - 12 * W.a₆) + 8 * W.a₃ * W.a₄)

lemma node_eq {W : WeierstrassCurve A} {x y : A} (hx : nodeX W = W.c₄ * x)
    (hy : nodeY W = W.c₄ * y) :
    let W₀ := (⟨1, x, 0, y⟩ : VariableChange A) • W
    W.c₄ * W₀.a₃ = 0 ∧ W.c₄ ^ 2 * W₀.a₄ = -36 * W.Δ ∧ W.c₄ ^ 3 * W₀.a₆ = W.c₆ * W.Δ := by
  have : W.c₄ * W.a₃ + W.a₁ * nodeX W + 2 * nodeY W = 0 ∧ W.c₄ ^ 2 * W.a₄ +
      W.c₄ * (2 * W.a₂ * nodeX W - W.a₁ * nodeY W) + 3 * nodeX W ^ 2 = -36 * W.Δ ∧
      W.c₄ ^ 3 * W.a₆ + W.c₄ ^ 2 * (W.a₄ * nodeX W - W.a₃ * nodeY W) + W.c₄ * (W.a₂ * nodeX W ^ 2 -
      nodeY W ^ 2 - W.a₁ * nodeX W * nodeY W) + nodeX W ^ 3 = W.c₆ * W.Δ := by
    simp only [nodeX, nodeY, Δ, c₄, c₆, b₂, b₄, b₆, b₈]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [hx, hy] at this
  simp only [variableChange_def, inv_one, Units.val_one]
  exact ⟨by linear_combination this.1, by linear_combination this.2.1,
    by linear_combination this.2.2⟩
end

theorem exists_singular [PerfectField K] (h : W.Δ = 0) :
    ∃ x y, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  suffices ∃ x y, W.toAffine.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 from
    have ⟨x, y, h, h'⟩ := this
    ⟨x, y, h, by simp [Affine.nonsingular_iff', h']⟩
  simp only [Affine.equation_iff]
  obtain h₄ | h₄ := ne_or_eq W.c₄ 0
  · obtain ⟨x, hx⟩ := mul_left_surjective₀ h₄ (nodeX W)
    obtain ⟨y, hy⟩ := mul_left_surjective₀ h₄ (nodeY W)
    have := node_eq hx.symm hy.symm
    simp [h, h₄, variableChange_def] at this
    exact ⟨x, y, by linear_combination -this.2.2, by linear_combination -this.2.1,
      by linear_combination this.1⟩
  by_cases h2 : (2 : K) = 0
  · simp only [c₄, Δ, b₂, b₄, b₆, b₈] at h h₄
    obtain ⟨x, hx⟩ := exists_pow_eq Nat.prime_two h2 W.a₄
    obtain ⟨y, hy⟩ := exists_pow_eq Nat.prime_two h2 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have : W.a₁ = 0 := pow_eq_zero_iff four_ne_zero |>.1 (by grind)
    have : W.a₃ = 0 := pow_eq_zero_iff four_ne_zero |>.1 (by grind)
    exact ⟨x, y, by grind⟩
  suffices ∃ x, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 ∧
      6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 by
    obtain ⟨x, h₁, h₂⟩ := this
    obtain ⟨y, hy⟩ := mul_left_surjective₀ h2 (-(W.a₁ * x + W.a₃))
    simp only [b₂, b₄, b₆] at h₁ h₂
    exact ⟨x, y, mul_left_cancel₀ (pow_ne_zero 2 h2) (by grind), mul_left_cancel₀ h2 (by grind),
      by grind⟩
  have h₆ : W.c₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind [W.c_relation])
  simp only [c₄, c₆, Δ] at h h₄ h₆
  by_cases h3 : (3 : K) = 0
  · obtain ⟨x, hx⟩ := exists_pow_eq Nat.prime_three h3 (-W.b₆)
    have : W.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by grind)
    have : W.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 (by grind)
    exact ⟨x, by grind⟩
  have h6 := mul_ne_zero h2 h3
  obtain ⟨x, hx⟩ := mul_left_surjective₀ (mul_ne_zero h2 h6) (-W.b₂)
  exact ⟨x, mul_left_cancel₀ (pow_ne_zero 3 h6) (by grind),
    mul_left_cancel₀ (pow_ne_zero 3 h6) (by grind)⟩

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem E₀_eq_top (v : Valuation K Γ) [W.IsIntegral v.integer] (h : v W.Δ = 1) : E₀ W v = ⊤ := by
  refine eq_top_iff.2 fun P _ hP ⟨hg, hh⟩ => h.not_lt ?_
  obtain ⟨h0, hx⟩ := (not_mem_E₁ v).1 hP
  obtain ⟨a₁, a₂, -⟩ := a_mem W v
  obtain ⟨g, g'⟩ := veluGx_mem_and_veluGy_mem v hx
  have b₂ : W.a₁ ^ 2 + 4 * (W.a₂ + 3 * xc P) ∈ v.integer := by aesop
  have b₄ : 2 * veluGx P - W.a₁ * veluGy P ∈ v.integer := by aesop
  have b₈ : W.a₁ * veluGx P + (W.a₂ + 3 * xc P) * veluGy P ∈ v.integer := by aesop
  convert v.map_add_lt (small_mul v hg (sub_mem (mul_mem (pow_mem b₂ 2) g)
    (mul_mem (ofNat_mem _ 16) (pow_mem b₄ 2)))) (small_mul v hh (sub_mem (add_mem
      (mul_mem (ofNat_mem _ 8) (mul_mem a₁ (pow_mem b₄ 2)))
      (mul_mem (ofNat_mem _ 9) (mul_mem b₂ (mul_mem b₄ g'))))
      (add_mem (mul_mem (pow_mem b₂ 2) b₈) (mul_mem (ofNat_mem _ 27) (pow_mem g' 3))))) using 2
  rw [Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, b₆, WeierstrassCurve.b₈, veluGx, veluGy,
    eq_sub_of_add_eq' (equation h0).symm]
  ring

instance instIsIntegralSubtypeMemSubringIntegerBaseChangeOfIsTrivialOn (v : Valuation F Γ) [v.IsTrivialOn K] : (W.baseChange F).IsIntegral v.integer := by
  apply isIntegral_of_exists_lift <;>
    exact ⟨⟨algebraMap K F _, Valuation.IsTrivialOn.valuation_algebraMap_le_one v _⟩, rfl⟩

end Map
