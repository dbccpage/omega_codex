import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.EquivariantChoice
section

open scoped IsMulCommutative TensorProduct ComplexConjugate
open Polynomial
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.G1
variable {E B : Type} [Field E] [StarRing E] [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B]
  [FiniteDimensional E B]

theorem star_alg {B : Type} [Ring B] [Algebra E B] [StarRing B] [StarModule E B] (a : E) :
    star (algebraMap E B a) = algebraMap E B (star a) := by simp [Algebra.algebraMap_eq_smul_one]

theorem exK {γ h : Bˣ} (h1 : star h = h) (h2 : star γ * h * γ = h) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra E K) (_ : StarRing K) (_ : StarModule E K) (ι : K →ₐ[E] B) (g : K),
      ι g = γ ∧ Algebra.adjoin E {g} = ⊤ ∧ star g * g = 1 := by
  let K := Algebra.adjoin E {(γ : B)}
  have hF : IsField K := isField_of_isIntegral_of_isField' (Field.toIsField E)
  let g : K := ⟨γ, Algebra.self_mem_adjoin_singleton _ _⟩
  obtain ⟨g', hg'⟩ := hF.mul_inv_cancel (a := g) fun e => γ.ne_zero (congrArg Subtype.val e)
  have e' : (g' : B) = (γ⁻¹ : Bˣ) := (Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val hg')).symm
  have s1 : star (h : B) = h := congrArg Units.val h1
  have s2 : ((h⁻¹ : Bˣ) : B) * star (γ : B) * h = (γ⁻¹ : Bˣ) := by
    have : h⁻¹ * star γ * h = γ⁻¹ := by rw [eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, ← mul_assoc _ h, h2]; simp
    exact congrArg Units.val this
  have s3 : star ((h⁻¹ : Bˣ) : B) = (h⁻¹ : Bˣ) := by
    have : star h⁻¹ = h⁻¹ := by rw [star_inv, h1]
    exact congrArg Units.val this
  have mul : ∀ x y : B, ((h⁻¹ : Bˣ) : B) * star (x * y) * h =
      ((h⁻¹ : Bˣ) : B) * star y * h * ((h⁻¹ : Bˣ) * star x * h) := fun x y => by simp [mul_assoc]
  have mem : ∀ y ∈ K, ((h⁻¹ : Bˣ) : B) * star y * h ∈ K := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem x hx => rw [hx, s2, ← e']; exact g'.2
    | algebraMap a => rw [star_alg, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]; exact algebraMap_mem _ _
    | add x y _ _ a b => rw [star_add, mul_add, add_mul]; exact add_mem a b
    | mul x y _ _ a b => rw [mul]; exact mul_mem b a
  letI := hF.toField
  letI : StarRing K :=
    { star y := ⟨_, mem y.1 y.2⟩
      star_involutive y := Subtype.ext (by
        show ((h⁻¹ : Bˣ) : B) * star (((h⁻¹ : Bˣ) : B) * star y.1 * h) * h = y
        simp only [star_mul, s1, s3, star_star]; simp)
      star_mul x y := Subtype.ext (mul x y)
      star_add x y := Subtype.ext (by
        show ((h⁻¹ : Bˣ) : B) * star (x.1 + y.1) * h = _ * _ * _ + _ * _ * _
        rw [star_add, mul_add, add_mul]) }
  refine ⟨K, inferInstance, inferInstance, inferInstance, ⟨fun a y => Subtype.ext ?_⟩, K.val, g, rfl, ?_, ?_⟩
  · show ((h⁻¹ : Bˣ) : B) * star (a • y.1) * h = star a • (_ * _ * _)
    simp
  · exact (congrArg _ (by ext x; simp [g, Subtype.ext_iff])).trans
      (Algebra.adjoin_adjoin_coe_preimage (R := E) (s := {(γ : B)}))
  · exact Subtype.ext (by
      show ((h⁻¹ : Bˣ) : B) * star (γ : B) * h * γ = 1
      rw [s2]; simp)

variable {K : Type} [Field K] [Algebra E K] [StarRing K] [StarModule E K] (ι : K →ₐ[E] B) {g : K}
theorem K_tw (hg : Algebra.adjoin E {g} = ⊤) (sg : star g * g = 1) {u : B} (hu : star (ι g) * u * ι g = u)
    (y : K) : star (ι y) * u = u * ι (star y) := by
  have hy : y ∈ Algebra.adjoin E {g} := hg ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [hx]; nth_rw 2 [← hu]
    rw [mul_assoc, ← map_mul, mul_comm g, sg, map_one, mul_one]
  | algebraMap a => rw [star_alg, ι.commutes, ι.commutes, star_alg, Algebra.commutes]
  | add x y _ _ a b => simp only [map_add, star_add, add_mul, mul_add, a, b]
  | mul x y _ _ a b => rw [map_mul, star_mul, mul_assoc, a, ← mul_assoc, b, star_mul, map_mul, mul_assoc]
theorem K_comm (hg : Algebra.adjoin E {g} = ⊤) {c : B} (hc : c * ι g = ι g * c) (y : K) :
    c * ι y = ι y * c := by
  have hy : y ∈ Algebra.adjoin E {g} := hg ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [hx, hc]
  | algebraMap a => rw [ι.commutes, Algebra.commutes]
  | add x y _ _ a b => simp only [map_add, add_mul, mul_add, a, b]
  | mul x y _ _ a b => rw [map_mul, ← mul_assoc, a, mul_assoc, b, mul_assoc]
theorem K_fun : Module.finrank E K ∣ Module.finrank E B ∧
    ∃ l : B →ₗ[E] K, l 1 = 1 ∧ ∀ y b, l (ι y * b) = y * l b := by
  letI : Module K B := Module.compHom B ι.toRingHom
  have sm : ∀ (y : K) (b : B), y • b = ι y * b := fun _ _ => rfl
  haveI : IsScalarTower E K B := ⟨fun a y b => by simp [sm]⟩
  refine ⟨Dvd.intro _ (Module.finrank_mul_finrank E K B), ?_⟩
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton K B 1).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton K one_ne_zero)
  exact ⟨l.restrictScalars E, by simpa using LinearMap.congr_fun hl 1, fun y b => l.map_smul y b⟩

theorem K_eig {M : Type} [Ring M] [Algebra ℂ M] [Algebra E ℂ] (Ψ : ℂ ⊗[E] B ≃ₐ[ℂ] M) (φ : K →ₐ[E] ℂ) (y : K) :
    ¬ IsUnit (Ψ (1 ⊗ₜ ι y) - algebraMap ℂ M (φ y)) := fun h => by
  obtain ⟨-, l, l1, l2⟩ := K_fun ι
  let L : ℂ ⊗[E] B →ₗ[ℂ] ℂ := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ _ (φ.toLinearMap ∘ₗ l))
  have L1 : ∀ z b, L (z ⊗ₜ b) = z * φ (l b) := fun z b => by simp [L]
  have L2 : ∀ x, L ((1 ⊗ₜ ι y - φ y ⊗ₜ 1) * x) = 0 := fun x => by
    induction x with
    | zero => simp
    | add x x' a b => rw [mul_add, map_add, a, b, add_zero]
    | tmul z b => simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sub, L1, l2, one_mul, map_mul]; ring
  have h' := h.map Ψ.symm
  rw [map_sub, AlgEquiv.symm_apply_apply, AlgEquiv.commutes] at h'
  obtain ⟨x, hx⟩ := h'.exists_right_inv
  have := L2 x
  rw [Algebra.TensorProduct.algebraMap_apply] at hx
  erw [hx] at this
  simp [Algebra.TensorProduct.one_def, L1, l1] at this

theorem K_cm (hg : Algebra.adjoin E {g} = ⊤) (sg : star g * g = 1)
    (hE : ∀ (φ : E →+* ℂ) x, φ (star x) = conj (φ x)) (φ : K →+* ℂ) (h : conj (φ g) * φ g = 1) (y : K) :
    φ (star y) = conj (φ y) := by
  have hy : y ∈ Algebra.adjoin E {g} := hg ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [hx]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, sg, map_one])).trans (eq_inv_of_mul_eq_one_left h).symm
  | algebraMap a => rw [star_alg]; exact hE (φ.comp (algebraMap E K)) a
  | add x y _ _ a b => simp only [map_add, star_add, a, b]
  | mul x y _ _ a b => simp only [map_mul, star_mul, a, b, mul_comm]

theorem ex_sqrt {M : Type} [Ring M] [Algebra ℂ M] (T : M) {m : ℂ[X]} (sep : m.Separable) (mo : m.Monic)
    (h0 : aeval T m = 0) (pos : ∀ z, m.IsRoot z → ∃ r : ℝ, 0 < r ∧ z = r) :
    ∃ P : ℝ[X], aeval T (P.map (algebraMap ℝ ℂ)) ^ 2 * T = 1 := by
  classical
  let s : Finset ℝ := m.roots.toFinset.image Complex.re
  let P := Lagrange.interpolate s id fun r => (√r)⁻¹
  refine ⟨P, ?_⟩
  have : m ∣ (P.map (algebraMap ℝ ℂ)) ^ 2 * X - 1 := by
    by_cases e : (P.map (algebraMap ℝ ℂ)) ^ 2 * X - 1 = 0
    · simp [e]
    refine (IsAlgClosed.splits m).dvd_of_roots_le_roots mo.ne_zero ?_
    rw [Multiset.le_iff_subset (nodup_roots sep)]
    intro z hz
    obtain ⟨r, r0, rfl⟩ := pos z (isRoot_of_mem_roots hz)
    have hr : r ∈ s := Finset.mem_image.2 ⟨r, by simpa using hz, by simp⟩
    have h1 : P.eval r = (√r)⁻¹ := Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hr
    rw [mem_roots e, IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_one,
      show (r : ℂ) = algebraMap ℝ ℂ r from rfl, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
      h1, ← map_pow, ← map_mul, inv_pow, Real.sq_sqrt r0.le, inv_mul_cancel₀ r0.ne', map_one, sub_self]
  obtain ⟨q, hq⟩ := this
  have := congrArg (aeval T) hq
  simpa [h0, sub_eq_zero] using this
end UnitaryTraceComparison.G1
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  {K : Type} [Field K] [Algebra E K] [StarRing K] [StarModule E K] [FiniteDimensional E K] (ι : K →ₐ[E] B) {g : K}

theorem finiteAdelicAdjoint_mul (x y : FiniteAdelicUnits E B) : dgF C (x * y) = dgF C y * dgF C x := Units.ext (adjointInvolution_mul _ _ _ _)
theorem finiteAdelicAdjoint_inv (x : FiniteAdelicUnits E B) : dgF C x⁻¹ = (dgF C x)⁻¹ := rfl
theorem rationalToFiniteAdelicUnits_val (b : Bˣ) : (rationalToFiniteAdelicUnits b : FiniteAdelicUnits E B).val = 1 ⊗ₜ b.val := rfl
theorem finiteAdelicAdjoint_rational (b : Bˣ) : dgF C (rationalToFiniteAdelicUnits b : FiniteAdelicUnits E B) = rationalToFiniteAdelicUnits (star b) := Units.ext (by
  show dag B (adc C) (1 ⊗ₜ b.val) = 1 ⊗ₜ star b.val
  rw [dagger_tmul₂, map_one])
def jA : Ad E ⊗[E] K →ₐ[Ad E] Ad E ⊗[E] B := Algebra.TensorProduct.map (AlgHom.id _ _) ι
def finiteAdelicUnitsMap : FiniteAdelicUnits E K →* FiniteAdelicUnits E B := Units.map (jA ι).toRingHom.toMonoidHom
def iu : Kˣ →* Bˣ := Units.map ι.toRingHom.toMonoidHom
theorem jA_apply_tmul (a : Ad E) (y : K) : jA ι (a ⊗ₜ y) = a ⊗ₜ ι y := rfl
theorem jF_ratF (t : Kˣ) : finiteAdelicUnitsMap ι (rationalToFiniteAdelicUnits t) = rationalToFiniteAdelicUnits (iu ι t) := rfl
theorem HF_comm (x y : FiniteAdelicUnits E K) : x * y = y * x := Units.ext (mul_comm x.val y.val)
theorem dgF_jF_mul_ratF {u : Bˣ} (hu : ∀ y, star (ι y) * u = u * ι (star y)) (k : FiniteAdelicUnits E K) :
    dgF C (finiteAdelicUnitsMap ι k) * rationalToFiniteAdelicUnits u = rationalToFiniteAdelicUnits u * finiteAdelicUnitsMap ι (dgF C k) := Units.ext (by
  show dag B (adc C) (jA ι k.val) * 1 ⊗ₜ u.val = 1 ⊗ₜ u.val * jA ι (dag K (adc C) k.val)
  induction k.val with
  | zero => simp
  | add x y a b => simp only [map_add, add_mul, mul_add, a, b]
  | tmul a y => simp [jA_apply_tmul, dagger_tmul₂, hu])
theorem rational_mul_adelicSubfield_comm {c : Bˣ} (hc : ∀ y, c * ι y = ι y * c) (k : FiniteAdelicUnits E K) :
    rationalToFiniteAdelicUnits c * finiteAdelicUnitsMap ι k = finiteAdelicUnitsMap ι k * rationalToFiniteAdelicUnits c := Units.ext (by
  show 1 ⊗ₜ c.val * jA ι k.val = jA ι k.val * 1 ⊗ₜ c.val
  induction k.val with
  | zero => simp
  | add x y a b => simp only [map_add, add_mul, mul_add, a, b]
  | tmul a y => simp [jA_apply_tmul, hc])
theorem retr : ∃ r : Ad E ⊗[E] B → Ad E ⊗[E] K, r 1 = 1 ∧ ∀ a z, r (jA ι a * z) = a * r z := by
  obtain ⟨-, l, l1, l2⟩ := K_fun ι
  refine ⟨l.lTensor (Ad E), by simp [Algebra.TensorProduct.one_def, l1], fun a z => ?_⟩
  induction a with
  | zero => simp
  | add x y a b => simp only [map_add, add_mul, a, b]
  | tmul a y =>
    induction z with
    | zero => simp
    | add x y a b => simp only [map_add, mul_add, a, b]
    | tmul a' y' => simp [jA_apply_tmul, l2]
theorem jF_injective : Function.Injective (finiteAdelicUnitsMap ι) := fun x y h => Units.ext (by
  obtain ⟨r, r1, r2⟩ := retr ι
  have h' : jA ι x.val = jA ι y.val := congrArg Units.val h
  have := r2 x.val 1
  rwa [h', r2, r1, mul_one, mul_one, eq_comm] at this)
theorem exists_jF_eq_of_mem_adjoin {γ : Bˣ} (hγ : ι g = γ) {d : FiniteAdelicUnits E B} (hd : d.val ∈ Algebra.adjoin (Ad E) {(rationalToFiniteAdelicUnits γ : FiniteAdelicUnits E B).val}) :
    ∃ e, finiteAdelicUnitsMap ι e = d := by
  obtain ⟨r, r1, r2⟩ := retr ι
  have : Algebra.adjoin (Ad E) {(rationalToFiniteAdelicUnits γ : FiniteAdelicUnits E B).val} ≤ (jA ι).range :=
    Algebra.adjoin_le (by rintro _ rfl; exact ⟨1 ⊗ₜ g, by rw [rationalToFiniteAdelicUnits_val, ← hγ]; rfl⟩)
  obtain ⟨a, ha⟩ := this hd
  have ha' : jA ι a = d.val := ha
  have := r2 a (d⁻¹).val
  rw [ha', Units.mul_inv, r1] at this
  exact ⟨⟨a, _, this.symm, (mul_comm _ _).trans this.symm⟩, Units.ext ha'⟩

theorem fin_s {γ h : Bˣ} {g d₀ : Kˣ} (hγ : iu ι g = γ) (hu : ∀ y, star (ι y) * h = h * ι (star y))
    (h1 : star h = h) (h0 : star d₀ * g = d₀) {e : FiniteAdelicUnits E K}
    (he : dgF C (rationalToFiniteAdelicUnits h * finiteAdelicUnitsMap ι e) * rationalToFiniteAdelicUnits γ = rationalToFiniteAdelicUnits h * finiteAdelicUnitsMap ι e) :
    dgF C (e * (rationalToFiniteAdelicUnits d₀)⁻¹) = e * (rationalToFiniteAdelicUnits d₀)⁻¹ := by
  rw [finiteAdelicAdjoint_mul, finiteAdelicAdjoint_rational, h1, dgF_jF_mul_ratF ι hu, ← hγ, ← jF_ratF, mul_assoc, mul_left_cancel_iff, ← map_mul] at he
  have a := jF_injective ι he
  have b : (rationalToFiniteAdelicUnits (star d₀) : FiniteAdelicUnits E K) * rationalToFiniteAdelicUnits g = rationalToFiniteAdelicUnits d₀ := by rw [← map_mul, h0]
  rw [finiteAdelicAdjoint_mul, finiteAdelicAdjoint_inv, finiteAdelicAdjoint_rational]
  nth_rw 2 [← a]
  rw [← b, HF_comm]; group
theorem fin_k {h : Bˣ} {d₀ t : Kˣ} (hu : ∀ y, star (ι y) * h = h * ι (star y)) {e k : FiniteAdelicUnits E K}
    (hs : e * (rationalToFiniteAdelicUnits d₀)⁻¹ = rationalToFiniteAdelicUnits t * (dgF C k * k)) :
    dgF C (finiteAdelicUnitsMap ι k) * rationalToFiniteAdelicUnits (h * iu ι (d₀ * t)) * finiteAdelicUnitsMap ι k = rationalToFiniteAdelicUnits h * finiteAdelicUnitsMap ι e := by
  rw [map_mul, ← mul_assoc, dgF_jF_mul_ratF ι hu, ← jF_ratF, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    mul_inv_eq_iff_eq_mul.1 hs, map_mul rationalToFiniteAdelicUnits]
  congr 2
  rw [HF_comm _ (rationalToFiniteAdelicUnits d₀), ← mul_assoc, HF_comm (dgF C k)]; group

theorem exists_aeval_sq_mul_eq_one_of_totally_pos {M : Type} [Ring M] [Algebra ℂ M] [Algebra E ℂ] [Algebra E M] [IsScalarTower E ℂ M]
    (ψ : K →ₐ[E] M) (t : K) (pos : ∀ φ : K →ₐ[E] ℂ, ∃ r : ℝ, 0 < r ∧ φ t = r) :
    ∃ P : ℝ[X], aeval (ψ t) (P.map (algebraMap ℝ ℂ)) ^ 2 * ψ t = 1 := by
  have hi : IsIntegral E t := .of_finite E t
  refine ex_sqrt _ (m := (minpoly E t).map (algebraMap E ℂ)) (Separable.map (Algebra.IsSeparable.isSeparable E t))
    ((minpoly.monic hi).map _) (by rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
    fun z hz => ?_
  have : z ∈ (minpoly E t).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hi), ← eval_map_algebraMap]; exact hz
  obtain ⟨φ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ t).symm.subset this
  exact pos φ

theorem poly_tw {T h : Matrix (Fin n) (Fin n) ℂ} (e : Tᴴ * h = h * T) (P : ℝ[X]) :
    (aeval T (P.map (algebraMap ℝ ℂ)))ᴴ * h = h * aeval T (P.map (algebraMap ℝ ℂ)) := by
  rw [aeval_map_algebraMap]
  induction P using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp only [map_add, Matrix.conjTranspose_add, add_mul, mul_add, a, b]
  | monomial k a ih =>
    have c : aeval T (Polynomial.C a * X ^ k) * T = T * aeval T (Polynomial.C a * X ^ k) := by
      nth_rw 2 3 [← aeval_X (R := ℝ) T]; rw [← map_mul, ← map_mul, mul_comm]
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Matrix.conjTranspose_mul, mul_assoc, ih, ← mul_assoc, e,
      mul_assoc, c]

variable (A : Arch n (E := E) B)
def ψu (i : A.I) : Bˣ →* G n := Units.map (A.ψ i).toMonoidHom
theorem ψu_val (i : A.I) (b : Bˣ) : (ψu A i b).val = A.ψ i b := rfl
theorem conjTransposeGL_archimedean_eq_star (i : A.I) (b : Bˣ) : dgI (ψu A i b) = ψu A i (star b) := Units.ext (A.adj i b).symm
theorem inf_k (i : A.I) {t : Kˣ} (ht : star t = t)
    (pos : ∀ φ : K →+* ℂ, φ.comp (algebraMap E K) = A.φ i → ∃ r : ℝ, 0 < r ∧ φ t = r) :
    ∃ k : G n, (∀ c : Bˣ, c * ι t = ι t * c → ψu A i c * k = k * ψu A i c) ∧
      ∀ h : Bˣ, star (ι t) * h = h * ι (star t.val) → dgI k * ψu A i (h * iu ι t) * k = ψu A i h := by
  letI := (A.φ i).toAlgebra
  let ψ : B →ₐ[E] Matrix (Fin n) (Fin n) ℂ := { A.ψ i with commutes' := fun a => A.scal i a }
  obtain ⟨P, hP⟩ := exists_aeval_sq_mul_eq_one_of_totally_pos (ψ.comp ι) t fun φ => pos φ (RingHom.ext φ.commutes)
  set T := (ψ.comp ι) t with hT
  set Q := aeval T (P.map (algebraMap ℝ ℂ)) with hQ
  have cm : ∀ c, Commute c T → Commute c Q := fun c hc => by
    rw [hQ, aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun j _ => (hc.pow_right j).smul_right _
  have a : Q * (Q * T) = 1 := by rw [← hP, sq, mul_assoc]
  refine ⟨⟨Q, Q * T, a, mul_eq_one_comm.1 a⟩, fun c hc => Units.ext (cm _ ?_), fun h hh => Units.ext ?_⟩
  · show A.ψ i c * A.ψ i (ι t) = A.ψ i (ι t) * A.ψ i c
    rw [← map_mul, hc, map_mul]
  · show Qᴴ * A.ψ i (h * ι t) * Q = A.ψ i h
    have e : Tᴴ * A.ψ i h = A.ψ i h * T := by
      show (A.ψ i (ι t))ᴴ * _ = _ * A.ψ i (ι t)
      rw [← A.adj, ← map_mul, hh, map_mul, show star t.val = t.val from congrArg Units.val ht]
    rw [map_mul, ← mul_assoc, poly_tw e, mul_assoc, mul_assoc, show A.ψ i (ι t) = T from rfl,
      (cm T (Commute.refl T)).eq, a, mul_one]

theorem emb_star (φ : E →+* ℂ) (x : E) : φ (star x) = conj (φ x) := IsCMField.complexEmbedding_complexConj E φ x
theorem emb_cases (φ : E →+* ℂ) : ∃ i, φ = A.φ i ∨ ComplexEmbedding.conjugate φ = A.φ i := by
  obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk φ)
  exact ⟨i, InfinitePlace.mk_eq_iff.1 hi.symm⟩
theorem map_star_eq_conj_of_definite (N : ReducedNormProperties n E B) (hg : Algebra.adjoin E {g} = ⊤) (sg : star g * g = 1) {h : B}
    (h2 : star (ι g) * h * ι g = h) (hp : ∀ i, (A.ψ i h).PosDef ∨ (-A.ψ i h).PosDef) (φ : K →+* ℂ) (y : K) :
    φ (star y) = conj (φ y) := by
  refine K_cm hg sg emb_star φ ?_ y
  have key : ∀ (φ : K →+* ℂ) i, φ.comp (algebraMap E K) = A.φ i → conj (φ g) * φ g = 1 := fun φ i e => by
    obtain ⟨Ψ, hΨ⟩ := N.cx (A.φ i) (A.ψ i) (A.scal i)
    letI := (A.φ i).toAlgebra
    have := K_eig ι Ψ { φ with commutes' := fun a => RingHom.congr_fun e a } g
    rw [hΨ, one_smul] at this
    exact abs_one (hp i) (by rw [← A.adj, ← map_mul, ← map_mul, h2]) this
  obtain ⟨i, e | e⟩ := emb_cases A (φ.comp (algebraMap E K))
  · exact key φ i e
  · simpa [mul_comm] using key (ComplexEmbedding.conjugate φ) i e
end UnitaryTraceComparison.G1
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

def fl (y : A.I → G n) (i : A.I) : G n := if i = i₀ then -y i else y i
theorem archimedeanTestFunction_eq_prod_add_prod (y : A.I → G n) : archimedeanTestFunction A b N i₀ y = ∏ i, b.φ N (y i) + ∏ i, b.φ N (fl A i₀ y i) := by
  unfold archimedeanTestFunction fl
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = i₀ <;> simp [h]
theorem flip_flip₂ (y : A.I → G n) : fl A i₀ (fl A i₀ y) = y := by
  ext1 i; by_cases h : i = i₀ <;> simp [fl, h]
theorem flip_mul_mul (x y z w : A.I → G n) (i) : fl A i₀ (fun i => x i * (y i * z i) * w i) i =
    x i * (fl A i₀ y i * z i) * w i := by by_cases h : i = i₀ <;> simp [fl, h]

include Z in
theorem reducedNorm_eq_det_archimedean (i : A.I) (h : B) : A.φ i (reducedNorm₂ n E h) = (A.ψ i h).det := by
  obtain ⟨Ψ, hΨ⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
  letI := (A.φ i).toAlgebra
  have := (Z.N.cp ℂ Ψ (1 ⊗ₜ h)).2
  rwa [Z.N.rat, hΨ, one_smul] at this

theorem van (hn : Odd n) (lh : HermitianCongruenceUnitsAreNorms Z) (rc : Rec C) {h : Bˣ} (h1 : star h = h) (x : FiniteAdelicUnits E B)
    (hJ : dgF C x * rationalToFiniteAdelicUnits h * x ∈ FiniteAdelicCongruenceUnits Z L) (hp : ∀ i, (fl A i₀ (fun i => ψu A i h) i).val.PosDef) : False := by
  have dd : dgF C (dgF C x) = x := Units.ext (by
    show dag B (adc C) (dag B (adc C) x.val) = x.val
    induction x.val with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a y => simp [dagger_tmul₂, (adc C).invol])
  obtain ⟨j, -, hj⟩ := lh L _ hJ (by simp only [finiteAdelicAdjoint_mul, dd, finiteAdelicAdjoint_rational, h1, mul_assoc])
  have e : (rationalToFiniteAdelicUnits h : FiniteAdelicUnits E B) = dgF C (j * x⁻¹) * (j * x⁻¹) := by
    rw [finiteAdelicAdjoint_mul, finiteAdelicAdjoint_inv, mul_assoc, ← mul_assoc _ j, ← hj]; group
  generalize j * x⁻¹ = y at e
  have sg : ∀ i, 0 < A.φ i (reducedNorm₂ n E h.val) * if i = i₀ then -1 else 1 := fun i => by
    have := (hp i).det_pos
    rw [reducedNorm_eq_det_archimedean Z]
    by_cases hi : i = i₀
    · simpa [fl, hi, ψu_val, Matrix.det_neg, hn.neg_one_pow] using this
    · simpa [fl, hi, ψu_val] using this
  refine rc (reducedNorm₂ n E h.val) ((A.φ i₀).injective ?_) ⟨⟨reducedNorm₂ n _ y.val, reducedNorm₂ n _ (y⁻¹).val, ?_, ?_⟩, ?_⟩
    (InfinitePlace.mk (A.φ i₀)) fun φ => ?_
  · rw [emb_star, reducedNorm_eq_det_archimedean Z, ← RCLike.star_def, ← Matrix.det_conjTranspose, ← A.adj,
      show star h.val = h.val from congrArg Units.val h1]
  · rw [← Z.N.mul, Units.mul_inv, Z.N.one]
  · rw [← Z.N.mul, Units.inv_mul, Z.N.one]
  · rw [← Z.N.rat, ← rationalToFiniteAdelicUnits_val, e, Units.val_mul, Z.N.mul]
    exact congrArg (· * _) (Z.N.dag _ (adc C) _)
  · obtain ⟨i, e⟩ := emb_cases A φ
    have a : InfinitePlace.mk φ = InfinitePlace.mk (A.φ i) := InfinitePlace.mk_eq_iff.2 e
    have c : (φ (reducedNorm₂ n E h.val)).re = (A.φ i (reducedNorm₂ n E h.val)).re := by
      rcases e with e | e <;> simp [← e]
    have := (Complex.pos_iff.1 (sg i)).1
    rw [a, c, A.bij.1.eq_iff]
    by_cases hi : i = i₀ <;> simpa [hi] using this

variable {A b N i₀} {γ h d : Bˣ}
theorem prod_eq_and_posDef_of_prod_ne_zero {x hh : A.I → G n} (h1 : star h = h) (h2 : star d * h * γ = h * d) (h3 : d.val * (1 + γ.val) = γ.val)
    (e : ∀ i, hh i = ψu A i h ∨ hh i = -ψu A i h) :
    (∀ i, b.φ N (dgI (x i) * (hh i * ψu A i d) * x i) = b.Ψ (fun p q => (dgI (x i) * hh i * x i).val p q) *
      (dgI (x i) * hh i * x i).val.det⁻¹ ^ N * (1 + ((x i)⁻¹ * ψu A i γ * x i).val).det ^ N) ∧
    (∏ i, b.φ N (dgI (x i) * (hh i * ψu A i d) * x i) ≠ 0 → ∀ i, (hh i).val.PosDef) := by
  have a : ∀ i, dgI (hh i) = hh i := fun i => by rcases e i with e | e <;> simp [e, conjTransposeGL_neg, conjTransposeGL_archimedean_eq_star, h1]
  have c : ∀ i, _ := fun i => phi_eq b N (a i) (d := ψu A i d) (γ := ψu A i γ)
    (by rcases e i with e | e <;> simp [e, conjTransposeGL_archimedean_eq_star, ← map_mul, h2])
    (by simpa [ψu_val] using congrArg (A.ψ i) h3) (x i)
  refine ⟨c, fun h0 i => posDef_of b (a i) (x i) fun e0 => h0 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)⟩
  rw [c, e0]; simp
theorem fl_eq_or_eq_neg (i) : fl A i₀ (fun i => ψu A i h) i = ψu A i h ∨ fl A i₀ (fun i => ψu A i h) i = -ψu A i h := by
  by_cases hi : i = i₀ <;> simp [fl, hi]

theorem ev_good (hn : Odd n) (lh : HermitianCongruenceUnitsAreNorms Z) (rc : Rec C) (h1 : star h = h) (h2 : star d * h * γ = h * d)
    (h3 : d.val * (1 + γ.val) = γ.val) {y : AdelicAlgebraUnits A} (x : AdelicAlgebraUnits A)
    (hy : y.1 = (fun i => ψu A i h * ψu A i d) ∨ y.1 = fun i => fl A i₀ (fun i => ψu A i h) i * ψu A i d)
    (hF : finiteAdelicTestFunction Z L hf f (dgF C x.2 * y.2 * x.2) = FinitePlacesTestFunction Z L hf f (dgF C x.2 * rationalToFiniteAdelicUnits h * x.2) (x.2⁻¹ * rationalToFiniteAdelicUnits γ * x.2)) :
    phi A b N i₀ (finiteAdelicTestFunction Z L hf f) (dgH C x * y * x) =
      Phi Z A b N L hf f (dgH C x * rationalToAdelicUnits A h * x) (x⁻¹ * rationalToAdelicUnits A γ * x) := by
  show archimedeanTestFunction A b N i₀ (fun i => dgI (x.1 i) * y.1 i * x.1 i) * finiteAdelicTestFunction Z L hf f (dgF C x.2 * y.2 * x.2) =
    _ * FinitePlacesTestFunction Z L hf f (dgF C x.2 * rationalToFiniteAdelicUnits h * x.2) (x.2⁻¹ * rationalToFiniteAdelicUnits γ * x.2)
  rw [hF]
  by_cases h0 : FinitePlacesTestFunction Z L hf f (dgF C x.2 * rationalToFiniteAdelicUnits h * x.2) (x.2⁻¹ * rationalToFiniteAdelicUnits γ * x.2) = 0
  · simp [h0]
  congr 1
  have z : ∏ i, b.φ N (dgI (x.1 i) * (fl A i₀ (fun i => ψu A i h) i * ψu A i d) * x.1 i) = 0 := by
    by_contra hz
    refine van Z A i₀ L hn lh rc h1 x.2 ?_ ((prod_eq_and_posDef_of_prod_ne_zero h1 h2 h3 fl_eq_or_eq_neg).2 hz)
    by_contra hJ
    exact h0 (if_neg fun e => hJ e.1)
  have p := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ =>
    (prod_eq_and_posDef_of_prod_ne_zero (b := b) (N := N) (x := x.1) h1 h2 h3 fun i => .inl rfl).1 i
  rcases hy with e | e
  · simp only [e, archimedeanTestFunction_eq_prod_add_prod, flip_mul_mul, z, add_zero]; exact p
  · simp only [e, archimedeanTestFunction_eq_prod_add_prod, flip_mul_mul, z, zero_add, flip_flip₂]; exact p

theorem ev_bad (h1 : star h = h) (h2 : star d * h * γ = h * d) (h3 : d.val * (1 + γ.val) = γ.val) (x : AdelicAlgebraUnits A)
    (hb : ¬ ∀ i, (A.ψ i h).PosDef ∨ (-A.ψ i h).PosDef) :
    phi A b N i₀ (finiteAdelicTestFunction Z L hf f) (dgH C x * rationalToAdelicUnits A (h * d) * x) =
      Phi Z A b N L hf f (dgH C x * rationalToAdelicUnits A h * x) (x⁻¹ * rationalToAdelicUnits A γ * x) := by
  have z : ∏ i, b.φ N (dgI (x.1 i) * (fl A i₀ (fun i => ψu A i h) i * ψu A i d) * x.1 i) = 0 := by
    by_contra hz
    refine hb fun i => ?_
    have := (prod_eq_and_posDef_of_prod_ne_zero h1 h2 h3 fl_eq_or_eq_neg).2 hz i
    rcases fl_eq_or_eq_neg (i₀ := i₀) (h := h) i with e | e <;> rw [e] at this
    exacts [.inl this, .inr this]
  have q := prod_eq_and_posDef_of_prod_ne_zero (b := b) (N := N) (x := x.1) h1 h2 h3 fun i => .inl rfl
  have z' : ∏ i, b.φ N (dgI (x.1 i) * (ψu A i h * ψu A i d) * x.1 i) = 0 := by
    by_contra hz
    exact hb fun i => .inl (q.2 hz i)
  have p := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => q.1 i
  rw [z'] at p
  show archimedeanTestFunction A b N i₀ (fun i => dgI (x.1 i) * ψu A i (h * d) * x.1 i) * _ = _ * _
  simp only [map_mul (ψu A _), archimedeanTestFunction_eq_prod_add_prod, flip_mul_mul, z, z', add_zero, zero_mul]
  exact (mul_eq_zero_of_left p.symm _).symm

theorem ev_neg (hn : 0 < n) (hN : 0 < N) (h2 : star (h * d) = -(h * d)) (x : AdelicAlgebraUnits A) :
    phi A b N i₀ (finiteAdelicTestFunction Z L hf f) (dgH C x * rationalToAdelicUnits A (h * d) * x) =
      Phi Z A b N L hf f (dgH C x * rationalToAdelicUnits A h * x) (x⁻¹ * rationalToAdelicUnits A (-1) * x) := by
  have neg : ∀ i (u : Bˣ), ψu A i (-u) = -ψu A i u := fun i u => Units.ext (map_neg (A.ψ i) u.val)
  have sk : dgI (dgI (x.1 i₀) * ψu A i₀ (h * d) * x.1 i₀) = -(dgI (x.1 i₀) * ψu A i₀ (h * d) * x.1 i₀) := by
    rw [conjTransposeGL_mul, conjTransposeGL_mul, conjTransposeGL_conjTransposeGL, conjTransposeGL_archimedean_eq_star, h2, neg]; simp [mul_assoc]
  show archimedeanTestFunction A b N i₀ (fun i => dgI (x.1 i) * ψu A i (h * d) * x.1 i) * _ = _ * _
  rw [archimedeanTestFunction_eq_prod_add_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) (phi_skew b N hn sk),
    Finset.prod_eq_zero (Finset.mem_univ i₀) (phi_skew b N hn (by simp only [fl, if_true, conjTransposeGL_neg, sk])),
    Finset.prod_eq_zero (Finset.mem_univ i₀)]
  · simp
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    show _ * (1 + ((x.1 i₀)⁻¹ * ψu A i₀ (-1) * x.1 i₀).val).det ^ N = 0
    simp [neg, hN.ne']
end UnitaryTraceComparison.G1
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

theorem adelicAdjoint_mul (x y : AdelicAlgebraUnits A) : dgH C (x * y) = dgH C y * dgH C x :=
  Prod.ext (funext fun _ => conjTransposeGL_mul _ _) (finiteAdelicAdjoint_mul _ _)
theorem d0_tw {γ e u : Bˣ} (he : e.val = 1 + γ.val) (hu : star γ * u * γ = u) :
    star (γ * e⁻¹) * u * γ = u * (γ * e⁻¹) := by
  have : star e * u * γ = u * e := Units.ext (by
    have h : star γ.val * u * γ = u := congrArg Units.val hu
    show star e.val * u * γ = u * e.val
    rw [he, star_add, add_mul, add_mul, h, star_one, one_mul, mul_add, mul_one, add_comm])
  rw [star_mul, star_inv, mul_assoc, mul_assoc, ← mul_assoc _ u, hu, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    ← mul_assoc, this]; group
theorem d0_mul {γ e : Bˣ} (he : e.val = 1 + γ.val) : (γ * e⁻¹).val * (1 + γ.val) = γ.val := by
  rw [← he]; simp

theorem R_good (hn : Odd n) (lh : HermitianCongruenceUnitsAreNorms Z) (fl' : PointwiseFundamentalLemma Z) (ix : Idx C) (rc : Rec C) (hT : Test Z L f) {γ e h₀ : Bˣ}
    (hγ : γ ≠ -1) (he : e.val = 1 + γ.val) (h1 : star h₀ = h₀) (h2 : star γ * h₀ * γ = h₀)
    (hp : ∀ i, (A.ψ i h₀).PosDef ∨ (-A.ψ i h₀).PosDef) :
    ∃ D k, R (rationalToAdelicUnits A) (dgH C) (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) (Phi Z A b N L hf f) γ D k := by
  obtain ⟨K, _, _, _, _, ι, g, hg, top, sg⟩ := exK (E := E) h1 h2
  haveI : FiniteDimensional E K := .of_injective ι.toLinearMap ι.injective
  have tw : ∀ u : Bˣ, star γ * u * γ = u → ∀ y, star (ι y) * u = u * ι (star y) := fun u hu =>
    K_tw ι top sg (by rw [hg]; exact congrArg Units.val hu)
  have cm : ∀ c : Bˣ, c * γ = γ * c → ∀ y, c * ι y = ι y * c := fun c hc =>
    K_comm ι top (by rw [hg]; exact congrArg Units.val hc)
  have CM := map_star_eq_conj_of_definite ι A Z.N top sg (h := h₀) (by rw [hg]; exact congrArg Units.val h2) hp
  have odd : Odd (Module.finrank E K) := Odd.of_dvd_nat hn.pow (Z.D.dim ▸ (K_fun ι).1)
  have g0 : g ≠ 0 := right_ne_zero_of_mul_eq_one sg
  have e0 : 1 + g ≠ 0 := fun h => e.ne_zero (by rw [he, ← hg, ← map_one ι, ← map_add, h, map_zero])
  let d₀ : Kˣ := Units.mk0 g g0 * (Units.mk0 _ e0)⁻¹
  have i1 : iu ι (Units.mk0 g g0) = γ := Units.ext hg
  have i2 : iu ι d₀ = γ * e⁻¹ := by
    rw [map_mul, map_inv, i1]; congr 2
    exact Units.ext (by rw [he, ← hg, ← map_one ι, ← map_add]; rfl)
  have s0 : star d₀ * Units.mk0 g g0 = d₀ := Units.ext (by
    have : star g = g⁻¹ := eq_inv_of_mul_eq_one_left sg
    have e1 : g + 1 ≠ 0 := add_comm g 1 ▸ e0
    simp [d₀, this]; field_simp; ring)
  obtain ⟨d, hd, hF⟩ := fl' L hf γ hγ
  obtain ⟨ε, rfl⟩ := exists_jF_eq_of_mem_adjoin ι hg hd
  have hF' : ∀ h : Bˣ, star h = h → star γ * h * γ = h → _ := fun h a c =>
    hF (rationalToFiniteAdelicUnits h) (by rw [finiteAdelicAdjoint_rational, a]) (by rw [finiteAdelicAdjoint_rational, ← map_mul, ← map_mul, c])
  obtain ⟨t, k, η, st, hη, hs, pos⟩ := ix K odd CM _ (fin_s ι i1 (tw _ h2) h1 s0 (hF' h₀ h1 h2).1)
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ _ _ => rfl) (InfinitePlace.mk (A.φ i₀))
  have st' : star t.val = t.val := congrArg Units.val st
  have re : ∀ φ : K →+* ℂ, φ t = (φ t).re := fun φ => (Complex.conj_eq_iff_re.1 (by rw [← CM, st'])).symm
  have neg : ∀ i (u : Bˣ), ψu A i (-u) = -ψu A i u := fun i u => Units.ext (map_neg (A.ψ i) u.val)
  have ex : ∀ i, ∃ k : G n, (∀ c : Bˣ, c * ι t = ι t * c → ψu A i c * k = k * ψu A i c) ∧
      ∀ h : Bˣ, star (ι t) * h = h * ι (star t.val) → dgI k * ψu A i (h * iu ι t) * k =
        if η = 1 then ψu A i h else fl A i₀ (fun i => ψu A i h) i := fun i => by
    by_cases hi : η = -1 ∧ i = i₀
    · obtain ⟨k, a, c⟩ := inf_k ι A i (t := -t) (by rw [Units.ext_iff]; simpa using st') fun φ e => by
        have := pos φ
        rw [e, hi.2, if_pos rfl, hi.1] at this
        exact ⟨-(φ t).re, by linarith, by rw [Units.val_neg, map_neg, Complex.ofReal_neg, ← re]⟩
      refine ⟨k, fun c hc => a c (by simpa using hc), fun h hh => ?_⟩
      have := c h (by simpa using hh)
      rw [show iu ι (-t) = -iu ι t from Units.ext (map_neg ι t.val), mul_neg, neg] at this
      rw [if_neg (by rw [hi.1]; norm_num), fl, if_pos hi.2, ← this]; simp
    · obtain ⟨k, a, c⟩ := inf_k ι A i st fun φ e => by
        have := pos φ
        rw [e, A.bij.1.eq_iff] at this
        refine ⟨(φ t).re, ?_, re φ⟩
        rcases hη with h | h
        · simpa [h] using this
        · simpa [show i ≠ i₀ from fun e => hi ⟨h, e⟩] using this
      refine ⟨k, a, fun h hh => (c h hh).trans ?_⟩
      rcases hη with h | h
      · simp [h]
      · simp [fl, show i ≠ i₀ from fun e => hi ⟨h, e⟩]
  choose κ k1 k2 using ex
  have ct : γ * e⁻¹ * iu ι t = iu ι t * (γ * e⁻¹) := by rw [← i2, ← map_mul, ← map_mul, mul_comm]
  refine ⟨iu ι (d₀ * t), (κ, finiteAdelicUnitsMap ι k), fun c hc => Units.ext (cm c hc _),
    fun c hc => Prod.ext (funext fun i => k1 i c (cm c hc _)) (rational_mul_adelicSubfield_comm ι (cm c hc) k), fun u hu => ?_,
    fun h a c x => ?_⟩
  · have : star (iu ι (d₀ * t)) * u = u * iu ι (star (d₀ * t)) := Units.ext (tw u hu _)
    rw [this, ← i1, mul_assoc, ← map_mul, star_mul, st, mul_assoc, s0, mul_comm t]
  · rw [adelicAdjoint_mul, show ∀ a b c d e : AdelicAlgebraUnits A, a * b * c * (d * e) = a * (b * c * d) * e from fun _ _ _ _ _ => by group]
    refine ev_good Z L hf f hn lh rc a (d0_tw he c) (d0_mul he) x ?_ ?_
    · have : ∀ i, (dgH C (κ, finiteAdelicUnitsMap ι k) * rationalToAdelicUnits A (h * iu ι (d₀ * t)) * (κ, finiteAdelicUnitsMap ι k) : AdelicAlgebraUnits A).1 i =
          (if η = 1 then ψu A i h else fl A i₀ (fun i => ψu A i h) i) * ψu A i (γ * e⁻¹) := fun i => by
        show dgI (κ i) * ψu A i (h * iu ι (d₀ * t)) * κ i = _
        rw [← k2 i h (tw h c _), map_mul (iu ι), i2, ct, ← mul_assoc h, map_mul, ← mul_assoc, mul_assoc _ _ (κ i),
          k1 i _ (congrArg Units.val ct), mul_assoc, mul_assoc, mul_assoc]
      by_cases h : η = 1
      · exact .inl (funext fun i => by rw [this, if_pos h])
      · exact .inr (funext fun i => by rw [this, if_neg h])
    · show finiteAdelicTestFunction Z L hf f (_ * (dgF C (finiteAdelicUnitsMap ι k) * rationalToFiniteAdelicUnits (h * iu ι (d₀ * t)) * finiteAdelicUnitsMap ι k) * _) = _
      rw [fin_k ι (tw h c) hs]
      exact (hF' h a c).2 f hT x.2

theorem R_ex (hn : Odd n) (hN : 0 < N) (lh : HermitianCongruenceUnitsAreNorms Z) (fl' : PointwiseFundamentalLemma Z) (ix : Idx C) (rc : Rec C) (hT : Test Z L f)
    (γ : Bˣ) : ∃ D k, R (rationalToAdelicUnits A) (dgH C) (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) (Phi Z A b N L hf f) γ D k := by
  by_cases hγ : γ = -1
  · obtain ⟨a, ha⟩ : ∃ a : E, star a ≠ a := by
      by_contra! h
      exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
    let D : Bˣ := Units.mk0 (algebraMap E B (a - star a)) ((_root_.map_ne_zero _).2 (sub_ne_zero.2 ha.symm))
    have c : ∀ c, c * D = D * c := fun c => Units.ext (Algebra.commutes _ c.val).symm
    have s : star D = -D := Units.ext (by
      show star (algebraMap E B (a - star a)) = -algebraMap E B (a - star a)
      rw [star_alg, ← map_neg]; simp)
    subst hγ
    refine ⟨D, 1, fun x _ => c x, by simp, fun u _ => by simp [s, c], fun h h1 _ x => ?_⟩
    rw [one_mul]
    exact ev_neg Z L hf f hn.pos hN (by simp [star_mul, s, h1, c]) x
  have e0 : 1 + γ.val ≠ 0 := fun h => hγ (Units.ext (eq_neg_of_add_eq_zero_right h))
  let e := Units.mk0 _ e0
  have he : e.val = 1 + γ.val := rfl
  by_cases hb : ∃ h : Bˣ, star h = h ∧ star γ * h * γ = h ∧ ∀ i, (A.ψ i h).PosDef ∨ (-A.ψ i h).PosDef
  · obtain ⟨h, h1, h2, h3⟩ := hb
    exact R_good Z A b N i₀ L hf f hn lh fl' ix rc hT hγ he h1 h2 h3
  refine ⟨γ * e⁻¹, 1, fun c hc => ?_, by simp, fun u hu => d0_tw he hu, fun h h1 h2 x => ?_⟩
  · have : Commute c e := Units.ext (by
      have : c.val * γ = γ * c := congrArg Units.val hc
      simp only [Units.val_mul, he, mul_add, add_mul, this, mul_one, one_mul])
    exact Commute.mul_right hc this.inv_right
  · rw [one_mul]
    exact ev_bad Z L hf f h1 (d0_tw he h2) (d0_mul he) x fun q => hb ⟨h, h1, h2, q⟩

def rt2 : AdelicAlgebraUnits A := (fun _ => Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (√2 : ℝ) (by simp)), 1)
theorem rat_inj : Function.Injective (rationalToFiniteAdelicUnits : Bˣ →* FiniteAdelicUnits E B) := fun _ _ h =>
  Units.ext (incl_inj (congrArg Units.val h))
end G1
open G1

theorem tG1 : ClassOrbitalIntegralStatement := by
  intro n E _ _ _ B _ _ _ _ _ C S Z A hn h2 so _ lh fl' ix rc b N hN i₀ L hf d f hT cφ bd
  have := so.tg; have := so.t2; have := d.haar
  haveI : BorelSpace (AdelicAlgebraUnits A) := ⟨rfl⟩
  have inj : ∀ (u : Bˣ) (k : ℤ), rationalToAdelicUnits A u = two A ^ k → u = 1 ∧ k = 0 := fun u k h => by
    have e : u = 1 := rat_inj (E := E) ((congrArg Prod.snd h).trans (by simp [two]))
    refine ⟨e, ?_⟩
    have := congrArg (fun x : AdelicAlgebraUnits A => x.1 i₀) h
    simp only [e, map_one, two, Prod.pow_fst, Pi.pow_apply, ← map_zpow] at this
    have := congrArg (fun x : G n => x.val ⟨0, hn.pos⟩ ⟨0, hn.pos⟩) this
    have sc : ∀ u : ℂˣ, (Matrix.GeneralLinearGroup.scalar (Fin n) u).val ⟨0, hn.pos⟩ ⟨0, hn.pos⟩ = u :=
      fun u => by simp
    have h3 : (2 : ℝ) ^ k = 1 := by
      simp only [sc] at this
      simp at this
      simpa using congrArg norm this.symm
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h3
  haveI : Countable Bˣ := by
    have := so.cnt
    exact Function.Injective.countable (f := fun u => (⟨rationalToAdelicUnits A u, Subgroup.mem_sup_left ⟨u, rfl⟩⟩ : Gam A))
      fun u v h => rat_inj (E := E) (congrArg (fun x : Gam A => x.1.2) h)
  refine abs_main (ρ := rationalToAdelicUnits A) (z := two A) so.dg_mul (fun u => so.involutionRational u) so.continuousInvolution cφ
    (R_ex Z A b N i₀ L hf f (hn.odd_of_ne_two h2) hN lh fl' ix rc hT) (w := rt2 A) (fun x => ?_) ?_ ?_ inj
    d.ms d.fd ?_
  · exact Prod.ext (funext fun i => Units.ext (Matrix.scalar_commute _ (fun _ => .all _ _) _).eq) (by simp [rt2])
  · refine Prod.ext (funext fun i => Units.ext ?_) (Units.ext (dagger_one _ _))
    simp [rt2, dgH, dgI]
  · refine Prod.ext (funext fun i => Units.ext ?_) (by simp [rt2, two])
    simp [rt2, two, ← Complex.ofReal_mul]
  · obtain ⟨Q, hQ, hD⟩ := d.cpt
    obtain ⟨M, hM⟩ := bd _ (hQ.union (hQ.image so.continuousInvolution))
    calc _ ≤ ∫⁻ _ in d.D, ENNReal.ofReal M ∂d.μ := setLIntegral_mono' d.ms fun x hx => ?_
      _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hD).trans_lt hQ.measure_lt_top)
    obtain ⟨s, t⟩ := hM _ (.inr ⟨x, hD hx, rfl⟩) _ (.inl (hD hx))
    simp only [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s).symm.trans_le (ENNReal.ofReal_le_ofReal t)
end UnitaryTraceComparison
end
end
