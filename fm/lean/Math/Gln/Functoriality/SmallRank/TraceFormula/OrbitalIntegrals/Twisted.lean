import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Herbrand
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Unitary
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.TwistedConjugacy
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.InertAndSplitPlaces
section
open Polynomial Matrix Topology Filter
open UnitaryBaseChange (twistedNorm₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {N : ℕ}

variable (K N) in
def IntegralGeneralLinear₂ [IsUltrametricDist K] : Subgroup (GL (Fin N) K) where
  carrier := {g | (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1}
  one_mem' := ⟨fun i j => (IntegralMatrixSubring₃ K N).one_mem i j, fun i j => by rw [inv_one]; exact (IntegralMatrixSubring₃ K N).one_mem i j⟩
  mul_mem' {a b} ha hb := ⟨fun i j => (IntegralMatrixSubring₃ K N).mul_mem ha.1 hb.1 i j, fun i j => by
    rw [_root_.mul_inv_rev]; exact (IntegralMatrixSubring₃ K N).mul_mem hb.2 ha.2 i j⟩
  inv_mem' {a} ha := ⟨ha.2, fun i j => by rw [inv_inv]; exact ha.1 i j⟩

theorem mem_integralGeneralLinear_iff_norm_le_one [IsUltrametricDist K] {g : GL (Fin N) K} : g ∈ IntegralGeneralLinear₂ K N ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1 := Iff.rfl

theorem mem_KO_of_norm_le_one_of_norm_det_eq_one [IsUltrametricDist K] {g : GL (Fin N) K} (h1 : ∀ i j, ‖g.val i j‖ ≤ 1) (h2 : ‖g.val.det‖ = 1) : g ∈ IntegralGeneralLinear₂ K N :=
  ⟨h1, fun i j => by
    have := inv_mem' (IntegralMatrixSubring₃ K N) le_rfl (fun c hc i j => by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hc]) (x := g.val) h1 h2
    rw [Matrix.coe_units_inv]; exact this i j⟩

theorem norm_det_eq_one_of_mem_integralGeneralLinear [IsUltrametricDist K] {g : GL (Fin N) K} (h : g ∈ IntegralGeneralLinear₂ K N) : ‖g.val.det‖ = 1 := by
  have e : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
  have b : ∀ x : GL (Fin N) K, (∀ i j, ‖x.val i j‖ ≤ 1) → ‖x.val.det‖ ≤ 1 := fun x hx => by
    have := charpoly_int (K := K) (x := x.val) hx 0
    rw [Matrix.det_eq_sign_charpoly_coeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact this
  have b1 := b g h.1
  have b2 := b g⁻¹ h.2
  nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

theorem star_mem_integralGeneralLinear [IsUltrametricDist K] (hiso : ∀ x : K, ‖star x‖ = ‖x‖) {g : GL (Fin N) K} (h : g ∈ IntegralGeneralLinear₂ K N) : star g ∈ IntegralGeneralLinear₂ K N :=
  ⟨fun i j => by
    show ‖(star g.val) i j‖ ≤ 1
    rw [Matrix.star_apply, hiso]; exact h.1 j i,
   fun i j => by
    rw [← star_inv]
    show ‖(star (g⁻¹).val) i j‖ ≤ 1
    rw [Matrix.star_apply, hiso]; exact h.2 j i⟩

theorem exists_star_mul_self_eq_of_hermitian_unit (h : IsUnramifiedQuadratic₂ K q ϖ) (hN : N ≤ q) [IsUltrametricDist K] {y z : GL (Fin N) K} (hy : y ∈ IntegralGeneralLinear₂ K N)
    (hu : star y * y = 1) (hz : z.val ∈ Og y.val) (hd : ‖z.val.det‖ = 1) (hh : star z = z) :
    ∃ v ∈ IntegralGeneralLinear₂ K N, v.val ∈ Og y.val ∧ star v * v = z ∧ v * star v = z := by
  obtain ⟨u, h1, h2, h3, h4⟩ := nrm h hN (γ := y.val) (congrArg Units.val hu) hy.1 hz hd (congrArg Units.val hh)
  obtain ⟨v, rfl⟩ := (Matrix.isUnit_iff_isUnit_det u).2 (isUnit_iff_ne_zero.2 fun e => by simp [e] at h2)
  exact ⟨v, mem_KO_of_norm_le_one_of_norm_det_eq_one (Og_le_Bs hy.1 h1) h2, h1, Units.ext h3, Units.ext h4⟩

theorem unit_of_det {x : Matrix (Fin N) (Fin N) K} (hd : ‖x.det‖ = 1) : IsUnit x :=
  (Matrix.isUnit_iff_isUnit_det x).2 (isUnit_iff_ne_zero.2 fun e => by simp [e] at hd)

theorem twistedNorm_star_mul_mul {R : Type} [Ring R] [StarRing R] (x δ : Rˣ) : twistedNorm₂ (star x * δ * x) = x⁻¹ * twistedNorm₂ δ * x := by
  simp only [twistedNorm₂, star_mul, star_star, _root_.mul_inv_rev]; group

theorem exists_twistedConj_eq_aeval_twistedNorm (h : IsUnramifiedQuadratic₂ K q ϖ) (hN : N ≤ q) [IsUltrametricDist K] {A : GL (Fin N) K} (hA : A ∈ IntegralGeneralLinear₂ K N) :
    ∃ k ∈ IntegralGeneralLinear₂ K N, twistedNorm₂ (star k * A * k) ∈ IntegralGeneralLinear₂ K N ∧ ‖(star k * A * k).val.det‖ = 1 ∧ ∃ p : K[X],
      (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (star k * A * k).val = aeval (twistedNorm₂ (star k * A * k)).val p := by
  set G := twistedNorm₂ A with hG
  have hGK : G ∈ IntegralGeneralLinear₂ K N := mul_mem (inv_mem (star_mem_integralGeneralLinear h.iso hA)) hA
  obtain ⟨ξ, hξ1, hξ⟩ := exists_integral_det_norm_eq_one h hN G.val hGK.1
  set d₀m := ξ • (1 : Matrix (Fin N) (Fin N) K) + star ξ • G.val with hd₀m
  obtain ⟨d₀, hd₀⟩ := unit_of_det hξ
  have hd₀K : d₀ ∈ IntegralGeneralLinear₂ K N := mem_KO_of_norm_le_one_of_norm_det_eq_one (fun i j => by
      rw [hd₀]
      have : d₀m ∈ IntegralMatrixSubring₃ K N := (IntegralMatrixSubring₃ K N).add_mem (fun a b => by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_one₀ hξ1 (norm_nonneg _) ((IntegralMatrixSubring₃ K N).one_mem a b))
        (fun a b => by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, h.iso]
          exact mul_le_one₀ hξ1 (norm_nonneg _) (hGK.1 a b))
      exact this i j) (by rw [hd₀]; exact hξ)
  let H : GL (Fin N) K := A * d₀⁻¹
  have hHK : H ∈ IntegralGeneralLinear₂ K N := mul_mem hA (inv_mem hd₀K)
  have sA : (star A).val = star A.val := rfl
  have e1 : (star A).val * d₀.val = star d₀.val * A.val := by
    rw [hd₀, hd₀m, star_add, star_smul, star_smul, star_one, star_star, sA, mul_add, add_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, one_mul, ← sA, ← Units.coe_star G]
    have g1 : (star A).val * G.val = A.val := by
      rw [hG, twistedNorm₂, ← Units.val_mul, mul_inv_cancel_left]
    have g2 : (star G).val * A.val = (star A).val := by
      rw [hG, twistedNorm₂, star_mul, star_inv, ← Units.val_mul]
      congr 1
      simp only [star_star]; group
    rw [g1, g2, add_comm]
  have hH : star H = H := by
    have e2 : star A * d₀ = star d₀ * A := Units.ext e1
    show star (A * d₀⁻¹) = A * d₀⁻¹
    rw [star_mul, star_inv]
    have : (star d₀)⁻¹ * star A = A * d₀⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e2]; group
    exact this
  obtain ⟨k₀, hk1, hk2, hk3⟩ := herm h H.val hHK.1 (norm_det_eq_one_of_mem_integralGeneralLinear hHK) (congrArg Units.val hH)
  obtain ⟨k₁, rfl⟩ := unit_of_det hk2
  have hk₁K : k₁ ∈ IntegralGeneralLinear₂ K N := mem_KO_of_norm_le_one_of_norm_det_eq_one hk1 hk2
  have hkk : star k₁ * k₁ = H := Units.ext hk3
  refine ⟨k₁⁻¹, inv_mem hk₁K, ?_⟩
  have hd : star k₁⁻¹ * A * k₁⁻¹ = k₁ * d₀ * k₁⁻¹ := by
    have : A = star k₁ * k₁ * d₀ := by rw [hkk]; show A = A * d₀⁻¹ * d₀; group
    rw [star_inv]
    conv_lhs => rw [this]
    group
  have hn : twistedNorm₂ (star k₁⁻¹ * A * k₁⁻¹) = k₁ * G * k₁⁻¹ := by
    rw [twistedNorm_star_mul_mul, inv_inv]
  rw [hn, hd]
  have hyK : k₁ * G * k₁⁻¹ ∈ IntegralGeneralLinear₂ K N := mul_mem (mul_mem hk₁K hGK) (inv_mem hk₁K)
  have hdK : k₁ * d₀ * k₁⁻¹ ∈ IntegralGeneralLinear₂ K N := mul_mem (mul_mem hk₁K hd₀K) (inv_mem hk₁K)
  refine ⟨hyK, norm_det_eq_one_of_mem_integralGeneralLinear hdK, C ξ + C (star ξ) * X, ?_, ?_⟩
  · have hC : ∀ c : K, ‖c‖ ≤ 1 → C c ∈ IntegralPolynomialSubring K := fun c hc n => by rw [coeff_C]; split_ifs <;> simp [hc]
    have hX : (X : K[X]) ∈ IntegralPolynomialSubring K := fun n => by rw [coeff_X]; split_ifs <;> simp
    exact (IntegralPolynomialSubring K).add_mem (hC _ hξ1) ((IntegralPolynomialSubring K).mul_mem (hC _ (by rwa [h.iso])) hX)
  · have hu : k₁.val * (k₁⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [map_add, map_mul, aeval_C, aeval_X, Units.val_mul, hd₀, hd₀m, ← Algebra.smul_def,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hu, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {G Y : Type} [Group G] [Nonempty Y] (T U : Subgroup G) (s : Setoid Y) (Rel : G → Y → Prop)

def fR (d : DoubleCoset.Quotient (T : Set G) U) : Quotient s := Quotient.mk s (Classical.epsilon (Rel d.out))

variable {T U s Rel}

theorem fR_rel {d : DoubleCoset.Quotient (T : Set G) U} (h : ∃ y, Rel d.out y) : ∃ y, Rel d.out y ∧ s.r (fR T U s Rel d).out y :=
  ⟨_, Classical.epsilon_spec h, Quotient.exact (Quotient.out_eq _)⟩

theorem fR_inj {p : G → Prop} (h1 : ∀ x, p x → ∃ y, Rel x y)
    (h4 : ∀ x x' y y', Rel x y → Rel x' y' → (DoubleCoset.mk T U x = DoubleCoset.mk T U x' ↔ s.r y y')) :
    Set.InjOn (fR T U s Rel) {d | p d.out} := fun d hd d' hd' e => by
  obtain ⟨y, r, c⟩ := fR_rel (s := s) (h1 _ hd)
  obtain ⟨y', r', c'⟩ := fR_rel (s := s) (h1 _ hd')
  rw [e] at c
  have : s.r y y' := s.trans (s.symm c) c'
  have := (h4 _ _ _ _ r r').2 this
  rwa [DoubleCoset.out_eq', DoubleCoset.out_eq'] at this

theorem fin_rel {p : G → Prop} (h1 : ∀ x, p x → ∃ y, Rel x y)
    (h4 : ∀ x x' y y', Rel x y → Rel x' y' → (DoubleCoset.mk T U x = DoubleCoset.mk T U x' ↔ s.r y y'))
    {S : Set (Quotient s)} (hS : S.Finite) (h : ∀ x y, p x → Rel x y → Quotient.mk s y ∈ S) :
    {d : DoubleCoset.Quotient (T : Set G) U | p d.out}.Finite :=
  Set.Finite.of_injOn (f := fR T U s Rel) (fun d hd => by
    obtain ⟨y, r, c⟩ := fR_rel (s := s) (h1 _ hd)
    have e : Quotient.mk s y = fR T U s Rel d := (Quotient.sound (s.symm c)).trans (Quotient.out_eq _)
    exact e ▸ h _ _ hd r) (fR_inj h1 h4) hS

theorem sum_rel (a : G → ℂ) (b : Y → ℂ) (A : Y → Prop) {p : G → Prop} (hap : ∀ x, a x ≠ 0 → p x)
    (ha : ∀ x x', DoubleCoset.mk T U x = DoubleCoset.mk T U x' → a x = a x')
    (h1 : ∀ x, p x → ∃ y, Rel x y) (h2 : ∀ y, A y → b y ≠ 0 → ∃ x, Rel x y) (h3 : ∀ x y, Rel x y → A y ∧ a x = b y)
    (h4 : ∀ x x' y y', Rel x y → Rel x' y' → (DoubleCoset.mk T U x = DoubleCoset.mk T U x' ↔ s.r y y'))
    (hb : ∀ y y', s.r y y' → b y = b y' ∧ (A y ↔ A y')) :
    ∑ᶠ d : DoubleCoset.Quotient (T : Set G) U, a d.out = ∑ᶠ c ∈ {c : Quotient s | A c.out}, b c.out := by
  rw [← finsum_mem_support (fun d : DoubleCoset.Quotient (T : Set G) U => a d.out),
    ← finsum_mem_inter_support (fun c : Quotient s => b c.out)]
  have hp : ∀ d : DoubleCoset.Quotient (T : Set G) U, a d.out ≠ 0 → p d.out := fun d h => hap _ h
  refine finsum_mem_eq_of_bijOn (fR T U s Rel) ⟨fun d hd => ?_, fun d hd d' hd' e => ?_, fun c hc => ?_⟩ fun d hd => ?_
  · obtain ⟨y, r, c⟩ := fR_rel (s := s) (h1 _ (hp d hd))
    obtain ⟨e1, e2⟩ := hb _ _ c
    obtain ⟨f1, f2⟩ := h3 _ _ r
    refine ⟨e2.2 f1, ?_⟩
    show b _ ≠ 0
    rw [e1, ← f2]; exact hd
  · exact fR_inj (p := fun x => a x ≠ 0) (fun x hx => h1 x (hap x hx)) h4 hd hd' e
  · obtain ⟨hA, hb0⟩ := hc
    obtain ⟨x, hx⟩ := h2 _ hA hb0
    let d : DoubleCoset.Quotient (T : Set G) U := DoubleCoset.mk T U x
    have em : DoubleCoset.mk T U d.out = DoubleCoset.mk T U x := CompatibilityTheory.DoubleCoset.out_eq' _ _ _
    have hd : a d.out ≠ 0 := by
      rw [ha _ _ em, (h3 _ _ hx).2]; exact hb0
    refine ⟨d, hd, ?_⟩
    obtain ⟨y, r, cc⟩ := fR_rel (s := s) (h1 _ (hp d hd))
    have := (h4 _ _ _ _ r hx).1 em
    exact (Quotient.out_eq _).symm.trans ((Quotient.sound (s.trans cc this)).trans (Quotient.out_eq c))
  · obtain ⟨y, r, c⟩ := fR_rel (s := s) (h1 _ (hp d hd))
    rw [(hb _ _ c).1, (h3 _ _ r).2]
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem cPc (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem star_one_at {g : SimpleTraceFormula.GF E N} {w : Pl E} (h : cp (cP w) g = 1) : cp w (star g) = 1 := by
  rw [localComponent_star (cPc w), h, map_one, inv_one]

theorem star_K {g : SimpleTraceFormula.GF E N} {w : Pl E} (h : cp (cP w) g ∈ Kw (cP w) N) : cp w (star g) ∈ Kw w N := by
  rw [localComponent_star (cPc w)]; exact inv_mem (conjugateTransposeInverse_mem_maximalCompact _ h)

theorem star_Kf {g : SimpleTraceFormula.GF E N} (h : g ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) : star g ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) :=
  AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => star_K (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h _)

theorem places (W : UnitaryTraceComparison.Half E) (w : Pl E) : cP w = w ∨ w ∈ W.W ∨ cP w ∈ W.W := by
  by_cases h : cP w = w
  · exact Or.inl h
  · exact Or.inr ((W.spec w).1 h)

def IsAdmissibleTwist₂ (W : UnitaryTraceComparison.Half E) (d : SimpleTraceFormula.GF E N) : Prop :=
  (∀ w, cP w = w → cp w (twistedNorm₂ d) ∈ Kw w N ∧ ‖(cp w d).val.det‖ = 1 ∧ ∃ p : (Fv E w)[X],
    (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w (twistedNorm₂ d)).val p) ∧ ∀ w, cP w ∈ W.W → cp w d = 1

variable {W : UnitaryTraceComparison.Half E}

theorem localComponent_twistedNorm_of_admissible {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) {w : Pl E} (hw : w ∈ W.W) : cp w (twistedNorm₂ d) = cp w d := by
  have : cp w (star d) = 1 := star_one_at (h.2 _ (by rwa [cPc]))
  rw [twistedNorm₂, map_mul, map_inv, this, inv_one, one_mul]

theorem comm_w {w : Pl E} (x : Matrix (Fin N) (Fin N) (Fv E w)) (p : (Fv E w)[X]) : Commute (aeval x p) x := by
  show aeval x p * x = x * aeval x p
  have : aeval x (p * X) = aeval x (X * p) := by rw [mul_comm]
  simpa using this

theorem IsAdmissibleTwist₂.comm {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) : Commute d (twistedNorm₂ d) := by
  refine finiteAdelicGL_ext₂ (E := E) fun w => ?_
  rw [map_mul, map_mul]
  rcases places W w with e | e | e
  · obtain ⟨-, -, p, -, hp⟩ := h.1 w e
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hp]; exact (comm_w _ p).eq
  · rw [localComponent_twistedNorm_of_admissible h e]
  · rw [h.2 w e, one_mul, mul_one]

theorem twistedNorm_mem_unitary_of_commute {R : Type} [Ring R] [StarRing R] {d : Rˣ} (h : Commute d (twistedNorm₂ d)) : twistedNorm₂ d ∈ UnitarySubgroupOfUnits R := by
  show star (twistedNorm₂ d) * twistedNorm₂ d = 1
  have e := h.eq
  have s : star (twistedNorm₂ d) = star d * d⁻¹ := by simp [twistedNorm₂, star_mul, star_inv]
  rw [s]
  rw [twistedNorm₂] at e ⊢
  have c : d * (star d)⁻¹ = (star d)⁻¹ * d := mul_right_cancel (b := d) (by simpa [mul_assoc] using e)
  calc star d * d⁻¹ * ((star d)⁻¹ * d) = star d * (d⁻¹ * ((star d)⁻¹ * d)) := by group
    _ = star d * (d⁻¹ * (d * (star d)⁻¹)) := by rw [c]
    _ = 1 := by group

theorem IsAdmissibleTwist₂.uu {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) : twistedNorm₂ d ∈ FiniteAdelicUnitaryGroup₂ E N := twistedNorm_mem_unitary_of_commute h.comm

theorem IsAdmissibleTwist₂.mem (hO : LocalOrbitalIntegralBasics) {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) {w : Pl E} (hw : w ∉ W.W) : cp w d ∈ Kw w N := by
  rcases places W w with e | e | e
  · obtain ⟨h1, h2, p, hp, e2⟩ := h.1 w e
    refine ((hO E w N).1 _).2 ⟨fun i j => ?_, h2⟩
    rw [e2]
    exact TwistedConjugacyHermitianForms.ent _ (fun x y => IsUltrametricDist.norm_add_le_max x y) (((hO E w N).1 _).1 h1).1 p hp i j
  · exact absurd e hw
  · rw [h.2 w e]; exact one_mem _

theorem fH_eq_fG_nrmT (hO : LocalOrbitalIntegralBasics) {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) (τ : ProductTestFunction₅ E N) : fH W τ d = fG W τ (twistedNorm₂ d) := by
  unfold fH fG
  rw [if_pos fun w hw => h.mem hO hw, if_pos fun w hw => (h.1 w hw).1]

theorem fH_star_mul_mul_of_mem_Kf (τ : ProductTestFunction₅ E N) {k : SimpleTraceFormula.GF E N} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) (y : SimpleTraceFormula.GF E N) :
    fH W τ (star k * y * k) = fH W τ y := by
  have hk' : ∀ w, cp w k ∈ Kw w N := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hk
  have hs : ∀ w, cp w (star k) ∈ Kw w N := AutomorphicRepresentationsGL.Loc.mem_Kf.1 (star_Kf hk)
  have h2 : ∀ w, cp w (star k * y * k) ∈ Kw w N ↔ cp w y ∈ Kw w N := fun w => by
    rw [map_mul, map_mul]
    constructor
    · intro h
      have := mul_mem (mul_mem (inv_mem (hs w)) h) (inv_mem (hk' w))
      simpa [mul_assoc] using this
    · intro h
      exact mul_mem (mul_mem (hs w) h) (hk' w)
  have h1 : ∀ w, τ.f w (cp w (twistedNorm₂ (star k * y * k))) = τ.f w (cp w (twistedNorm₂ y)) := fun w => by
    rw [TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, map_mul, map_mul, map_inv]
    have := (τ.cj w).2 _ (inv_mem (hk' w)) (cp w (twistedNorm₂ y))
    rwa [inv_inv] at this
  simp only [fH, h1, h2]

def TwistedOrbitIntegrand (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (D X : SimpleTraceFormula.GF E N) : ℂ := fH W τ (star X * D * X)

theorem FG_left (τ : ProductTestFunction₅ E N) {D t : SimpleTraceFormula.GF E N} (ht : star t * D * t = D) (X : SimpleTraceFormula.GF E N) :
    TwistedOrbitIntegrand W τ D (t * X) = TwistedOrbitIntegrand W τ D X := by
  unfold TwistedOrbitIntegrand
  congr 1
  rw [star_mul]
  calc star X * star t * D * (t * X) = star X * (star t * D * t) * X := by group
    _ = _ := by rw [ht]

theorem FG_right (τ : ProductTestFunction₅ E N) (D : SimpleTraceFormula.GF E N) {k : SimpleTraceFormula.GF E N} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) (X : SimpleTraceFormula.GF E N) :
    TwistedOrbitIntegrand W τ D (X * k) = TwistedOrbitIntegrand W τ D X := by
  unfold TwistedOrbitIntegrand
  rw [← fH_star_mul_mul_of_mem_Kf τ hk (star X * D * X), star_mul]
  congr 1
  group
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E}

theorem loc (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) (w : Pl E) (h : cP w = w) :
    ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ ∧ N ≤ q := by
  obtain ⟨q, ϖ, hq, e, -⟩ := hL E hU w h
  have := hB.2 w h
  rw [← e] at this
  exact ⟨q, ϖ, hq, by exact_mod_cast (abs_le_of_sq_le_sq' this (by positivity)).2⟩

def IsAdmissibleAtInertPlace {w : Pl E} (d : SimpleTraceFormula.GF E N) (h : cP w = w) : Prop := cp w (twistedNorm₂ d) ∈ Kw w N ∧ ‖(cp w d).val.det‖ = 1 ∧
  ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w (twistedNorm₂ d)).val p

def cI {w : Pl E} (h : cP w = w) : SimpleTraceFormula.GF E N →* GL (Fin N) (InertCompletion w h) := cp w

theorem inertComponent_star {w : Pl E} (h : cP w = w) (g : SimpleTraceFormula.GF E N) : cI h (star g) = star (cI h g) :=
  Units.ext (Matrix.ext fun i j => DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _)

theorem inertComponent_twistedNorm {w : Pl E} (h : cP w = w) (g : SimpleTraceFormula.GF E N) : cI h (twistedNorm₂ g) = twistedNorm₂ (cI h g) := by
  simp only [twistedNorm₂, map_mul, map_inv, inertComponent_star]

theorem mem_integralGeneralLinear_inertCompletion_iff {w : Pl E} (h : cP w = w) [IsUltrametricDist (InertCompletion w h)] {x : GLv (Fin N) w} :
    (x : GL (Fin N) (InertCompletion w h)) ∈ IntegralGeneralLinear₂ (InertCompletion w h) N ↔ x ∈ Kw w N := (SymplecticTransfer.mem_integralGLSubgroup (v := w) (ι := Fin N)).symm

theorem not_mem_half_of_conj_mem {w : Pl E} (c : cP w ∈ W.W) : w ∉ W.W := fun e =>
  W.disj _ c (by rw [show AutomorphyLiftingStatement.conjPlace E (cP w) = w from cPc w]; exact e)

theorem exAd (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) {δ' : SimpleTraceFormula.GF E N}
    (hδ : ∀ w, w ∉ W.W → cp w δ' ∈ Kw w N) : ∃ k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), IsAdmissibleTwist₂ W (star k * δ' * k) := by
  have l : ∀ w (h : cP w = w), ∃ k : GL (Fin N) (InertCompletion w h), (k : GLv (Fin N) w) ∈ Kw w N ∧
      ∀ g : SimpleTraceFormula.GF E N, cI h g = k → IsAdmissibleAtInertPlace (star g * δ' * g) h := by
    intro w h
    obtain ⟨q, ϖ, hq, hNq⟩ := loc hL hU hB w h
    haveI := hq.ultra
    have hw : w ∉ W.W := fun e => W_ne W e h
    obtain ⟨k, h1, h2, h3, p, h4, h5⟩ := exists_twistedConj_eq_aeval_twistedNorm hq hNq ((mem_integralGeneralLinear_inertCompletion_iff h).2 (hδ w hw))
    refine ⟨k, (mem_integralGeneralLinear_inertCompletion_iff h).1 h1, fun g e => ?_⟩
    have e1 : cI h (star g * δ' * g) = star k * cI h δ' * k := by
      rw [map_mul, map_mul, inertComponent_star, e]
    have e2 : cI h (twistedNorm₂ (star g * δ' * g)) = twistedNorm₂ (star k * cI h δ' * k) := by
      rw [inertComponent_twistedNorm, e1]
    refine ⟨(mem_integralGeneralLinear_inertCompletion_iff h).1 (e2 ▸ h2), ?_, p, h4, ?_⟩
    · have := congrArg (fun x : GL (Fin N) (InertCompletion w h) => ‖x.val.det‖) e1
      exact this.trans h3
    · have a := congrArg Units.val e1
      have b := (congrArg Units.val e2).symm
      exact a.trans (h5.trans (congrArg (fun m => aeval m p) b))
  choose kl kl1 kl2 using l
  let kk : ∀ w : Pl E, GLv (Fin N) w := fun w => if h : cP w = w then kl w h else if cP w ∈ W.W then (cp w δ')⁻¹ else 1
  have k1 : ∀ w (h : cP w = w), kk w = kl w h := fun w h => dif_pos h
  have k2 : ∀ w (h : ¬ cP w = w), cP w ∈ W.W → kk w = (cp w δ')⁻¹ := fun w h c => (dif_neg h).trans (if_pos c)
  have k3 : ∀ w (h : ¬ cP w = w), cP w ∉ W.W → kk w = 1 := fun w h c => (dif_neg h).trans (if_neg c)
  have hkK : ∀ w, kk w ∈ Kw w N := fun w => by
    by_cases h : cP w = w
    · rw [k1 w h]; exact kl1 w h
    · by_cases c : cP w ∈ W.W
      · rw [k2 w h c]; exact inv_mem (hδ w (not_mem_half_of_conj_mem c))
      · rw [k3 w h c]; exact one_mem _
  obtain ⟨k, hk⟩ := hS.glue kk (.of_forall hkK)
  have hkf : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => (hk w).symm ▸ hkK w
  refine ⟨k, hkf, fun w h => kl2 w h k ?_, fun w hc => ?_⟩
  · show cp w k = _
    rw [hk, k1 w h]
  · have hne : cP w ≠ w := fun e => W_ne W hc (congrArg cP e)
    have h1 : cp w k = (cp w δ')⁻¹ := by rw [hk, k2 w hne hc]
    have h2 : cp (cP w) k = 1 := by
      have n1 : ¬ cP (cP w) = cP w := W_ne W hc
      have n2 : cP (cP w) ∉ W.W := W.disj _ hc
      rw [hk, k3 _ n1 n2]
    rw [map_mul, map_mul, star_one_at h2, h1]; simp

theorem exists_isAdmissibleTwist_twistedNorm_eq (hS : SimpleTraceFormula.Soft E N) {d : SimpleTraceFormula.GF E N} (hc : Commute d (twistedNorm₂ d))
    (h1 : ∀ w, cP w = w → cp w (twistedNorm₂ d) ∈ Kw w N ∧ ‖(cp w d).val.det‖ = 1 ∧ ∃ p : (Fv E w)[X],
      (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w (twistedNorm₂ d)).val p) :
    ∃ g : SimpleTraceFormula.GF E N, twistedNorm₂ (star g * d * g) = twistedNorm₂ d ∧ IsAdmissibleTwist₂ W (star g * d * g) := by
  let gg : ∀ w : Pl E, GLv (Fin N) w := fun w => if cP w ∈ W.W then (cp w d)⁻¹ else 1
  obtain ⟨g, hg⟩ := hS.glue gg (by
    filter_upwards [hS.ae d] with w hw
    simp only [gg]; split_ifs
    · exact inv_mem hw
    · exact one_mem _)
  have hcomm : Commute g (twistedNorm₂ d) := finiteAdelicGL_ext₂ (E := E) fun w => by
    rw [map_mul, map_mul, hg]
    simp only [gg]
    split_ifs with c
    · have := (hc.map (cp w)).inv_left
      exact this.eq
    · simp
  have hn : twistedNorm₂ (star g * d * g) = twistedNorm₂ d := by
    rw [TwistedConjugacyHermitianForms.nrmT_twisted_conj₂]
    calc g⁻¹ * twistedNorm₂ d * g = g⁻¹ * (twistedNorm₂ d * g) := by group
      _ = g⁻¹ * (g * twistedNorm₂ d) := by rw [hcomm.eq]
      _ = _ := by group
  have n1 : ∀ w, cP w ∉ W.W → cp w g = 1 := fun w c => by rw [hg]; simp only [gg, if_neg c]
  have n2 : ∀ w, w ∉ W.W → cp w (star g) = 1 := fun w c => star_one_at (n1 _ (by rwa [cPc]))
  refine ⟨g, hn, fun w h => ?_, fun w hc' => ?_⟩
  · rw [hn]
    have a1 : cp w g = 1 := n1 w (by rw [h]; exact fun e => W_ne W e h)
    have a2 : cp w (star g) = 1 := n2 w fun e => W_ne W e h
    have : cp w (star g * d * g) = cp w d := by rw [map_mul, map_mul, a1, a2]; simp
    rw [this]; exact h1 w h
  · have a2 : cp w (star g) = 1 := n2 w (not_mem_half_of_conj_mem hc')
    rw [map_mul, map_mul, a2, hg]; simp [gg, if_pos hc']
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E}

def InIntegralAdjoin {w : Pl E} (y x : GLv (Fin N) w) : Prop := ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧ x.val = aeval y.val p

theorem exV (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) {y z : SimpleTraceFormula.GF E N} (hy : y ∈ FiniteAdelicUnitaryGroup₂ E N)
    (hyK : ∀ w, cP w = w → cp w y ∈ Kw w N) (hzs : star z = z)
    (hzI : ∀ w, cP w = w → ∃ a b : GLv (Fin N) w, InIntegralAdjoin (cp w y) a ∧ InIntegralAdjoin (cp w y) b ∧ ‖a.val.det‖ = 1 ∧ ‖b.val.det‖ = 1 ∧
      cp w z = a * b⁻¹) (hz1 : ∀ w, cP w ≠ w → cp w z = 1) :
    ∃ v ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), star v * v = z ∧ v * star v = z ∧ ∀ t, Commute t y → Commute t v := by
  have l : ∀ w (h : cP w = w), ∃ v : GL (Fin N) (InertCompletion w h), (v : GLv (Fin N) w) ∈ Kw w N ∧ star v * v = cI h z ∧
      v * star v = cI h z ∧ ∀ t : GL (Fin N) (InertCompletion w h), Commute t (cI h y) → Commute t v := by
    intro w h
    obtain ⟨q, ϖ, hq, hNq⟩ := loc hL hU hB w h
    haveI := hq.ultra
    obtain ⟨a, b, ⟨pa, ha1, ha2⟩, ⟨pb, hb1, hb2⟩, da, db, e⟩ := hzI w h
    have hyKO : cI h y ∈ IntegralGeneralLinear₂ (InertCompletion w h) N := (mem_integralGeneralLinear_inertCompletion_iff h).2 (hyK w h)
    have ma : (a : GL (Fin N) (InertCompletion w h)).val ∈ Og (cI h y).val := mem_polynomialOrder_iff.2 ⟨pa, ha1, ha2.symm⟩
    have mb : (b : GL (Fin N) (InertCompletion w h)).val ∈ Og (cI h y).val := mem_polynomialOrder_iff.2 ⟨pb, hb1, hb2.symm⟩
    have mbi := inv_mem_Og_of_norm_det_eq_one hyKO.1 mb db
    have mz : (cI h z).val ∈ Og (cI h y).val := by
      have : (cI h z).val = (a : GL (Fin N) (InertCompletion w h)).val * ((b : GL (Fin N) (InertCompletion w h)).val)⁻¹ := by
        rw [← Matrix.coe_units_inv]; exact congrArg Units.val e
      rw [this]; exact (Og _).mul_mem ma mbi
    have dz : ‖(cI h z).val.det‖ = 1 := by
      have hb' : ‖((b⁻¹ : GLv (Fin N) w)).val.det‖ = 1 := by
        have e2 : ‖b.val.det‖ * ‖(b⁻¹).val.det‖ = 1 := by
          rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
        rwa [db, one_mul] at e2
      show ‖(cp w z).val.det‖ = 1
      rw [e, Units.val_mul, Matrix.det_mul, norm_mul, da, hb', one_mul]
    have hu : star (cI h y) * cI h y = 1 := by
      rw [← inertComponent_star, ← map_mul, show star y * y = 1 from hy, map_one]
    obtain ⟨v, v1, v2, v3, v4⟩ := exists_star_mul_self_eq_of_hermitian_unit hq hNq hyKO hu mz dz (by rw [← inertComponent_star, hzs])
    exact ⟨v, (mem_integralGeneralLinear_inertCompletion_iff h).1 v1, v3, v4, fun t ht => Units.ext
      (commute_of_mem_Og v2 (show Commute t.val (cI h y).val from congrArg Units.val ht.eq)).eq⟩
  choose vl l1 l2 l3 l4 using l
  let vv : ∀ w : Pl E, GLv (Fin N) w := fun w => if h : cP w = w then vl w h else 1
  have k1 : ∀ w (h : cP w = w), vv w = vl w h := fun w h => dif_pos h
  have k2 : ∀ w (h : ¬ cP w = w), vv w = 1 := fun w h => dif_neg h
  have hK : ∀ w, vv w ∈ Kw w N := fun w => by
    by_cases h : cP w = w
    · rw [k1 w h]; exact l1 w h
    · rw [k2 w h]; exact one_mem _
  obtain ⟨v, hv⟩ := hS.glue vv (.of_forall hK)
  have hi : ∀ w (h : cP w = w), cI h v = vl w h := fun w h => by
    show cp w v = _
    rw [hv, k1 w h]
  have hn : ∀ w, cP w ≠ w → cp w v = 1 ∧ cp w (star v) = 1 := fun w h => by
    refine ⟨by rw [hv, k2 w h], star_one_at (by
      have : ¬ cP (cP w) = cP w := by rw [cPc]; exact Ne.symm h
      rw [hv, k2 _ this])⟩
  refine ⟨v, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => (hv w).symm ▸ hK w, finiteAdelicGL_ext₂ (E := E) fun w => ?_, finiteAdelicGL_ext₂ (E := E) fun w => ?_, fun t ht => ?_⟩
  · by_cases h : cP w = w
    · show cI h (star v * v) = cI h z
      rw [map_mul, inertComponent_star, hi w h, l2]
    · rw [hz1 w h, map_mul, (hn w h).1, (hn w h).2, one_mul]
  · by_cases h : cP w = w
    · show cI h (v * star v) = cI h z
      rw [map_mul, inertComponent_star, hi w h, l3]
    · rw [hz1 w h, map_mul, (hn w h).1, (hn w h).2, one_mul]
  · refine finiteAdelicGL_ext₂ (E := E) fun w => ?_
    by_cases h : cP w = w
    · show cI h (t * v) = cI h (v * t)
      rw [map_mul, map_mul, hi w h]
      exact (l4 w h (cI h t) (ht.map (cI h))).eq
    · rw [map_mul, map_mul, (hn w h).1, one_mul, mul_one]

theorem OI_conj_conj {w : Pl E} {y x : GLv (Fin N) w} {k : GLv (Fin N) w} (h : InIntegralAdjoin y x) : InIntegralAdjoin (k * y * k⁻¹) (k * x * k⁻¹) := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨p, hp, ?_⟩
  have := aeval_conj (K := Fv E w) k y.val p
  simp only [Units.val_mul]
  rw [this, e]

theorem det_conj' {w : Pl E} (k x : GLv (Fin N) w) : (k * x * k⁻¹).val.det = x.val.det := Matrix.det_units_conj k x.val

theorem IsAdmissibleTwist₂.OIw {d : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) {w : Pl E} (hw : cP w = w) : InIntegralAdjoin (cp w (twistedNorm₂ d)) (cp w d) := by
  obtain ⟨-, -, p, hp, e⟩ := h.1 w hw
  exact ⟨p, hp, e⟩

theorem inj1 (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) {d₁ d₂ κ : SimpleTraceFormula.GF E N} (h₁ : IsAdmissibleTwist₂ W d₁)
    (h₂ : IsAdmissibleTwist₂ W d₂) (hκ : κ ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) (e : d₂ = star κ * d₁ * κ) :
    ∃ κ' ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), κ' ∈ FiniteAdelicUnitaryGroup₂ E N ∧ twistedNorm₂ d₂ = κ'⁻¹ * twistedNorm₂ d₁ * κ' := by
  have hy2 : twistedNorm₂ d₂ = κ⁻¹ * twistedNorm₂ d₁ * κ := by rw [e, TwistedConjugacyHermitianForms.nrmT_twisted_conj₂]
  set g := κ * star κ with hg
  have e1 : κ * d₂ * κ⁻¹ = g * d₁ := by rw [e, hg]; group
  have hgs : star g = g := by rw [hg, star_mul, star_star]
  have hzs : star g⁻¹ = g⁻¹ := by rw [star_inv, hgs]
  have hc : ∀ w, cP w ∈ W.W → cp w g = 1 := fun w c => by
    have a : cp w (κ * d₂ * κ⁻¹) = cp w (g * d₁) := by rw [e1]
    rw [map_mul, map_mul, map_mul, map_inv, h₁.2 w c, h₂.2 w c] at a
    simpa using a.symm
  have hz1 : ∀ w, cP w ≠ w → cp w g⁻¹ = 1 := fun w h => by
    rcases places W w with a | a | a
    · exact absurd a h
    · have := star_one_at (w := w) (g := g) (hc (cP w) (by rwa [cPc]))
      rw [hgs] at this
      rw [map_inv, this, inv_one]
    · rw [map_inv, hc w a, inv_one]
  obtain ⟨v, hv, v1, v2, v3⟩ := exV hS hL hU hB h₁.uu (fun w h => (h₁.1 w h).1) hzs (fun w h => by
      refine ⟨cp w d₁, cp w (κ * d₂ * κ⁻¹), h₁.OIw h, ?_, (h₁.1 w h).2.1, ?_, ?_⟩
      · have a := OI_conj_conj (k := cp w κ) (h₂.OIw h)
        have b : cp w κ * cp w (twistedNorm₂ d₂) * (cp w κ)⁻¹ = cp w (twistedNorm₂ d₁) := by
          rw [hy2]; simp [map_mul, map_inv, mul_assoc]
        rw [b] at a
        simpa [map_mul, map_inv] using a
      · have := det_conj' (cp w κ) (cp w d₂)
        rw [map_mul, map_mul, map_inv, this]; exact (h₂.1 w h).2.1
      · rw [e1, map_mul, map_inv, map_mul]; simp [map_inv]) hz1
  refine ⟨v * κ, mul_mem hv hκ, ?_, ?_⟩
  · show star (v * κ) * (v * κ) = 1
    rw [star_mul]
    calc star κ * star v * (v * κ) = star κ * (star v * v) * κ := by group
      _ = 1 := by rw [v1, hg]; group
  · have c := (v3 _ (Commute.refl _)).eq
    rw [hy2]
    calc κ⁻¹ * twistedNorm₂ d₁ * κ = κ⁻¹ * v⁻¹ * (v * twistedNorm₂ d₁) * κ := by group
      _ = κ⁻¹ * v⁻¹ * (twistedNorm₂ d₁ * v) * κ := by rw [← c]
      _ = _ := by group

theorem IsAdmissibleTwist₂.comm2 {d₂ d₃ : SimpleTraceFormula.GF E N} (h₂ : IsAdmissibleTwist₂ W d₂) (h₃ : IsAdmissibleTwist₂ W d₃) (e : twistedNorm₂ d₂ = twistedNorm₂ d₃) : Commute d₂ d₃ := by
  refine finiteAdelicGL_ext₂ (E := E) fun w => ?_
  rw [map_mul, map_mul]
  rcases places W w with c | c | c
  · obtain ⟨p, -, a⟩ := h₂.OIw c
    obtain ⟨r, -, b⟩ := h₃.OIw c
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, a, b, e]
    exact ((Commute.all p r).map (aeval (cp w (twistedNorm₂ d₃)).val)).eq
  · rw [← localComponent_twistedNorm_of_admissible h₂ c, ← localComponent_twistedNorm_of_admissible h₃ c, e]
  · rw [h₂.2 w c, h₃.2 w c]

theorem exists_twistedConj_of_twistedNorm_eq (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) {d₂ d₃ : SimpleTraceFormula.GF E N} (h₂ : IsAdmissibleTwist₂ W d₂)
    (h₃ : IsAdmissibleTwist₂ W d₃) (e : twistedNorm₂ d₂ = twistedNorm₂ d₃) : ∃ u ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), star u * d₃ * u = d₂ := by
  have hc := h₂.comm2 h₃ e
  set z := d₂ * d₃⁻¹ with hz
  have hcs : Commute (star d₂) (star d₃) := by
    show star d₂ * star d₃ = star d₃ * star d₂
    have := congrArg star hc.eq
    simpa only [star_mul] using this.symm
  have hzs : star z = z := by
    have e' : (star d₂)⁻¹ * d₂ = (star d₃)⁻¹ * d₃ := e
    have e2 : d₂ * d₃⁻¹ = star d₂ * (star d₃)⁻¹ := by
      calc d₂ * d₃⁻¹ = star d₂ * ((star d₂)⁻¹ * d₂) * d₃⁻¹ := by group
        _ = star d₂ * ((star d₃)⁻¹ * d₃) * d₃⁻¹ := by rw [e']
        _ = _ := by group
    rw [hz, star_mul, star_inv, e2]
    exact hcs.symm.inv_left.eq
  obtain ⟨u, hu, u1, -, u3⟩ := exV hS hL hU hB h₃.uu (fun w h => (h₃.1 w h).1) hzs (fun w h =>
      ⟨cp w d₂, cp w d₃, e ▸ h₂.OIw h, h₃.OIw h, (h₂.1 w h).2.1, (h₃.1 w h).2.1, by rw [hz, map_mul, map_inv]⟩)
    (fun w h => by
      rcases places W w with c | c | c
      · exact absurd c h
      · rw [hz, map_mul, map_inv, ← localComponent_twistedNorm_of_admissible h₂ c, ← localComponent_twistedNorm_of_admissible h₃ c, e]; simp
      · rw [hz, map_mul, map_inv, h₂.2 w c, h₃.2 w c]; simp)
  refine ⟨u, hu, ?_⟩
  have c := (u3 _ h₃.comm).eq
  calc star u * d₃ * u = star u * (d₃ * u) := by group
    _ = star u * (u * d₃) := by rw [c]
    _ = (star u * u) * d₃ := by group
    _ = d₂ := by rw [u1, hz]; group
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E}

def Pol (G : SimpleTraceFormula.GF E N) : Prop := ∀ t : SimpleTraceFormula.GF E N, Commute t G → ∃ p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], t.val = aeval G.val p

theorem comm_of {G : SimpleTraceFormula.GF E N} (hp : Pol G) {a b : SimpleTraceFormula.GF E N} (ha : Commute a G) (hb : Commute b G) : Commute a b := by
  obtain ⟨p, e⟩ := hp a ha
  obtain ⟨r, e'⟩ := hp b hb
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e, e']
  exact ((Commute.all p r).map (aeval G.val)).eq

theorem tw_comm {D t : SimpleTraceFormula.GF E N} (ht : t ∈ twC D) : Commute t (twistedNorm₂ D) := by
  have h : star t * D * t = D := ht
  have e : t⁻¹ * twistedNorm₂ D * t = twistedNorm₂ D := by rw [← TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, h]
  show t * twistedNorm₂ D = twistedNorm₂ D * t
  calc t * twistedNorm₂ D = t * (t⁻¹ * twistedNorm₂ D * t) := by rw [e]
    _ = _ := by group

theorem star_nrm (D : SimpleTraceFormula.GF E N) : star (twistedNorm₂ D).val * D.val = D.val * ((twistedNorm₂ D)⁻¹).val := by
  have : star (twistedNorm₂ D) * D = D * (twistedNorm₂ D)⁻¹ := by
    simp only [twistedNorm₂, star_mul, star_inv, star_star, _root_.mul_inv_rev, inv_inv]; group
  exact congrArg Units.val this

theorem Tz_eq_twC {γ : GL (Fin N) E} {D : SimpleTraceFormula.GF E N} (hG : gA γ = twistedNorm₂ D) (hp : Pol (twistedNorm₂ D)) : AdelicNormOneTorus γ = twC D := by
  have hi : gA γ⁻¹ = (twistedNorm₂ D)⁻¹ := by
    rw [← hG]; exact map_inv (Matrix.GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) _
  apply le_antisymm
  · rw [AdelicNormOneTorus, Subgroup.closure_le]
    rintro t ⟨p, h1, h2⟩
    rw [hG] at h1
    rw [hi] at h2
    refine Units.ext ?_
    have e := star_aeval _ _ _ (star_nrm D) p
    rw [← h1] at e
    show star t.val * D.val * t.val = D.val
    rw [e, mul_assoc, h2, mul_one]
  · intro t ht
    obtain ⟨p, hp'⟩ := hp t (tw_comm ht)
    refine Subgroup.subset_closure ⟨p, hG ▸ hp', ?_⟩
    rw [hi]
    have e := star_aeval _ _ _ (star_nrm D) p
    rw [← hp'] at e
    have h3 : star t.val * D.val * t.val = D.val := congrArg Units.val (show star t * D * t = D from ht)
    rw [e, mul_assoc] at h3
    have h4 := congrArg ((D⁻¹).val * ·) h3
    simpa [← mul_assoc] using h4

theorem mem_adelicNormOneTorusCompact_of_integral {γ : GL (Fin N) E} {D : SimpleTraceFormula.GF E N} (hG : gA γ = twistedNorm₂ D) (hp : Pol (twistedNorm₂ D)) {t : SimpleTraceFormula.GF E N}
    (ht : t ∈ twC D) (hi : HasIntegralCharpoly t) : t ∈ AdelicNormOneTorusCompact γ :=
  Subgroup.subset_closure ⟨(Tz_eq_twC hG hp).ge ht, hi⟩

theorem compactTorus_twistedNorm_eq_map_conj {γ : GL (Fin N) E} {D : SimpleTraceFormula.GF E N} (hG : gA γ = twistedNorm₂ D) (hp : Pol (twistedNorm₂ D)) (X : SimpleTraceFormula.GF E N)
    (h : IsAdmissibleTwist₂ W (star X * D * X)) :
    T0A ⟨twistedNorm₂ (star X * D * X), h.uu⟩ = (AdelicNormOneTorusCompact γ).map (MulAut.conj X⁻¹).toMonoidHom := by
  set d := star X * D * X with hd
  have hdc : Commute (X * d * X⁻¹) (twistedNorm₂ D) := by
    have e : twistedNorm₂ d = X⁻¹ * twistedNorm₂ D * X := by rw [hd, TwistedConjugacyHermitianForms.nrmT_twisted_conj₂]
    have c := h.comm.eq
    rw [e] at c
    show X * d * X⁻¹ * twistedNorm₂ D = twistedNorm₂ D * (X * d * X⁻¹)
    calc X * d * X⁻¹ * twistedNorm₂ D = X * (d * (X⁻¹ * twistedNorm₂ D * X)) * X⁻¹ := by group
      _ = X * ((X⁻¹ * twistedNorm₂ D * X) * d) * X⁻¹ := by rw [c]
      _ = _ := by group
  have key : ∀ t : SimpleTraceFormula.GF E N, Commute (X * t * X⁻¹) (twistedNorm₂ D) → (star t * t = 1 ↔ X * t * X⁻¹ ∈ twC D) := fun t ht => by
    have c : t * d = d * t := by
      have := (comm_of hp ht hdc).eq
      have e : X⁻¹ * (X * t * X⁻¹ * (X * d * X⁻¹)) * X = X⁻¹ * (X * d * X⁻¹ * (X * t * X⁻¹)) * X := by rw [this]
      simpa [mul_assoc] using e
    have e : star (X * t * X⁻¹) * D * (X * t * X⁻¹) = (star X)⁻¹ * (star t * t * d) * X⁻¹ := by
      rw [star_mul, star_mul, star_inv]
      calc _ = (star X)⁻¹ * star t * d * t * X⁻¹ := by rw [hd]; group
        _ = (star X)⁻¹ * star t * (d * t) * X⁻¹ := by group
        _ = (star X)⁻¹ * star t * (t * d) * X⁻¹ := by rw [c]
        _ = _ := by group
    have eD : (star X)⁻¹ * d * X⁻¹ = D := by rw [hd]; group
    constructor
    · intro h1
      show star (X * t * X⁻¹) * D * (X * t * X⁻¹) = D
      rw [e, h1, one_mul, eD]
    · intro h2
      have h3 : star (X * t * X⁻¹) * D * (X * t * X⁻¹) = D := h2
      rw [e] at h3
      have h4 : (star X)⁻¹ * (star t * t * d) * X⁻¹ = (star X)⁻¹ * d * X⁻¹ := h3.trans eD.symm
      have h5 : star t * t * d = d := mul_left_cancel (mul_right_cancel h4)
      exact mul_eq_right.1 h5
  have hcc : ∀ t : SimpleTraceFormula.GF E N, Commute t (twistedNorm₂ d) ↔ Commute (X * t * X⁻¹) (twistedNorm₂ D) := fun t => by
    have e : twistedNorm₂ d = X⁻¹ * twistedNorm₂ D * X := by rw [hd, TwistedConjugacyHermitianForms.nrmT_twisted_conj₂]
    rw [e]
    constructor
    · intro c
      show X * t * X⁻¹ * twistedNorm₂ D = twistedNorm₂ D * (X * t * X⁻¹)
      calc X * t * X⁻¹ * twistedNorm₂ D = X * (t * (X⁻¹ * twistedNorm₂ D * X)) * X⁻¹ := by group
        _ = X * ((X⁻¹ * twistedNorm₂ D * X) * t) * X⁻¹ := by rw [c.eq]
        _ = _ := by group
    · intro c
      show t * (X⁻¹ * twistedNorm₂ D * X) = X⁻¹ * twistedNorm₂ D * X * t
      calc t * (X⁻¹ * twistedNorm₂ D * X) = X⁻¹ * ((X * t * X⁻¹) * twistedNorm₂ D) * X := by group
        _ = X⁻¹ * (twistedNorm₂ D * (X * t * X⁻¹)) * X := by rw [c.eq]
        _ = _ := by group
  rw [T0A, AdelicNormOneTorusCompact, MonoidHom.map_closure]
  congr 1
  ext t
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc := (hcc t).1 h2
    refine ⟨X * t * X⁻¹, ⟨(Tz_eq_twC hG hp).ge ((key t hc).1 h1), ?_⟩, ?_⟩
    · have := (Ig_conj_iff X⁻¹ t).2 h3
      rwa [inv_inv] at this
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨s, ⟨hs, hi⟩, rfl⟩
    have hs' : s ∈ twC D := (Tz_eq_twC hG hp).le hs
    have e : X * (MulAut.conj X⁻¹).toMonoidHom s * X⁻¹ = s := by simp [MulAut.conj_apply, mul_assoc]
    have e' : (MulAut.conj X⁻¹).toMonoidHom s = X⁻¹ * s * X := by simp [MulAut.conj_apply]
    have hc : Commute (X * (MulAut.conj X⁻¹).toMonoidHom s * X⁻¹) (twistedNorm₂ D) := by
      rw [e]; exact tw_comm hs'
    refine ⟨(key _ hc).2 (by rw [e]; exact hs'), (hcc _).2 hc, ?_⟩
    rw [e']; exact (Ig_conj_iff X s).2 hi

theorem Kf_map_mul (X : SimpleTraceFormula.GF E N) {k : SimpleTraceFormula.GF E N} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) :
    (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj (X * k)).toMonoidHom = (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj X).toMonoidHom := by
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨k * a * k⁻¹, mul_mem (mul_mem hk ha) (inv_mem hk), by simp [MulAut.conj_apply, mul_assoc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨k⁻¹ * a * k, mul_mem (mul_mem (inv_mem hk) ha) hk, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem idx_eq' {γ : GL (Fin N) E} {D : SimpleTraceFormula.GF E N} (hG : gA γ = twistedNorm₂ D) (hp : Pol (twistedNorm₂ D)) (X : SimpleTraceFormula.GF E N)
    (h : IsAdmissibleTwist₂ W (star X * D * X)) :
    ((AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj X).toMonoidHom).relIndex (AdelicNormOneTorusCompact γ) = adelicTorusIndex ⟨twistedNorm₂ (star X * D * X), h.uu⟩ := by
  rw [adelicTorusIndex, closure_KA_eq_Kf, compactTorus_twistedNorm_eq_map_conj hG hp X h]
  have e : AutomorphicRepresentationsGL.Loc.Kf E (Fin N) = ((AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj X).toMonoidHom).map (MulAut.conj X⁻¹).toMonoidHom := by
    rw [Subgroup.map_map]
    ext t
    simp [MulAut.conj_apply, Subgroup.mem_map, mul_assoc]
  conv_rhs => rw [e]
  exact (Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj X⁻¹).injective).symm
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E}

def dd (D X k : SimpleTraceFormula.GF E N) : SimpleTraceFormula.GF E N := star (X * k) * D * (X * k)

def IsNormOfAdmissiblePoint (W : UnitaryTraceComparison.Half E) (D X : SimpleTraceFormula.GF E N) (y : FiniteAdelicUnitaryGroup₂ E N) : Prop :=
  ∃ k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), IsAdmissibleTwist₂ W (dd D X k) ∧ twistedNorm₂ (dd D X k) = y.1

theorem dd_eq_star_mul_mul (D X k : SimpleTraceFormula.GF E N) : dd D X k = star k * (star X * D * X) * k := by
  rw [dd, star_mul]; group

theorem g1 (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) (τ : ProductTestFunction₅ E N) {D X : SimpleTraceFormula.GF E N}
    (h : TwistedOrbitIntegrand W τ D X ≠ 0) : ∃ y, IsNormOfAdmissiblePoint W D X y := by
  have hδ : ∀ w, w ∉ W.W → cp w (star X * D * X) ∈ Kw w N := by
    by_contra c
    exact h (if_neg c)
  obtain ⟨k, hk, ha⟩ := exAd hS hL hU hB hδ
  rw [← dd_eq_star_mul_mul] at ha
  exact ⟨⟨_, ha.uu⟩, k, hk, ha, rfl⟩

theorem g2 (hS : SimpleTraceFormula.Soft E N) (τ : ProductTestFunction₅ E N) {D : SimpleTraceFormula.GF E N} {y : FiniteAdelicUnitaryGroup₂ E N} (h : RH D y) (hf : fG W τ y.1 ≠ 0) :
    ∃ X, IsNormOfAdmissiblePoint W D X y := by
  obtain ⟨x, d, e1, e2, e3, e4⟩ := h
  have hK : ∀ w, cP w = w → cp w y.1 ∈ Kw w N := by
    by_contra c
    exact hf (if_neg c)
  obtain ⟨g, g1', g2'⟩ := exists_isAdmissibleTwist_twistedNorm_eq (W := W) hS (d := d) (by rw [e2]; exact e3) (fun w hw => by
    rw [e2]; exact ⟨hK w hw, e4 w hw⟩)
  have e : dd D (x * g) 1 = star g * d * g := by
    rw [dd_eq_star_mul_mul, ← e1, star_mul]; simp only [star_one, one_mul, mul_one]; group
  exact ⟨x * g, 1, one_mem _, e ▸ g2', by rw [e, g1', e2]⟩

theorem g3 (hO : LocalOrbitalIntegralBasics) {γ : GL (Fin N) E} {D : SimpleTraceFormula.GF E N} (hG : gA γ = twistedNorm₂ D) (hp : Pol (twistedNorm₂ D)) (τ : ProductTestFunction₅ E N)
    {X : SimpleTraceFormula.GF E N} {y : FiniteAdelicUnitaryGroup₂ E N} (h : IsNormOfAdmissiblePoint W D X y) : RH D y ∧ TwistedOrbitIntegrand W τ D X = fG W τ y.1 ∧
      ((AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).map (MulAut.conj X).toMonoidHom).relIndex (AdelicNormOneTorusCompact γ) = adelicTorusIndex y := by
  obtain ⟨k, hk, ha, e⟩ := h
  refine ⟨⟨X * k, dd D X k, rfl, e, e ▸ ha.comm, fun w hw => ?_⟩, ?_, ?_⟩
  · rw [← e]; exact (ha.1 w hw).2
  · rw [← FG_right τ D hk X, ← e]; exact fH_eq_fG_nrmT hO ha τ
  · rw [← Kf_map_mul X hk]
    have := idx_eq' hG hp (X * k) ha
    rw [show (⟨twistedNorm₂ (star (X * k) * D * (X * k)), ha.uu⟩ : FiniteAdelicUnitaryGroup₂ E N) = y from Subtype.ext e] at this
    exact this

theorem Ad_conj {d κ : SimpleTraceFormula.GF E N} (h : IsAdmissibleTwist₂ W d) (hu : κ ∈ FiniteAdelicUnitaryGroup₂ E N) (hk : κ ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) : IsAdmissibleTwist₂ W (κ * d * κ⁻¹) := by
  have hs : star κ⁻¹ = κ := by
    have : star κ * κ = 1 := hu
    rw [star_inv, ← inv_eq_of_mul_eq_one_left this, inv_inv]
  have hn : twistedNorm₂ (κ * d * κ⁻¹) = κ * twistedNorm₂ d * κ⁻¹ := by
    conv_lhs => rw [show κ * d * κ⁻¹ = star κ⁻¹ * d * κ⁻¹ by rw [hs]]
    rw [TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, inv_inv]
  have hk' := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hk
  refine ⟨fun w hw => ?_, fun w c => ?_⟩
  · rw [hn]
    obtain ⟨h1, h2, h3⟩ := h.1 w hw
    have e1 : cp w (κ * twistedNorm₂ d * κ⁻¹) = cp w κ * cp w (twistedNorm₂ d) * (cp w κ)⁻¹ := by simp [map_mul, map_inv]
    have e2 : cp w (κ * d * κ⁻¹) = cp w κ * cp w d * (cp w κ)⁻¹ := by simp [map_mul, map_inv]
    rw [e1, e2]
    exact ⟨mul_mem (mul_mem (hk' w) h1) (inv_mem (hk' w)), by rw [det_conj']; exact h2, OI_conj_conj (h.OIw hw)⟩
  · simp [map_mul, map_inv, h.2 w c]

theorem g4 (hS : SimpleTraceFormula.Soft E N) (hL : InertPlaceStructure) (hU : UnitaryLift.Unr E) (hB : Big E N) {D X X' : SimpleTraceFormula.GF E N} {y y' : FiniteAdelicUnitaryGroup₂ E N}
    (h : IsNormOfAdmissiblePoint W D X y) (h' : IsNormOfAdmissiblePoint W D X' y') :
    (∃ t ∈ twC D, ∃ u ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N), X' = t * X * u) ↔ (cjA E N).r y y' := by
  obtain ⟨k, hk, ha, e⟩ := h
  obtain ⟨k', hk', ha', e'⟩ := h'
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    have ht' : star t * D * t = D := ht
    have e1 : dd D (t * X * u) k' = star (k⁻¹ * u * k') * dd D X k * (k⁻¹ * u * k') := by
      simp only [dd, star_mul, star_inv]
      calc _ = star k' * star u * star X * (star t * D * t) * X * u * k' := by group
        _ = _ := by rw [ht']; group
    obtain ⟨κ, h1, h2, h3⟩ := inj1 hS hL hU hB ha ha' (mul_mem (mul_mem (inv_mem hk) hu) hk') e1
    refine ⟨⟨κ⁻¹, inv_mem h2⟩, ?_, Subtype.ext ?_⟩
    · rw [closure_KA_eq_Kf]; exact inv_mem h1
    · show y'.1 = κ⁻¹ * y.1 * κ⁻¹⁻¹
      rw [← e', ← e, h3, inv_inv]
  · rintro ⟨c, hc, ec⟩
    rw [closure_KA_eq_Kf] at hc
    have ey : y'.1 = c.1 * y.1 * c.1⁻¹ := congrArg Subtype.val ec
    have hd3 := Ad_conj ha c.2 hc
    have hs : star c.1⁻¹ = c.1 := by
      have : star c.1 * c.1 = 1 := c.2
      rw [star_inv, ← inv_eq_of_mul_eq_one_left this, inv_inv]
    have n3 : twistedNorm₂ (c.1 * dd D X k * c.1⁻¹) = y'.1 := by
      conv_lhs => rw [show c.1 * dd D X k * c.1⁻¹ = star c.1⁻¹ * dd D X k * c.1⁻¹ by rw [hs]]
      rw [TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, inv_inv, e, ey]
    obtain ⟨u, hu, eu⟩ := exists_twistedConj_of_twistedNorm_eq hS hL hU hB ha' hd3 (e'.trans n3.symm)
    set b := c.1⁻¹ * u with hb
    have hbK : b ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := mul_mem (inv_mem hc) hu
    have eb : star (X * k * b) * D * (X * k * b) = dd D X' k' := by
      have e0 : star (X * k * b) * D * (X * k * b) = star b * dd D X k * b := by
        simp only [dd, star_mul]; group
      rw [e0, ← eu, hb, star_mul, hs]; group
    have hsD : star ((X * k * b) * (X' * k')⁻¹) * D * ((X * k * b) * (X' * k')⁻¹) = D := by
      have e0 : star ((X * k * b) * (X' * k')⁻¹) * D * ((X * k * b) * (X' * k')⁻¹) =
          star (X' * k')⁻¹ * (star (X * k * b) * D * (X * k * b)) * (X' * k')⁻¹ := by
        rw [star_mul ((X * k * b)) (X' * k')⁻¹]; group
      rw [e0, eb, dd, star_inv]; group
    have hsm : (X * k * b) * (X' * k')⁻¹ ∈ twC D := hsD
    refine ⟨((X * k * b) * (X' * k')⁻¹)⁻¹, inv_mem hsm, k * b * k'⁻¹, mul_mem (mul_mem hk hbK) (inv_mem hk'), ?_⟩
    group
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem star_adelicEmbedding_units (b : (StandardMatrixAlgebra E (n + 1))ˣ) : star (gA b) = gA (star b) := by
  rw [← TwistedConjugacyHermitianForms.e0_rat, ← TwistedConjugacyHermitianForms.e0_rat, ← TwistedConjugacyHermitianForms.e0_star, UnitaryBaseChange.Ct.rat_star]

theorem gA_nrmT_comm (δ : (StandardMatrixAlgebra E (n + 1))ˣ) : gA (twistedNorm₂ δ) = twistedNorm₂ (gA δ) := by
  show Matrix.GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ((star δ)⁻¹ * δ) = _
  rw [map_mul, map_inv]
  show (gA (star δ))⁻¹ * gA δ = _
  rw [← star_adelicEmbedding_units]; rfl

theorem pol_of {δ : (StandardMatrixAlgebra E (n + 1))ˣ} (hr : RE (A0 E n) (twistedNorm₂ δ)) : Pol (twistedNorm₂ (gA δ)) := by
  obtain ⟨-, q, hqe, hqa, hqD, hqx⟩ := fR0.1 E n
  intro t ht
  have e : g0 q (twistedNorm₂ δ) = twistedNorm₂ δ := Units.ext (by simp [g0, hqa])
  have := poly_of (q := q) n.succ_pos hr.1 hr.2 (t := t) (by rw [e, gA_nrmT_comm]; exact ht)
  rwa [e, gA_nrmT_comm] at this

theorem char_nrm {δ : (StandardMatrixAlgebra E (n + 1))ˣ} (hr : RE (A0 E n) (twistedNorm₂ δ)) :
    (gA (twistedNorm₂ δ)).val.charpoly = (minpoly E (twistedNorm₂ δ).val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  obtain ⟨-, q, hqe, hqa, hqD, hqx⟩ := fR0.1 E n
  have e : g0 q (twistedNorm₂ δ) = twistedNorm₂ δ := Units.ext (by simp [g0, hqa])
  have h := char_g0 q (b := twistedNorm₂ δ) hr.1.2
  rw [e] at h
  rw [TwistedConjugacyHermitianForms.charpoly_gA_unit, h]

theorem hasPolynomial_minpoly_twistedNorm {δ : (StandardMatrixAlgebra E (n + 1))ˣ} (hr : RE (A0 E n) (twistedNorm₂ δ)) {y : FiniteAdelicUnitaryGroup₂ E (n + 1)} (h : RH (gA δ) y) :
    HasRationalCharpoly (minpoly E (twistedNorm₂ δ).val) y := by
  obtain ⟨x, d, e1, e2, -⟩ := h
  have e : y.1 = x⁻¹ * gA (twistedNorm₂ δ) * x := by rw [← e2, ← e1, TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, gA_nrmT_comm]
  rw [HasRationalCharpoly, e, char_conj, char_nrm hr]

theorem RH_of_cjA_rel {N : ℕ} {D : SimpleTraceFormula.GF E N} {y y' : FiniteAdelicUnitaryGroup₂ E N} (h : (cjA E N).r y y') (hy : RH D y) : RH D y' := by
  obtain ⟨k, hk, ek⟩ := h
  obtain ⟨x, d, e1, e2, e3, e4⟩ := hy
  rw [closure_KA_eq_Kf] at hk
  have ey : y'.1 = k.1 * y.1 * k.1⁻¹ := congrArg Subtype.val ek
  have hs : star k.1⁻¹ = k.1 := by
    have : star k.1 * k.1 = 1 := k.2
    rw [star_inv, ← inv_eq_of_mul_eq_one_left this, inv_inv]
  have ed : star (x * k.1⁻¹) * D * (x * k.1⁻¹) = k.1 * d * k.1⁻¹ := by
    rw [star_mul, hs, ← e1]; group
  refine ⟨x * k.1⁻¹, k.1 * d * k.1⁻¹, ed, ?_, ?_, fun w hw => ?_⟩
  · conv_lhs => rw [show k.1 * d * k.1⁻¹ = star k.1⁻¹ * d * k.1⁻¹ by rw [hs]]
    rw [TwistedConjugacyHermitianForms.nrmT_twisted_conj₂, inv_inv, e2, ey]
  · rw [ey]
    show k.1 * d * k.1⁻¹ * (k.1 * y.1 * k.1⁻¹) = k.1 * y.1 * k.1⁻¹ * (k.1 * d * k.1⁻¹)
    calc k.1 * d * k.1⁻¹ * (k.1 * y.1 * k.1⁻¹) = k.1 * (d * y.1) * k.1⁻¹ := by group
      _ = k.1 * (y.1 * d) * k.1⁻¹ := by rw [e3.eq]
      _ = _ := by group
  · obtain ⟨a, p, hp, b⟩ := e4 w hw
    have e5 : cp w (k.1 * d * k.1⁻¹) = cp w k.1 * cp w d * (cp w k.1)⁻¹ := by simp [map_mul, map_inv]
    have e6 : cp w y'.1 = cp w k.1 * cp w y.1 * (cp w k.1)⁻¹ := by rw [ey]; simp [map_mul, map_inv]
    rw [e5, e6]
    exact ⟨by rw [det_conj']; exact a, OI_conj_conj ⟨p, hp, b⟩⟩
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
open OrbitalEulerProduct UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem main (h0 : LocalInputs₃) (horb : OrbitalIntegralCountingForm) (hmpr : VolumeMultiplicative) (heul : OrbitalEulerProduct₂) (hB : Big E (n + 1))
    (μ : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) (hμ : μ.IsHaarMeasure) (hμr : μ.IsMulRightInvariant) (W : UnitaryTraceComparison.Half E)
    (τ : ProductTestFunction₅ E (n + 1)) (δ : (StandardMatrixAlgebra E (n + 1))ˣ) (hr : RE (A0 E n) (twistedNorm₂ δ)) :
    discreteQuotientIntegral ((twC δ).map rat) μ (fun x => fH W τ (e0 E _ (star x * rat δ * x))) =
      μ.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} * mP (n + 1) (minpoly E (twistedNorm₂ δ).val) * WeightedCompactClassCount W {γ' | RH (gA δ) γ'} 1 τ := by
  have S : SoftAt (A0 E n) := h0.2.2.2.2.1 E _ (n + 1) (A0 E n) n.succ_pos
  have hS : SimpleTraceFormula.Soft E (n + 1) := h0.2.2.2.1 E (n + 1)
  have hL := h0.2.1
  have hO := h0.2.2.1
  have hU := hB.1
  have : SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := S.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (S.2.2.2.2.2.2.2.1 μ hμ hμr).1
  have hratI : Function.Injective (rat (E := E) (𝔅 := StandardMatrixAlgebra E (n + 1))) := S.2.2.2.2.2.2.1
  set D : SimpleTraceFormula.GF E (n + 1) := gA δ with hD
  let γ₀ : GL (Fin (n + 1)) E := twistedNorm₂ δ
  have hG : gA γ₀ = twistedNorm₂ D := gA_nrmT_comm δ
  have hp : Pol (twistedNorm₂ D) := pol_of hr
  have hEP : IsUnitCircleSeparable (n + 1) (minpoly E (twistedNorm₂ δ).val) := isUnitCircleSeparable_minpoly (A := A0 E n) n.succ_pos hr
  have hch : γ₀.val.charpoly = minpoly E (twistedNorm₂ δ).val := by
    obtain ⟨-, q, hqe, hqa, hqD, hqx⟩ := fR0.1 E n
    have e : g0 q (twistedNorm₂ δ) = twistedNorm₂ δ := Units.ext (by simp [g0, hqa])
    have h := char_g0 q (b := twistedNorm₂ δ) hr.1.2
    rwa [e] at h
  have hm := (hmpr E).1 (n + 1) γ₀ (hch.symm ▸ hEP)
  let eM : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) →* SimpleTraceFormula.GF E (n + 1) := (e0 E (n + 1)).toMulEquiv.toMonoidHom
  have eMv : ∀ x, eM x = e0 E (n + 1) x := fun _ => rfl
  have hinj : Function.Injective eM := (e0 E (n + 1)).injective
  have hsurj : Function.Surjective eM := (e0 E (n + 1)).surjective
  set T := (twC D).comap eM with hT
  set T₀ := (AdelicNormOneTorusCompact γ₀).comap eM with hT₀
  set U := (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1))).comap eM with hUd
  set Γ : Subgroup (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := (twC δ).map rat with hΓ
  have mT : T.map eM = twC D := Subgroup.map_comap_eq_self_of_surjective hsurj _
  have mT₀ : T₀.map eM = AdelicNormOneTorusCompact γ₀ := Subgroup.map_comap_eq_self_of_surjective hsurj _
  have eTz : AdelicNormOneTorus γ₀ = twC D := Tz_eq_twC hG hp
  have gAinj : Function.Injective (gA (E := E) (N := n + 1)) := fun a b e => by
    apply hratI
    apply (e0 E (n + 1)).injective
    rw [TwistedConjugacyHermitianForms.e0_rat, TwistedConjugacyHermitianForms.e0_rat]; exact e
  have eTq : Tq γ₀ = Γ.map eM := by
    apply le_antisymm
    · rintro t ⟨h1, β, rfl⟩
      rw [SetLike.mem_coe, eTz] at h1
      have h2 : star (gA β) * D * gA β = D := h1
      have hb : star β * δ * β = δ := by
        apply gAinj
        have : gA (star β * δ * β) = star (gA β) * D * gA β := by
          rw [star_adelicEmbedding_units]
          show Matrix.GeneralLinearGroup.map _ _ = _
          rw [map_mul, map_mul]; rfl
        rw [this, h2]
      exact ⟨rat β, ⟨β, hb, rfl⟩, by rw [eMv, TwistedConjugacyHermitianForms.e0_rat]; rfl⟩
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have e : eM (rat b) = gA b := TwistedConjugacyHermitianForms.e0_rat b
      rw [e]
      refine ⟨?_, b, rfl⟩
      rw [SetLike.mem_coe, eTz]
      show star (gA b) * D * gA b = D
      have hb' : star b * δ * b = δ := hb
      have : gA (star b * δ * b) = star (gA b) * D * gA b := by
        rw [star_adelicEmbedding_units]
        show Matrix.GeneralLinearGroup.map _ _ = _
        rw [map_mul, map_mul]; rfl
      rw [← this, hb']
  have hsup : Tq γ₀ ⊔ AdelicNormOneTorusCompact γ₀ = (Γ ⊔ T₀).map eM := by rw [eTq, Subgroup.map_sup, mT₀]
  have hinf : Tq γ₀ ⊓ AdelicNormOneTorusCompact γ₀ = (Γ ⊓ T₀).map eM := by rw [eTq, Subgroup.map_inf _ _ _ hinj, mT₀]
  have hidx : (Tq γ₀ ⊔ AdelicNormOneTorusCompact γ₀).relIndex (AdelicNormOneTorus γ₀) = (Γ ⊔ T₀).relIndex T := by
    rw [hsup, eTz, ← mT, Subgroup.relIndex_map_map_of_injective _ _ hinj]
  have hcard : Nat.card (Tq γ₀ ⊓ AdelicNormOneTorusCompact γ₀ : Subgroup _) = Nat.card (Γ ⊓ T₀ : Subgroup _) := by
    rw [hinf]; exact Nat.card_congr ((Γ ⊓ T₀).equivMapOfInjective _ hinj).toEquiv.symm
  have hfinite : Finite (Γ ⊓ T₀ : Subgroup _) := by
    have h := hm.2.2
    rw [hinf] at h
    exact Finite.of_equiv _ ((Γ ⊓ T₀).equivMapOfInjective _ hinj).toEquiv.symm
  have hTz0 : AdelicNormOneTorusCompact γ₀ ≤ twC D := by
    rw [← eTz, AdelicNormOneTorusCompact, Subgroup.closure_le]; exact fun _ h => h.1
  have hΓT : Γ ≤ T := by
    rintro _ ⟨b, hb, rfl⟩
    show eM (rat b) ∈ twC D
    have e : eM (rat b) = gA b := TwistedConjugacyHermitianForms.e0_rat b
    rw [e]
    show star (gA b) * D * gA b = D
    have hb' : star b * δ * b = δ := hb
    have : gA (star b * δ * b) = star (gA b) * D * gA b := by
      rw [star_adelicEmbedding_units]
      show Matrix.GeneralLinearGroup.map _ _ = _
      rw [map_mul, map_mul]; rfl
    rw [← this, hb']
  have hT0T : T₀ ≤ T := Subgroup.comap_mono hTz0
  have hcomm : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s := fun s hs t ht => by
    apply hinj
    rw [map_mul, map_mul]
    exact (comm_of hp (tw_comm hs) (tw_comm ht)).eq
  have hFx : ∀ x, fH W τ (e0 E _ (star x * rat δ * x)) = TwistedOrbitIntegrand W τ D (eM x) := fun x => by
    rw [map_mul, map_mul, TwistedConjugacyHermitianForms.e0_star, TwistedConjugacyHermitianForms.e0_rat]; rfl
  have hmemOfConjMem : ∀ (x t : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))), t ∈ T → x⁻¹ * t * x ∈ U → t ∈ T₀ := fun x t ht hu => by
    have h := Ig_of_mem_Kf (show eM (x⁻¹ * t * x) ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)) from hu)
    rw [map_mul, map_mul, map_inv] at h
    exact mem_adelicNormOneTorusCompact_of_integral hG hp ht ((Ig_conj_iff _ _).1 h)
  have hUo : IsOpen (U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) := LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (e0 E (n + 1)).continuous
  have hUc : IsCompact (U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) :=
    (e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 AutomorphicRepresentationsGL.Loc.Kf_compact
  have hdisc : ∀ Q : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))), IsCompact Q → (Q ∩ Γ).Finite := fun Q hQ =>
    UnitaryOrbitalIntegral.fin_of Γ T₀ hUo (fun s hs hu => hmemOfConjMem 1 s (hΓT hs) (by simpa using hu)) hfinite Q hQ
  have hw : ∀ x, (U.map (MulAut.conj x).toMonoidHom).relIndex T₀ =
      ((AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1))).map (MulAut.conj (eM x)).toMonoidHom).relIndex (AdelicNormOneTorusCompact γ₀) := fun x => by
    have e : (U.map (MulAut.conj x).toMonoidHom).map eM = (AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1))).map (MulAut.conj (eM x)).toMonoidHom := by
      ext t
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨eM u, hu, by simp [MulAut.conj_apply, map_mul, map_inv]⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨u, rfl⟩ := hsurj a
        exact ⟨_, ⟨u, ha, rfl⟩, by simp [MulAut.conj_apply, map_mul, map_inv]⟩
    rw [← e, ← mT₀, Subgroup.relIndex_map_map_of_injective _ _ hinj]
  have hmk : ∀ x x', DoubleCoset.mk T U x = DoubleCoset.mk T U x' ↔
      ∃ t ∈ twC D, ∃ u ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin (n + 1)), eM x' = t * eM x * u := fun x x' => by
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨eM t, ht, eM u, hu, by rw [map_mul, map_mul]⟩
    · rintro ⟨t, ht, u, hu, e⟩
      obtain ⟨t, rfl⟩ := hsurj t
      obtain ⟨u, rfl⟩ := hsurj u
      exact ⟨t, ht, u, hu, hinj (by rw [e, map_mul, map_mul])⟩
  let Rel : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → FiniteAdelicUnitaryGroup₂ E (n + 1) → Prop := fun x y => IsNormOfAdmissiblePoint W D (eM x) y
  have h4 : ∀ x x' y y', Rel x y → Rel x' y' → (DoubleCoset.mk T U x = DoubleCoset.mk T U x' ↔ (cjA E (n + 1)).r y y') :=
    fun x x' y y' r r' => (hmk x x').trans (g4 hS hL hU hB r r')
  let F : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ := fun x => fH W τ (e0 E _ (star x * rat δ * x))
  have hF1 : ∀ x, F x ≠ 0 → ∃ y, Rel x y := fun x hx => g1 hS hL hU hB τ (by rw [← hFx]; exact hx)
  have hF : ∀ x, F x ≠ 0 → (∀ t ∈ T, x⁻¹ * t * x ∈ U → t ∈ T₀) ∧ (U.map (MulAut.conj x).toMonoidHom).relIndex T₀ ≠ 0 :=
    fun x hx => ⟨fun t ht hu => hmemOfConjMem x t ht hu, by
      obtain ⟨y, r⟩ := hF1 x hx
      obtain ⟨r1, -, r3⟩ := g3 hO hG hp τ r
      rw [hw, r3]
      exact adelicCentraliserIndex_ne_zero hO n.succ_pos hEP y (hasPolynomial_minpoly_twistedNorm hr r1)⟩
  have hfs : {d : DoubleCoset.Quotient (T : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) U | F d.out ≠ 0}.Finite := by
    have fin := (heul h0 E hU (n + 1) W τ 0 1 (minpoly E (twistedNorm₂ δ).val) ep0 hEP.1 (by rw [one_mul]; exact hEP)).1
    rw [one_mul] at fin
    refine fin_rel (Rel := Rel) (s := cjA E (n + 1)) (p := fun x => F x ≠ 0) hF1 h4 fin fun x y hx r => ?_
    obtain ⟨r1, r2, -⟩ := g3 hO hG hp τ r
    have c : (cjA E (n + 1)).r (Quotient.mk (cjA E (n + 1)) y).out y := Quotient.exact (Quotient.out_eq _)
    refine ⟨?_, ?_⟩
    · show (Quotient.mk (cjA E (n + 1)) y).out.1.val.charpoly = _
      rw [rel_char c]; exact hasPolynomial_minpoly_twistedNorm hr r1
    · rw [testFunction_eq_of_conj_rel W τ c, ← r2, ← hFx]; exact hx
  have key := horb (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) μ Γ T T₀ U F hUo hUc hΓT hT0T hcomm hdisc (hidx ▸ hm.2.1) hfinite
    (fun t ht x => by show F (t * x) = F x; rw [show F (t * x) = _ from hFx _, show F x = _ from hFx _, map_mul]; exact FG_left τ ht _)
    (fun u hu x => by show F (x * u) = F x; rw [show F (x * u) = _ from hFx _, show F x = _ from hFx _, map_mul]; exact FG_right τ D hu _)
    hF hfs
  let a : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ := fun x => ((U.map (MulAut.conj x).toMonoidHom).relIndex T₀ : ℂ) * F x
  have hb : ∀ y y', (cjA E (n + 1)).r y y' → hh W τ y = hh W τ y' ∧ (y ∈ {γ' | RH D γ'} ↔ y' ∈ {γ' | RH D γ'}) :=
    fun y y' c => ⟨hh_eq_of_cjA_rel W τ y y' c, RH_of_cjA_rel c, RH_of_cjA_rel ((cjA E (n + 1)).symm c)⟩
  have h3 : ∀ x y, Rel x y → y ∈ {γ' | RH D γ'} ∧ a x = hh W τ y := fun x y r => by
    obtain ⟨r1, r2, r3⟩ := g3 hO hG hp τ r
    refine ⟨r1, ?_⟩
    show ((U.map (MulAut.conj x).toMonoidHom).relIndex T₀ : ℂ) * F x = _
    rw [hw, r3, show F x = _ from hFx x, r2, hh, Pi.one_apply, one_mul]
  have hsum := sum_rel (T := T) (U := U) (s := cjA E (n + 1)) (Rel := Rel) a (hh W τ) (fun y => y ∈ {γ' | RH D γ'})
    (p := fun x => F x ≠ 0) (fun x hx h => hx (by show _ * F x = 0; rw [h, mul_zero]))
    (fun x x' e => by
      by_cases hx : F x = 0
      · have hx' : F x' = 0 := by
          obtain ⟨t, ht, u, hu, e'⟩ := (hmk x x').1 e
          rw [show F x' = _ from hFx x', e', FG_right τ D hu, FG_left τ ht, ← hFx]; exact hx
        show _ * F x = _ * F x'
        rw [hx, hx', mul_zero, mul_zero]
      · have hx' : F x' ≠ 0 := by
          obtain ⟨t, ht, u, hu, e'⟩ := (hmk x x').1 e
          rw [show F x' = _ from hFx x', e', FG_right τ D hu, FG_left τ ht, ← hFx]; exact hx
        obtain ⟨y, r⟩ := hF1 x hx
        obtain ⟨y', r'⟩ := hF1 x' hx'
        rw [(h3 _ _ r).2, (h3 _ _ r').2]
        exact (hb _ _ ((h4 _ _ _ _ r r').1 e)).1)
    hF1
    (fun y hy hb0 => by
      have hf : fG W τ y.1 ≠ 0 := fun e => hb0 (by rw [hh, e, mul_zero])
      obtain ⟨X, r⟩ := g2 (W := W) hS τ hy hf
      obtain ⟨x, rfl⟩ := hsurj X
      exact ⟨x, r⟩)
    h3 h4 hb
  have hmg : mP (n + 1) (minpoly E (twistedNorm₂ δ).val) = (((Γ ⊔ T₀).relIndex T : ℂ) / Nat.card (Γ ⊓ T₀ : Subgroup _)) := by
    rw [← hch, ← hm.1, mG, hidx, hcard]
  have hset : {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} = (U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) := Set.ext fun _ => mem_adelicMaximalCompact_iff₂
  rw [key, hset, hmg, WeightedCompactClassCount]
  exact congrArg _ hsum
end UnitaryTraceFormula.TwistedOrbitalIntegral
namespace UnitaryTraceFormula
theorem twistedOrbitalFormula_holds : TwistedOrbitalFormula := by
  intro h0 horb hmpr heul E _ _ _ n hB μ hμ hμr W τ δ hr
  refine ⟨UnitaryOrbitalIntegral.isUnitCircleSeparable_minpoly (A := A0 E n) n.succ_pos hr, fun γ' h => TwistedOrbitalIntegral.hasPolynomial_minpoly_twistedNorm hr h, ?_⟩
  exact TwistedOrbitalIntegral.main h0 horb hmpr heul hB μ hμ hμr W τ δ hr
end UnitaryTraceFormula
end
end
