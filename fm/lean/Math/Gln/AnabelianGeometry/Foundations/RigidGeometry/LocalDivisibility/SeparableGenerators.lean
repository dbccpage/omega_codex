import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.CommonDenominators
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace SeparableGeneratorEvaluation
open GeneratorRootEvaluation SeriesEvaluationValue
variable {κ Fb B L : Type} [Field κ] [Field Fb] [Algebra κ Fb] [Field B] [Algebra κ B] [Field L] [Algebra B L] [Algebra Fb L]
  (hXc : ∀ c : κ, algebraMap Fb L (algebraMap κ Fb c) = algebraMap B L (algebraMap κ B c))
  (Q : HPlace B L) (W : Submodule B L) (h1 : 1 ∈ W) (hm : ∀ x y, x ∈ W → y ∈ W → x * y ∈ W) (e : L → B)
  (hv : ∀ h ∈ W, Val Q h (e h)) (ι : Fb →ₐ[κ] B)

include Q hv hm in
theorem e_mul {x y : L} (hx : x ∈ W) (hy : y ∈ W) : e (x * y) = e x * e y :=
  uniq Q (hv _ (hm _ _ hx hy)) (val_mul Q (hv x hx) (hv y hy))

include Q hv in
theorem e_add {x y : L} (hx : x ∈ W) (hy : y ∈ W) : e (x + y) = e x + e y :=
  uniq Q (hv _ (W.add_mem hx hy)) (val_add Q (hv x hx) (hv y hy))

include h1 in
theorem c_mem (c : B) : algebraMap B L c ∈ W := by
  simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c h1

include Q h1 hv in
theorem e_c (c : B) : e (algebraMap B L c) = c := uniq Q (hv _ (c_mem W h1 c)) (val_const Q c)

include hXc Q hv h1 hm in
def EmbeddingValueSubalgebra : Subalgebra κ Fb where
  carrier := {a | algebraMap Fb L a ∈ W ∧ e (algebraMap Fb L a) = ι a}
  mul_mem' := by
    rintro a a' ⟨ha, ea⟩ ⟨ha', ea'⟩
    refine ⟨by rw [map_mul]; exact hm _ _ ha ha', ?_⟩
    rw [map_mul, map_mul, e_mul Q W hm e hv ha ha', ea, ea']
  add_mem' := by
    rintro a a' ⟨ha, ea⟩ ⟨ha', ea'⟩
    refine ⟨by rw [map_add]; exact W.add_mem ha ha', ?_⟩
    rw [map_add, map_add, e_add Q W e hv ha ha', ea, ea']
  algebraMap_mem' := by
    intro c
    refine ⟨by rw [hXc]; exact c_mem W h1 _, ?_⟩
    rw [hXc, e_c Q W h1 e hv, AlgHom.commutes]

include hXc in
def ψ : EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι →+* W.toSubalgebra h1 hm where
  toFun a := ⟨algebraMap Fb L a, a.2.1⟩
  map_one' := by ext; simp
  map_mul' a a' := by ext; simp
  map_zero' := by ext; simp
  map_add' a a' := by ext; simp

theorem ψ_val (a : EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι) : (ψ hXc Q W h1 hm e hv ι a : L) = algebraMap Fb L a := rfl

theorem ev_ψ (a : EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι) : evA Q W h1 hm e hv (ψ hXc Q W h1 hm e hv ι a) = ι a := a.2.2

theorem gen_sep (t u : Fb) (hsep : Algebra.IsSeparable κ⟮t⟯ Fb) (ht : t ∈ EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι)
    (hu : u ∈ EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι) :
    Gd (evA Q W h1 hm e hv) (ψ hXc Q W h1 hm e hv ι ⟨t, ht⟩) (ψ hXc Q W h1 hm e hv ι ⟨u, hu⟩) := by
  set G1 := EmbeddingValueSubalgebra hXc Q W h1 hm e hv ι
  set ps := ψ hXc Q W h1 hm e hv ι
  set ev := evA Q W h1 hm e hv
  let t1 : G1 := ⟨t, ht⟩
  let u1 : G1 := ⟨u, hu⟩
  have polarization_condition : ∀ p : κ[X], Gd ev (ps t1) (ps (aeval t1 p)) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have : ps (aeval t1 (C a)) = algebraMap B _ (algebraMap κ B a) := by
        ext; rw [aeval_C, ψ_val]; exact hXc a
      rw [this]; exact good_algebraMap _ _ _
    | add p q hp hq => rw [map_add, map_add]; exact good_add₃ _ _ hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]; exact good_mul₂ _ _ h (good_parameter _ _)
  set μ := minpoly κ⟮t⟯ u
  have hs : μ.Separable := Algebra.IsSeparable.isSeparable κ⟮t⟯ u
  obtain ⟨d, hd, hp⟩ := SimpleExtensionCommonDenominator.denom t (fun i => (μ.coeff i : Fb)) (fun i => (μ.coeff i).2) (μ.natDegree + 1)
  have hp' : ∀ i, ∃ p : κ[X], aeval t d * (μ.coeff i : Fb) = aeval t p := by
    intro i
    by_cases hi : i < μ.natDegree + 1
    · exact hp i hi
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  set pb := C (aeval t d) * μ.map (algebraMap κ⟮t⟯ Fb)
  have hcv : ∀ p : κ[X], ((aeval t1 p : G1) : Fb) = aeval t p := fun p => by
    exact (Polynomial.aeval_algHom_apply G1.val t1 p).symm
  have hl : pb ∈ lifts G1.val.toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨p, hpp⟩ := hp' n
    refine ⟨aeval t1 p, ?_⟩
    rw [coeff_C_mul, coeff_map]
    change ((aeval t1 p : G1) : Fb) = _
    rw [hcv, ← hpp]; rfl
  obtain ⟨P1, hP1⟩ := (mem_lifts pb).1 hl
  have hco : ∀ n, Gd ev (ps t1) (ps (P1.coeff n)) := by
    intro n
    obtain ⟨p, hpp⟩ := hp' n
    have : P1.coeff n = aeval t1 p := by
      apply Subtype.ext
      have := congrArg (fun q => q.coeff n) hP1
      simp only [coeff_map] at this
      rw [hcv, ← hpp]
      change G1.val.toRingHom (P1.coeff n) = _
      rw [this, coeff_C_mul, coeff_map]; rfl
    rw [this]; exact polarization_condition p
  have hev : ∀ q : Polynomial G1, ((q.eval u1 : G1) : Fb) = (q.map G1.val.toRingHom).eval u := fun q => by
    have := Polynomial.eval_map_apply (p := q) G1.val.toRingHom u1
    exact this.symm
  have h0 : P1.eval u1 = 0 := by
    apply Subtype.ext
    rw [hev, hP1]
    simp [pb, eval_map_algebraMap, μ]
  have hd0 : (((derivative P1).eval u1 : G1) : Fb) ≠ 0 := by
    rw [hev, ← derivative_map, hP1]
    simp only [pb, derivative_C_mul, eval_mul, eval_C, derivative_map, eval_map_algebraMap]
    exact mul_ne_zero hd (hs.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine good_of_simple_root ev (ps t1) (P1.map ps) (fun n => by rw [coeff_map]; exact hco n) (ps u1) ?_ ?_
  · rw [eval_map_apply, h0, map_zero]
  · rw [derivative_map, eval_map_apply, ev_ψ]
    exact (map_ne_zero_iff ι ι.toRingHom.injective).2 hd0
end SeparableGeneratorEvaluation
end PadicSections.G.LocalCurveModels
