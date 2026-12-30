import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesAtOnePrime

open Filter Complex MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem card_shifts {χ : QuaternionForms.WeilReal → ℂ} {μ : Multiset ℂ} (h : FiniteCoverTheory.HasShifts χ μ) : χ 1 = μ.card := by
  have p : QuaternionForms.WeilReal.pos 1 = 0 := by simp [QuaternionForms.WeilReal.pos]
  have q : QuaternionForms.WeilReal.phase 1 = 1 := by simp [QuaternionForms.WeilReal.phase]
  induction h with
  | add _ _ a b => simp [a, b]
  | _ => simp [p, q]

theorem one_of (roots : St_roots) (sig : St_sig) (obeys : St_obeys) (xi : St_xi) (closed : St_closed) (spec : St_spec)
    (zeros : St_zeros) (ratio : Ratio) (pos : St_pos) : One := by
  intro L _ _ Z Θ N hE hA
  obtain ⟨ι, j, κ, S, cS, pos_j_eq_deg_mul_log, jfr, loc⟩ := sig L Z Θ N hE hA
  choose X XT X1 XF using fun p : Nat.Primes => @s_one p ⟨p.2⟩
  choose θ hθ using fun p : Nat.Primes => @Local.deg_surjective p ⟨p.2⟩ 1
  obtain ⟨s0, sa, st⟩ := spec Z S
  let P (φ : C(Z, ℂ)) (d : ℕ) (A : LFunctionData) : Prop := φ 1 = d ∧ A.Ok d ∧ Spec S φ A.n ∧
    (∀ p (k : ℕ+), ((X p).map (j p)).E k φ = ps k (A.β p)) ∧ ∫ g : Z.ker, φ g ∂Zeros.haar Z = A.T.card
  have int (φ : C(Z, ℂ)) : Integrable (fun g : Z.ker => φ g) (Zeros.haar Z) :=
    Factors.integrable _ (φ.continuous.comp continuous_subtype_val)
  have main (φ : C(Z, ℂ)) : ∃ A, ∀ d, IsChar d φ → P φ d A := by
    by_cases h : ∃ d, IsChar d φ
    swap
    · exact ⟨.zero, fun d hd => absurd ⟨d, hd⟩ h⟩
    obtain ⟨d, hφ⟩ := h
    obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
    have key := FiniteCoverTheory.Completion.induct_twists (P := fun f => ∃ ψ : C(Z, ℂ), ⇑ψ = f ∧ ∃ d A, P ψ d A) ⟨π, cπ⟩
      ⟨0, rfl, 0, .zero, by simp, closed.1, s0, by simp [LFunctionData.zero, ps], by simp [LFunctionData.zero]⟩ ?_ fun ρ τ => ?_
    · obtain ⟨ψ, e, d', A, h⟩ := key
      obtain rfl : φ = ψ := ContinuousMap.ext fun z => by rw [e, ← eπ]; rfl
      refine ⟨A, fun d hd => ?_⟩
      obtain rfl : d = d' := by exact_mod_cast hd.map_one.symm.trans h.1
      exact h
    · rintro _ _ ⟨f, rfl, d, A, f1, f2, f3, f4, f5⟩ ⟨g, rfl, e, B, g1, g2, g3, g4, g5⟩
      refine ⟨f + g, rfl, d + e, A.add B, by simp [f1, g1], closed.2.1 _ _ _ _ f2 g2, sa _ _ _ _ f3 g3, fun p k => ?_, ?_⟩
      · rw [map_add, f4, g4]; simp [LFunctionData.add, ps]
      · simp only [ContinuousMap.add_apply, integral_add (int f) (int g), f5, g5, LFunctionData.add, Multiset.card_add, Nat.cast_add]
    · let := ρ.fintype; let := ρ.dec
      let χ : C(Z, ℂ) := ⟨ρ.char, ρ.continuous_char⟩
      have cχ : IsChar ρ.dim ρ.char := Automorphic.isChar_trace ρ.hom ρ.continuous ρ.mem_unitary
      obtain ⟨b, r, n, hb, hr, ir, fo, sp⟩ := obeys Z κ S cS ρ
      obtain ⟨μ, hμ⟩ := FiniteCoverTheory.exists_hasShifts (ContinuousMonoidHom.comp ⟨ρ.hom.codRestrict _ ρ.mem_unitary, ρ.continuous.subtype_mk _⟩ ι)
      choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (j p) (hθ p)
      choose β b1 b2 b3 using fun p : Nat.Primes => @roots p ⟨p.2⟩ _ _ _ (cχ.comp (j p).toMonoidHom (j p).continuous) (hM p)
      have fa := fun p => (loc ρ b hb).2 p _ (hM p)
      obtain ⟨Q, Ξ, ok⟩ := xi b ρ.dim r n μ β fo hr ((loc ρ b hb).1 _ hμ.factorOf)
        ⟨by have := card_shifts hμ; simp only [map_one, OneMemClass.coe_one, Matrix.trace_one] at this; exact_mod_cast this.symm, hμ.re_nonneg⟩
        (fun p => ⟨b1 p, b2 p⟩) fun p s hs => (fa p s hs).symm.trans (b3 p s hs)
      have te (p : Nat.Primes) (k : ℕ+) : (X p).E k (χ.comp (j p)) = ps k (β p) := by
        obtain ⟨A, B, h1, h2, h3⟩ := XF p (χ.comp (j p)) (M p) (hM p)
        have t := @OnePrime.terms_eq p p.2 (fun j => b (j * Real.log p)) _ fun _ => hb.2 _
        rw [h3, ← t (fun z hz => (h1 z hz).2) (fun s hs => (fa p s hs).symm.trans (h2 s hs)),
          t (A := β p) (B := 0) (fun z hz => (b2 p z (by simpa using hz)).2) fun s hs => ((fa p s hs).symm.trans (b3 p s hs)).trans (by simp [eulerFactorPolynomial])]
        simp [ps]
      have := Z.continuous_pos
      let w : C(Z, ℂ) := ⟨fun z => exp (τ * Z.pos z * I), by fun_prop⟩
      refine ⟨w * χ, rfl, ρ.dim, _, by simp [w, χ, ρ.char_one], closed.2.2 _ _ τ ok, by convert st _ _ τ sp using 1 <;> rfl, fun p k => ?_, ?_⟩
      · trans (((p : ℕ) : ℂ) ^ (τ * I)) ^ (k : ℕ) * (X p).E k (χ.comp (j p))
        · refine (X p).smul fun g hg => congrArg (· * χ (j p g)) ?_
          rw [XT] at hg
          show exp (τ * Z.pos (j p g) * I) = _
          rw [pos_j_eq_deg_mul_log, hg, cpow_def_of_ne_zero (by exact_mod_cast p.2.ne_zero), ← exp_nat_mul]
          congr 1; push_cast; ring
        · simp only [te, LFunctionData.twist, ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left]
      · simp only [LFunctionData.twist, Multiset.card_map, Multiset.card_replicate, ← ir]
        refine integral_congr_ae (.of_forall fun g => ?_)
        have : Z.pos g = 0 := g.2
        simp [this, w, χ]
  choose A hA' using main
  refine ⟨fun p => (X p).map (j p), A, fun p => (isFrobenius_frob N p).1, X1, fun d φ hφ => ?_, fun d φ h => (hA' φ d h).2.1, fun d φ h => (hA' φ d h).2.2.2.1,
    fun d φ h => (hA' φ d h).2.2.2.2, pos zeros ratio Z κ S A cS fun d φ h => ⟨(hA' φ d h).2.1, (hA' φ d h).2.2.1⟩⟩
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
  filter_upwards [jfr _ ⟨π, cπ⟩ (FiniteCoverTheory.Join.lie_unitary d)] with p ⟨h0, h1⟩ k
  rintro _ ⟨g, hg, rfl⟩
  rw [XT] at hg
  have e := h0 (((θ p, 1) ^ (k : ℕ))⁻¹ * g) (by simp [Local.Fields.deg_mul, Local.Fields.deg_inv, Local.Fields.deg_pow, hθ, show _ = _ from hg])
  obtain ⟨c, hc⟩ := isConj_iff.1 ((h1 (θ p, 1) (hθ p)).pow k)
  simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at e
  rw [e, ← map_pow] at hc
  rw [← eπ, ← eπ]
  refine (congrArg (fun x => x.val.trace) hc).symm.trans ?_
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]; rfl

end GeneralLinearForms.B
