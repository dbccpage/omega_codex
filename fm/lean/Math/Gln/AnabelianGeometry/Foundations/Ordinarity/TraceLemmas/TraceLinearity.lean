import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

section OTTPfTTLin2H
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem tr_eq (U : KaehlerDifferential k F → KaehlerDifferential k F) (E : HDiv k F)
    (L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E) (hL : ∀ ω : BoundedPoleForms k F E, (L ω : KaehlerDifferential k F) = U ω) :
    DifferentialSpaceTrace U E = LinearMap.trace k (BoundedPoleForms k F E) L := by
  have h : ∃ L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E, ∀ ω : BoundedPoleForms k F E, (L ω : KaehlerDifferential k F) = U ω :=
    ⟨L, hL⟩
  unfold DifferentialSpaceTrace
  rw [dif_pos h]
  congr 1
  ext ω
  rw [h.choose_spec ω, hL ω]

private theorem sd_nonneg (S : Finset (HPlace k F)) (V : HPlace k F) : 0 ≤ ReducedDivisorOfFinset₃ S V := by
  classical
  unfold ReducedDivisorOfFinset₃
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun x _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

private theorem dle (S : Finset (HPlace k F)) (D : HDiv k F) {i j : ℕ} (h : i ≤ j) :
    D + (i : ℤ) • ReducedDivisorOfFinset₃ S ≤ D + (j : ℤ) • ReducedDivisorOfFinset₃ S := by
  rw [Finsupp.le_def]
  intro V
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 := sd_nonneg S V
  have h2 : (i : ℤ) ≤ j := by exact_mod_cast h
  nlinarith

private theorem ps_mul (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a b : F)
    (ω : KaehlerDifferential k F) : TwistedCartierOperator C P s a (b • ω) = TwistedCartierOperator C P s (a * b) ω := by
  unfold TwistedCartierOperator
  rw [mul_smul]

private theorem kaehlerDifferential_iterate_map_add₃ (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ)
    (x y : KaehlerDifferential k F) : (⇑C)^[s] (x + y) = (⇑C)^[s] x + (⇑C)^[s] y := by
  induction s generalizing x y with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private theorem ps_add (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (x y : KaehlerDifferential k F) : TwistedCartierOperator C P s a (x + y) = TwistedCartierOperator C P s a x + TwistedCartierOperator C P s a y := by
  unfold TwistedCartierOperator
  rw [smul_add, map_add, kaehlerDifferential_iterate_map_add₃]

end OTTPfTTLin2H

theorem twistedTraceLinearOfHyp_holds (q : ℕ) : TwistedTraceLinearOfHyp.{u} q := by
  intro k F _ _ _ _ _ hq hfr hFF g hg hg2 hgq m hCart hRR hOps hLin hPsW C P hC hP S hS D a ha hdiv
    hDS n b b' hb hb' j hj
  have hQ2 : 2 ≤ m.Q := le_trans hq.two_le (Nat.le_self_pow m.s_pos.ne' q)
  have hmaps : ∀ x : F, InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) x → ∀ ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S),
      TwistedCartierOperator C P m.s (a * x) ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro x hx ω hω
    have h1 := hPsW k F hq hfr hFF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS n x hx j ω hω
    rw [ps_mul] at h1
    refine (hOps k F hq hfr hFF g hg hg2 hgq m hCart).1 _ _ (dle S D ?_) h1
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have h2 : j + n ≤ j * m.Q := by nlinarith
    generalize j * m.Q = t at *
    omega
  obtain ⟨L, hL⟩ := hLin k F hq hfr hFF g hg hg2 hgq m C P (a * b) _ hC hP (hmaps b hb)
  obtain ⟨L', hL'⟩ := hLin k F hq hfr hFF g hg hg2 hgq m C P (a * b') _ hC hP (hmaps b' hb')
  have e1 := tr_eq (fun ω => TwistedCartierOperator C P m.s a (b • ω)) _ L (fun ω => by rw [hL, ps_mul])
  refine ⟨?_, fun c => ?_⟩
  · have e2 := tr_eq (fun ω => TwistedCartierOperator C P m.s a (b' • ω)) _ L' (fun ω => by rw [hL', ps_mul])
    have e3 := tr_eq (fun ω => TwistedCartierOperator C P m.s a ((b + b') • ω)) _ (L + L') (fun ω => by
      rw [LinearMap.add_apply, Submodule.coe_add, hL, hL', add_smul, ps_add, ps_mul, ps_mul])
    rw [e1, e2, e3, map_add]
  · have e3 := tr_eq (fun ω => TwistedCartierOperator C P m.s a ((algebraMap k F c * b) • ω)) _ (c • L) (fun ω => by
      have h3 : (algebraMap k F c * b) • (ω : KaehlerDifferential k F) =
          b • ((c • ω : BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)) : KaehlerDifferential k F) := by
        rw [Submodule.coe_smul, mul_comm, mul_smul, algebraMap_smul]
      rw [LinearMap.smul_apply, h3, ps_mul, ← hL, map_smul])
    rw [e1, e3, map_smul, smul_eq_mul]

end

end O
end PadicSections
