import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

section OTTPfTStab2H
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

private theorem kaehlerDifferential_iterate_map_add₂ (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ)
    (x y : KaehlerDifferential k F) : (⇑C)^[s] (x + y) = (⇑C)^[s] x + (⇑C)^[s] y := by
  induction s generalizing x y with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private theorem ps_add (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (x y : KaehlerDifferential k F) : TwistedCartierOperator C P s a (x + y) = TwistedCartierOperator C P s a x + TwistedCartierOperator C P s a y := by
  unfold TwistedCartierOperator
  rw [smul_add, map_add, kaehlerDifferential_iterate_map_add₂]


private theorem tr_sub {M : Type u} [AddCommGroup M] [Module k M] (p p' : Submodule k M)
    (hle : p ≤ p') [FiniteDimensional k p'] (L1 : p' →ₗ[k] p') (L0 : p →ₗ[k] p)
    (hin : ∀ x : p', (L1 x : M) ∈ p) (h : ∀ x : p, (L0 x : M) = L1 ⟨x, hle x.2⟩) :
    LinearMap.trace k p' L1 = LinearMap.trace k p L0 := by
  have hf : ∀ x, L1 x ∈ p.comap p'.subtype := fun x => hin x
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ L1 hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hle)]
  congr 1
  ext x
  rw [LinearEquiv.conj_apply]
  simp [h]

end OTTPfTStab2H

theorem twistedTraceStableOfHyp_holds (q : ℕ) : TwistedTraceStableOfHyp.{u} q := by
  intro k F _ _ _ _ _ hq hfr hFF g hg hg2 hgq m hCart hRR hOps hLin hPsW C P hC hP S hS D a ha hdiv
    hDS n b hb j hj
  have hQ2 : 2 ≤ m.Q := le_trans hq.two_le (Nat.le_self_pow m.s_pos.ne' q)
  have hle : BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) ≤ BoundedPoleForms k F (D + ((j + 1 : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) :=
    (hOps k F hq hfr hFF g hg hg2 hgq m hCart).1 _ _ (dle S D (Nat.le_succ j))
  have hinto : ∀ ω ∈ BoundedPoleForms k F (D + ((j + 1 : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S),
      TwistedCartierOperator C P m.s (a * b) ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro ω hω
    have h1 := hPsW k F hq hfr hFF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS n b hb (j + 1) ω hω
    rw [ps_mul] at h1
    refine (hOps k F hq hfr hFF g hg hg2 hgq m hCart).1 _ _ (dle S D ?_) h1
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have h2 : j + n + 1 ≤ j * m.Q := by nlinarith
    generalize j * m.Q = t at *
    omega
  obtain ⟨L1, hL1⟩ := hLin k F hq hfr hFF g hg hg2 hgq m C P (a * b) _ hC hP
    (fun ω hω => hle (hinto ω hω))
  obtain ⟨L0, hL0⟩ := hLin k F hq hfr hFF g hg hg2 hgq m C P (a * b) _ hC hP
    (fun ω hω => hinto ω (hle hω))
  have := (hRR k F hq hfr hFF g hg hg2 hgq m (D + ((j + 1 : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S)).1
  rw [tr_eq (fun ω => TwistedCartierOperator C P m.s a (b • ω)) _ L1 (fun ω => by rw [hL1, ps_mul]),
    tr_eq (fun ω => TwistedCartierOperator C P m.s a (b • ω)) _ L0 (fun ω => by rw [hL0, ps_mul])]
  exact tr_sub _ _ hle L1 L0 (fun x => by rw [hL1]; exact hinto _ x.2)
    (fun x => by rw [hL0, hL1])

end

end O
end PadicSections
