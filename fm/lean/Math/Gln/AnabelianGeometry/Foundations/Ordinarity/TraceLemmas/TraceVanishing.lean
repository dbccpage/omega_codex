import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

section TwistedTraceCyclicity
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

private theorem kaehlerDifferential_iterate_map_add (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ)
    (x y : KaehlerDifferential k F) : (⇑C)^[s] (x + y) = (⇑C)^[s] x + (⇑C)^[s] y := by
  induction s generalizing x y with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private theorem ps_add (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (x y : KaehlerDifferential k F) : TwistedCartierOperator C P s a (x + y) = TwistedCartierOperator C P s a x + TwistedCartierOperator C P s a y := by
  unfold TwistedCartierOperator
  rw [smul_add, map_add, kaehlerDifferential_iterate_map_add]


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


private theorem add_smul_reducedDivisor_add_smul (S : Finset (HPlace k F)) (D : HDiv k F) (i j : ℕ) :
    D + (i : ℤ) • ReducedDivisorOfFinset₃ S + (j : ℤ) • ReducedDivisorOfFinset₃ S = D + ((i + j : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S := by
  rw [Nat.cast_add, add_smul, add_assoc]

private theorem ar1 (j n Q : ℕ) (hQ : 2 ≤ Q) (hj : 4 * n + 2 ≤ j) :
    (j + n + n + Q - 1) / Q + n ≤ j := by
  obtain ⟨r, rfl⟩ : ∃ r, j = n + r := ⟨j - n, by omega⟩
  have : (n + r + n + n + Q - 1) / Q ≤ r := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    have h2 : r + 3 * n + 1 ≤ r * Q := by nlinarith
    generalize r * Q = t at *
    omega
  omega

private theorem cartier_iterate_pow_smul₂ {q : ℕ} (C : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hC : IsCartier q C) (s : ℕ) (c : F) (ζ : KaehlerDifferential k F) :
    (⇑C)^[s] (c ^ (q ^ s) • ζ) = c • (⇑C)^[s] ζ := by
  induction s generalizing ζ with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul, hC.semi, ih]

private theorem twistedCartierOperator_mul_smul {q : ℕ} {m : FrobeniusModel q k F} (C P : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hC : IsCartier q C) (hP : IsAutActionOnForms m.pi P) (a b c : F) (ω : KaehlerDifferential k F) :
    TwistedCartierOperator C P m.s a ((b * m.InverseAutPow c) • ω) = c • TwistedCartierOperator C P m.s a (b • ω) := by
  unfold TwistedCartierOperator FrobeniusModel.InverseAutPow
  have h1 : a • ((b * m.pi.σ.symm c ^ m.Q) • ω) = (m.pi.σ.symm c ^ m.Q) • (a • b • ω) := by
    simp only [smul_smul]
    congr 1
    ring
  rw [h1, hP.smul, map_pow, RingEquiv.apply_symm_apply]
  unfold FrobeniusModel.Q
  exact cartier_iterate_pow_smul₂ C hC m.s c _


private theorem cyc {M : Type u} [AddCommGroup M] [Module k M] (p p' : Submodule k M) (hle : p ≤ p')
    [FiniteDimensional k p] [FiniteDimensional k p'] (f : M →ₗ[k] M) (U : M → M)
    (LA : p' →ₗ[k] p') (hLA : ∀ x, (LA x : M) = U x) (hA : ∀ x ∈ p', U x ∈ p)
    (hmul : ∀ x ∈ p, f x ∈ p') (hkey : ∀ x ∈ p', f (U x) ∈ p) :
    ∃ X : p →ₗ[k] p, (∀ x : p, (X x : M) = f (U x)) ∧ ∃ Y : p →ₗ[k] p,
      (∀ x : p, (Y x : M) = U (f x)) ∧ LinearMap.trace k p X = LinearMap.trace k p Y := by
  let A : p' →ₗ[k] p := LinearMap.codRestrict p (p'.subtype ∘ₗ LA) (fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [hLA]; exact hA _ x.2)
  let B : p →ₗ[k] p' := LinearMap.codRestrict p' (f ∘ₗ p.subtype) (fun x => hmul _ x.2)
  have hAv : ∀ x, (A x : M) = U x := fun x => hLA x
  have hBv : ∀ x, (B x : M) = f x := fun x => rfl
  let X : p →ₗ[k] p := LinearMap.codRestrict p (f ∘ₗ p'.subtype ∘ₗ LA ∘ₗ Submodule.inclusion hle)
    (fun x => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [hLA]; exact hkey _ (hle x.2))
  have hXv : ∀ x : p, (X x : M) = f (U x) := fun x => by
    show f (LA (Submodule.inclusion hle x) : M) = _
    rw [hLA]; rfl
  refine ⟨X, hXv, A ∘ₗ B, fun x => by rw [LinearMap.comp_apply, hAv, hBv], ?_⟩
  rw [← LinearMap.trace_comp_comm' A B]
  exact (tr_sub p p' hle (B ∘ₗ A) X (fun x => by
      rw [LinearMap.comp_apply, hBv, hAv]; exact hkey _ x.2)
    (fun x => by rw [hXv, LinearMap.comp_apply, hBv, hAv])).symm

end TwistedTraceCyclicity

theorem twistedTraceInvariantOfHyp_holds (q : ℕ) : TwistedTraceInvariantOfHyp.{u} q := by
  intro k F _ _ _ _ _ hq hfr hFF g hg hg2 hgq m hCart hRR hOps hLin hPsW C P hC hP S hS D a ha hdiv
    hDS n b c hb hc
  have hQ2 : 2 ≤ m.Q := le_trans hq.two_le (Nat.le_self_pow m.s_pos.ne' q)
  refine ⟨4 * n + 2, fun j hj => ?_⟩
  have hO := hOps k F hq hfr hFF g hg hg2 hgq m hCart
  have hmono : BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) ≤ BoundedPoleForms k F (D + ((j + n : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) :=
    hO.1 _ _ (dle S D (Nat.le_add_right j n))
  have hmul : ∀ ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S), c • ω ∈ BoundedPoleForms k F (D + ((j + n : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro ω hω
    have h1 := hO.2.1 c ((n : ℤ) • ReducedDivisorOfFinset₃ S) _ hc ω hω
    rwa [add_smul_reducedDivisor_add_smul] at h1
  have hkey : ∀ ω ∈ BoundedPoleForms k F (D + ((j + n : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S),
      c • TwistedCartierOperator C P m.s (a * b) ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro ω hω
    have h1 := hPsW k F hq hfr hFF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS n b hb (j + n) ω hω
    rw [ps_mul] at h1
    have h2 := hO.2.1 c ((n : ℤ) • ReducedDivisorOfFinset₃ S) _ hc _ h1
    rw [add_smul_reducedDivisor_add_smul] at h2
    exact hO.1 _ _ (dle S D (ar1 j n m.Q hQ2 hj)) h2
  have hA : ∀ ω ∈ BoundedPoleForms k F (D + ((j + n : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S),
      TwistedCartierOperator C P m.s (a * b) ω ∈ BoundedPoleForms k F (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) := by
    intro ω hω
    have h1 := hPsW k F hq hfr hFF g hg hg2 hgq m hCart C P hC hP S hS D a ha hdiv hDS n b hb (j + n) ω hω
    rw [ps_mul] at h1
    exact hO.1 _ _ (dle S D (le_trans (Nat.le_add_right _ n) (ar1 j n m.Q hQ2 hj))) h1
  obtain ⟨LA, hLA⟩ := hLin k F hq hfr hFF g hg hg2 hgq m C P (a * b) _ hC hP
    (fun ω hω => hmono (hA ω hω))
  have := (hRR k F hq hfr hFF g hg hg2 hgq m (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)).1
  have := (hRR k F hq hfr hFF g hg hg2 hgq m (D + ((j + n : ℕ) : ℤ) • ReducedDivisorOfFinset₃ S)).1
  obtain ⟨X, hX, Y, hY, hXY⟩ := cyc _ _ hmono (DistribSMul.toLinearMap k (KaehlerDifferential k F) c)
    (TwistedCartierOperator C P m.s (a * b)) LA hLA hA hmul hkey
  rw [tr_eq _ _ X (fun ω => by rw [hX, twistedCartierOperator_mul_smul C P hC hP, ps_mul]; rfl),
    tr_eq _ _ Y (fun ω => by rw [hY, mul_smul]; exact (ps_mul C P m.s a b _).symm), hXY]

end

end O
end PadicSections
