import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Filter Submodule
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {g : ℤ} {A B D : Dv k Y.F} {s t : Y.F}
theorem riemannRochSpace_mul_le (D E : Dv k Y.F) : RiemannRochSubmodule₅ D * RiemannRochSubmodule₅ E ≤ RiemannRochSubmodule₅ (D + E) := mul_le.2 fun a ha b hb => (mem_riemannRochSpace _ _).2 (or_iff_not_imp_left.2 fun n V => by
  have a0 := left_ne_zero_of_mul n
  have b0 := right_ne_zero_of_mul n
  have := ((mem_riemannRochSpace _ _).1 ha).resolve_left a0 V
  have := ((mem_riemannRochSpace _ _).1 hb).resolve_left b0 V
  rw [ord_mul V a0 b0, Finsupp.add_apply]
  omega)
theorem riemannRochSpace_sub_divisor_le_mul {U : Submodule k Y.F} (s0 : s ≠ 0) (u : s ∈ U) : RiemannRochSubmodule₅ (D - dv k s) ≤ U * RiemannRochSubmodule₅ D := fun f hf => by
  rw [← mul_div_cancel₀ f s0]
  refine mul_mem_mul u ((mem_riemannRochSpace _ _).2 (or_iff_not_imp_left.2 fun n V => ?_))
  have f0 : f ≠ 0 := fun q => n (by rw [q, zero_div])
  have := ((mem_riemannRochSpace _ _).1 hf).resolve_left f0 V
  rw [Finsupp.sub_apply, principalDivisor_apply₂] at this
  rw [ord_div V f0 s0]
  omega
theorem LS_add_le_mul_of_pencil (G : IsRiemannGenus k Y.F g) {U : Submodule k Y.F} (s0 : s ≠ 0) (t0 : t ≠ 0) (u : s ∈ U) (u' : t ∈ U) (h : ∀ V, min (ord V s) (ord V t) = -B V) (b : 0 ≤ deg B) (d : 2 * g - 1 ≤ deg D - deg B) :
    RiemannRochSubmodule₅ (D + B) ≤ U * RiemannRochSubmodule₅ D := by
  have := fun E : Dv k Y.F => finiteDimensional_riemannRochSpace₂ E
  have e := finrank_sup_add_finrank_inf_eq (RiemannRochSubmodule₅ (D - dv k s)) (RiemannRochSubmodule₅ (D - dv k t))
  have i : RiemannRochSubmodule₅ (D - dv k s) ⊓ RiemannRochSubmodule₅ (D - dv k t) ≤ RiemannRochSubmodule₅ (D - dv k s - dv k t - B) := fun f hf => (mem_riemannRochSpace _ _).2 (or_iff_not_imp_left.2 fun n V => by
    have a1 := ((mem_riemannRochSpace _ _).1 hf.1).resolve_left n V
    have a2 := ((mem_riemannRochSpace _ _).1 hf.2).resolve_left n V
    have := h V
    simp only [Finsupp.sub_apply, principalDivisor_apply₂] at a1 a2 ⊢
    omega)
  have i' := finrank_mono i
  have r1 := riemannRoch_of_two_mul_genus_sub_one_le_deg G (D := D - dv k s) (by rw [deg_sub, deg_principal_divisor_eq_zero₃]; omega)
  have r2 := riemannRoch_of_two_mul_genus_sub_one_le_deg G (D := D - dv k t) (by rw [deg_sub, deg_principal_divisor_eq_zero₃]; omega)
  have r3 := riemannRoch_of_two_mul_genus_sub_one_le_deg G (D := D - dv k s - dv k t - B) (by simp only [deg_sub, deg_principal_divisor_eq_zero₃]; omega)
  have r4 := riemannRoch_of_two_mul_genus_sub_one_le_deg G (D := D + B) (by rw [deg_add]; omega)
  simp only [riemannRochDim_eq_finrank, deg_sub, deg_add, deg_principal_divisor_eq_zero₃] at r1 r2 r3 r4
  rw [← eq_of_le_of_finrank_le (S₁ := RiemannRochSubmodule₅ (D - dv k s) ⊔ RiemannRochSubmodule₅ (D - dv k t)) (sup_le (riemannRochSpace_mono₁₂ fun V => ?_) (riemannRochSpace_mono₁₂ fun V => ?_)) (by omega)]
  · exact sup_le (riemannRochSpace_sub_divisor_le_mul s0 u) (riemannRochSpace_sub_divisor_le_mul t0 u')
  all_goals
    have := h V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, principalDivisor_apply₂]
    omega
theorem deg_nsmul_divisor₂ (n : ℕ) : deg (n • A) = n * deg A := by rw [← natCast_zsmul, deg_smul]
theorem riemannRochSpace_nsmul_le_pow (G : IsRiemannGenus k Y.F g) (g2 : 2 ≤ g) (s0 : s ≠ 0) (t0 : t ≠ 0) (h : ∀ V, min (ord V s) (ord V t) = -A V) (a : 2 * g - 2 ≤ deg A) {q : ℕ} (q3 : 3 ≤ q) (m : ℕ) :
    RiemannRochSubmodule₅ (((m + 1) * q) • A) ≤ RiemannRochSubmodule₅ (q • A) ^ (m + 1) := by
  have st : ∀ n, 3 ≤ n → ∀ j : ℕ, RiemannRochSubmodule₅ ((n + j) • A) ≤ RiemannRochSubmodule₅ (n • A) * RiemannRochSubmodule₅ (j • A) := fun n hn j => by
    induction j with
    | zero => exact fun f hf => mul_one f ▸ mul_mem_mul hf ((mem_riemannRochSpace _ _).2 (.inr fun V => by simp [ord_one]))
    | succ j ih =>
      rw [← add_assoc, succ_nsmul, succ_nsmul]
      refine (LS_add_le_mul_of_pencil G (U := RiemannRochSubmodule₅ A) s0 t0 ((mem_riemannRochSpace _ _).2 (.inr fun V => h V ▸ min_le_left _ _)) ((mem_riemannRochSpace _ _).2 (.inr fun V => h V ▸ min_le_right _ _)) h (by omega) ?_).trans ?_
      · have : (3 : ℤ) ≤ (n + j : ℕ) := by omega
        rw [deg_nsmul_divisor₂]
        nlinarith
      · rw [mul_comm]
        exact ((mul_le_mul_left ih _).trans (mul_assoc _ _ _).le).trans (mul_le_mul_right (riemannRochSpace_mul_le _ _) _)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (st _ (by nlinarith) q).trans (mul_le_mul_left ih _)
theorem exists_two_sections_no_common_zero {S : Set Y.F} (hS : S ⊆ LL A) (h : ∀ V : Place k Y.F, ∃ s ∈ S, s ∉ LL (A - single V 1)) : ∃ s ∈ span k S, ∃ t ∈ span k S, s ≠ 0 ∧ t ≠ 0 ∧ ∀ V, min (ord V s) (ord V t) = -A V := by
  classical
  obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
  obtain ⟨s, hs, n⟩ := h P
  have s0 : s ≠ 0 := fun q => n (.inl q)
  obtain ⟨t, ht⟩ := exists_forall_notMem_of_forall_ne_top (fun V : ↥(insert P (dv k s + A).support) => (RiemannRochSubmodule₅ (A - single V.1 1)).comap (span k S).subtype) fun V e => by
    obtain ⟨r, hr, n⟩ := h V
    exact n ((mem_riemannRochSpace _ _).1 (e.ge (mem_top (x := (⟨r, subset_span hr⟩ : span k S)))))
  have t0 : t.1 ≠ 0 := fun q => ht ⟨P, Finset.mem_insert_self _ _⟩ ((mem_riemannRochSpace _ _).2 (.inl q))
  have b := ((mem_riemannRochSpace A _).1 (span_mono hS t.2)).resolve_left t0
  refine ⟨s, subset_span hs, t, t.2, s0, t0, fun V => by_contra fun z => ?_⟩
  have a := (hS hs).resolve_left s0 V
  have := b V
  refine ht ⟨V, Finset.mem_insert_of_mem (mem_support_iff.2 (by rw [Finsupp.add_apply, principalDivisor_apply₂]; omega))⟩ ((mem_riemannRochSpace _ _).2 (.inr fun W => ?_))
  show -(A - single V 1 : Dv k Y.F) W ≤ ord W t.1
  have := b W
  rw [Finsupp.sub_apply, single_apply]
  split_ifs with e
  · subst e; omega
  · omega
end
theorem f9_of (rk : RiemannRochWithForms) : F9 := by
  intro p hp k _ _ _ Y d x dx g t K G ty kn g2 p2 a S _ hS nz
  have r1 := rk p k Y d x dx g t K G ty kn 0
  have r2 := rk p k Y d x dx g t K G ty kn K
  rw [sub_zero, riemannRochDim_zero, deg_zero] at r1
  rw [sub_self, riemannRochDim_zero] at r2
  obtain ⟨m, hm⟩ : ∃ m, p = m + 3 := Nat.exists_eq_add_of_le' (by have := hp.out.two_le; omega)
  have dA : 2 * (g : ℤ) - 2 ≤ deg (p ^ a • K) := by
    have : (1 : ℤ) ≤ (p ^ a : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ hp.out.pos
    have : deg K = 2 * g - 2 := by omega
    rw [deg_nsmul_divisor₂]
    nlinarith [show (2 : ℤ) ≤ g by omega]
  obtain ⟨s, hs, u, hu, s0, u0, h⟩ := exists_two_sections_no_common_zero hS nz
  have : CharP Y.F p := charP_of_injective_algebraMap (algebraMap k Y.F).injective p
  filter_upwards [eventually_ge_atTop 1] with z hz
  have q3 : 3 ≤ p ^ z := (show 3 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  have fr : ∀ y ∈ span k S, y ^ p ^ z ∈ span k ((· ^ p ^ z) '' S) := fun y hy => span_induction (fun y hy => subset_span ⟨y, hy, rfl⟩) (by rw [zero_pow (by omega)]; exact zero_mem _)
    (fun _ _ _ _ a b => by rw [add_pow_char_pow]; exact add_mem a b) (fun c _ _ a => by rw [smul_pow]; exact smul_mem _ _ a) hy
  have e1 : p ^ (a + z) • K = p ^ z • p ^ a • K := by rw [smul_smul, ← pow_add, add_comm]
  have e2 : p ^ (a + z + 1) • K = ((m + 1 + 1) * p ^ z) • p ^ a • K + p ^ z • p ^ a • K := by
    rw [← add_smul, smul_smul, pow_succ, pow_add, ← Nat.succ_mul, show (m + 1 + 1).succ = p by omega]; congr 1; ring
  have P := LS_add_le_mul_of_pencil G (D := ((m + 1 + 1) * p ^ z) • p ^ a • K) (B := p ^ z • p ^ a • K) (pow_ne_zero _ s0) (pow_ne_zero _ u0) (fr s hs) (fr u hu)
    (fun V => by rw [ord_pow, ord_pow, ← mul_min_of_nonneg _ _ (Nat.cast_nonneg _), h, Finsupp.smul_apply (b := p ^ z), nsmul_eq_mul, mul_neg])
    (by rw [deg_nsmul_divisor₂]; exact mul_nonneg (Nat.cast_nonneg _) (by omega)) (by
      have : (3 : ℤ) ≤ (m + 1) * (p ^ z : ℕ) := by exact_mod_cast (by nlinarith : 3 ≤ (m + 1) * p ^ z)
      rw [deg_nsmul_divisor₂ (A := p ^ a • K), deg_nsmul_divisor₂ (A := p ^ a • K), Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      nlinarith [show (2 : ℤ) ≤ g by omega])
  replace P := P.trans (mul_le_mul_right (riemannRochSpace_nsmul_le_pow G (by omega) s0 u0 h dA q3 (m + 1)) _)
  rw [← e2, ← e1, pow_eq_span_pow_set, span_mul_span, show m + 1 + 1 = p - 1 by omega] at P
  intro f hf
  rw [← one_smul k f]
  refine span_induction (p := fun y _ => ∀ c : k, c • y ∈ AddSubgroup.closure _) ?_ (fun c => by rw [smul_zero]; exact zero_mem _)
    (fun _ _ _ _ a b c => by rw [smul_add]; exact add_mem (a c) (b c)) (fun r _ _ a c => by rw [smul_smul]; exact a _) (P ((mem_riemannRochSpace _ _).2 hf)) 1
  rintro _ ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩ c
  obtain ⟨b, rfl⟩ := Set.mem_pow.1 hw
  obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < p - 1 by omega)
  refine AddSubgroup.subset_closure ⟨y, hy, fun i => e • (b i).1, fun i => (mem_riemannRochSpace _ _).1 (smul_mem _ _ (b i).2), ?_⟩
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.prod_ofFn, map_pow]
  ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
