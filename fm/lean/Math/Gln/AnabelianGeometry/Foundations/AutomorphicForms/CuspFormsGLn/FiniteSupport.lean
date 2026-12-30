import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.UnipotentCovering
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.UnipotentCommutation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part04
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem le_add_mul_abs_of_successive_le {e : Fin (k + 1) → ℤ} {c : ℤ} (h : ∀ i : Fin k, e i.castSucc ≤ e i.succ + c) (a b : Fin (k + 1)) (q : a ≤ b) :
    e a ≤ e b + k * |c| := by
  have m : Monotone fun i : Fin (k + 1) => e i + ((i : ℕ) : ℤ) * |c| := Fin.monotone_iff_le_succ.2 fun i => by
    have := h i
    have := le_abs_self c
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    linarith
  have h1 : e a + ((a : ℕ) : ℤ) * |c| ≤ e b + ((b : ℕ) : ℤ) * |c| := m q
  have h2 : ((b : ℕ) : ℤ) ≤ k := by exact_mod_cast b.is_le
  have h3 : (0 : ℤ) ≤ (a : ℕ) := Int.natCast_nonneg _
  nlinarith [abs_nonneg c]

theorem finite_degree_vectors_of_gap_bounds (c G d : ℤ) : {e : Fin (k + 1) → ℤ | (∀ i : Fin k, e i.castSucc ≤ e i.succ + c) ∧
    (∀ j, 0 < j → j < k + 1 → ∃ a b : Fin (k + 1), (a : ℕ) < j ∧ j ≤ b ∧ e b - e a ≤ G) ∧ ∑ i, e i = d}.Finite := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = k * |c| + k * |G + 2 * (k * |c|)| := ⟨_, rfl⟩
  refine (Set.finite_Icc (fun _ => -M - |d|) fun _ => M + |d|).subset ?_
  rintro e ⟨h1, h2, h3⟩
  have s1 := le_add_mul_abs_of_successive_le h1
  have s2 := le_add_mul_abs_of_successive_le (e := fun i => -e i) (c := G + 2 * (k * |c|)) fun i => by
    obtain ⟨a, b, p, q, r⟩ := h2 (i + 1) (by omega) (by omega)
    have := s1 a i.castSucc (Nat.lt_succ_iff.1 p)
    have := s1 i.succ b q
    linarith
  have p1 : (0 : ℤ) ≤ k * |c| := by positivity
  have p2 : (0 : ℤ) ≤ k * |G + 2 * (k * |c|)| := by positivity
  have s : ∀ a b, e a ≤ e b + M := fun a b => by
    rcases le_total a b with q | q
    · linarith [s1 a b q]
    · linarith [s2 b a q]
  have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  have := abs_nonneg d
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := Finset.sum_le_sum (s := Finset.univ) fun b _ => s b a
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    by_contra q
    nlinarith [neg_abs_le d, not_le.1 q]
  · have := Finset.sum_le_sum (s := Finset.univ) fun b _ => sub_le_iff_le_add.2 (s a b)
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    by_contra q
    nlinarith [le_abs_self d, not_le.1 q]

theorem divisor_deg_add₁₂ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _

theorem divisor_deg_sub₁₁ (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg := by
  rw [eq_sub_iff_add_eq, ← divisor_deg_add₁₂, sub_add_cancel]

theorem blockTriangular_of_mem_parabolic {j : ℕ} {γ : GL (Fin k) K} (h : γ ∈ MaximalParabolicSubgroup₂ k j K) : γ.val.BlockTriangular fun a => decide (j ≤ a) := by
  induction h using Subgroup.closure_induction with
  | mem x h =>
    intro a b q
    rw [Bool.lt_iff] at q
    exact h a b (by simpa using q.1) (by simpa using q.2)
  | one => exact Matrix.blockTriangular_one
  | mul x y _ _ p q => exact p.mul q
  | inv x _ p =>
    have := x.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular p

theorem blockTriangular_of_mem_iInf_parabolic {γ : GL (Fin k) K} (hγ : γ ∈ ⨅ j, MaximalParabolicSubgroup₂ k j K) : γ.val.BlockTriangular id := fun a b q =>
  blockTriangular_of_mem_parabolic (j := a) (Subgroup.mem_iInf.1 hγ _) (Bool.lt_iff.2 ⟨decide_eq_false (not_le.2 q), decide_eq_true le_rfl⟩)

theorem diag_ne_zero_of_blockTriangular {γ : GL (Fin k) K} (u : γ.val.BlockTriangular id) (i : Fin k) : γ.val i i ≠ 0 := by
  have := γ.det_ne_zero
  rw [Matrix.det_of_upperTriangular u, Finset.prod_ne_zero_iff] at this
  exact this i (Finset.mem_univ _)

theorem exists_deg_zero_divisor_valuation_eq (h1 : ∀ γ, IsDeg (cst γ : Fam ka K 1) 0) {f : K} (h : f ≠ 0) :
    ∃ E : B.HDiv ka K, E.deg = 0 ∧ ∀ V t, B.IsUnif V t → V.1.valuation f = V.1.valuation t ^ E V := by
  have e : (Matrix.of fun _ _ : Fin 1 => f).det = f := by simp
  obtain ⟨E, e1, e2⟩ := h1 (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ : Fin 1 => f) (e.trans_ne h))
  exact ⟨E, e1, fun V t ht => (congrArg V.1.valuation e).symm.trans (e2 V t ht)⟩

theorem blockTriangular_mul_apply_diag {x y : Matrix (Fin k) (Fin k) K} (u : x.BlockTriangular id) (v : y.BlockTriangular id) (i : Fin k) :
    (x * y) i i = x i i * y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ q
    rcases lt_or_gt_of_ne q with r | r
    · rw [show x i j = 0 from u r, zero_mul]
    · rw [show y j i = 0 from v r, mul_zero]
  · simp

theorem exists_triangular_degrees_mul {N : B.HDiv ka K} (h1 : ∀ γ, IsDeg (cst γ : Fam ka K 1) 0) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k))
    (hJ : ∀ h, h ∈ AdelicCongruenceSubgroup k N → IsInPrincipalCongruenceLevel N h) (e : Fin k → ℤ) {g γ h : Fam ka K k} (hγ : γ ∈ cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K)) (hh : h ∈ AdelicCongruenceSubgroup k N)
    (H : ∃ D, Tri g D ∧ ∀ i, (D i).deg = e i) : ∃ D, Tri (γ * g * h) D ∧ ∀ i, (D i).deg = e i := by
  obtain ⟨D, hD, he⟩ := H
  obtain ⟨δ, hδ, rfl⟩ := (mem_constSubgroup_iff _ _).1 hγ
  have u := blockTriangular_of_mem_iInf_parabolic hδ
  choose E e1 e2 using fun i => exists_deg_zero_divisor_valuation_eq h1 (diag_ne_zero_of_blockTriangular u i)
  have ah : IsAdelicFamily h := Set.finite_empty.subset fun V q => absurd (hJ h hh V).1 q
  refine ⟨fun i => E i + D i, ⟨isAdelicFamily_mul (isAdelicFamily_mul (hc δ) hD.1) ah, fun V => ?_⟩, fun i => by rw [divisor_deg_add₁₂, e1, he, zero_add]⟩
  obtain ⟨b, b1, b2, b3⟩ := hD.2 V
  have v : b.val.BlockTriangular id := fun i j => b2 i j
  have w : (δ * b).val.BlockTriangular id := by rw [Units.val_mul]; exact u.mul v
  refine ⟨δ * b, by simpa [cst, mul_assoc] using mul_mem b1 (hJ h hh V).1, fun i j q => w q, fun i t ht => ?_⟩
  rw [Units.val_mul, blockTriangular_mul_apply_diag u v, map_mul, b3 i t ht, e2 i V t ht, ← zpow_add₀ (B.Voc_unif_ne_zero V ht), Finsupp.add_apply]

theorem finite_support_implication_holds : FSupOf := by
  intro g0 t0 t2 t3 t4 f1 c0 ka K Om _ _ _ _ gen K0 om ψ k hF N d
  rcases k with _ | k
  · have : Subsingleton (Cls N 0) := by unfold Cls; infer_instance
    exact Set.toFinite _
  by_cases hN : 0 ≤ N
  swap
  · exact Set.finite_empty.subset fun c ⟨_, _, φ, h, _⟩ => hN h.1
  obtain ⟨ga, gc, gN⟩ := g0 ka K Om gen K0 om ψ (k + 1) hF
  have hJ := (gN N hN).1
  have tr := @exists_triangular_degrees_mul ka K _ _ _ (k + 1) N (fun γ => ((g0 ka K Om gen K0 om ψ 1 hF).2.1 γ).2) (fun γ => (gc γ).1) fun h => (hJ h).1
  obtain ⟨c, hc⟩ := t2 ka K Om gen K0 om ψ k hF
  choose t ht using hF.2.2.2.2.1.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun q => B.Voc_unif_ne_zero V (ht V) (by simp [q])
  let m : DoubleCosetMass.DoubleCosetQuotient₃ (cG ka (⨅ j, MaximalParabolicSubgroup₂ (k + 1) j K)) (AdelicCongruenceSubgroup (k + 1) N) → Cls N (k + 1) := Quot.map id (by
    rintro a b ⟨γ, p, h, q, rfl⟩
    obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 p
    exact ⟨γ, h, (hJ h).1 q, rfl⟩)
  refine (((finite_degree_vectors_of_gap_bounds c (2 * gen - 2 + N.deg) d).biUnion fun e _ => t3 ka K Om gen K0 om ψ (k + 1) hF N e hN).image m).subset ?_
  rintro x ⟨x1, x2, φ, x3, x4⟩
  obtain ⟨γ, D, hD, hR⟩ := hc _ x1
  refine ⟨Quot.mk _ (cst γ * x.out), Set.mem_biUnion (x := fun i => (D i).deg) ⟨hR, fun j p q => ?_, ?_⟩ ?_, ?_⟩
  · by_contra! r
    rw [← x3.2.1 _ x1 γ] at x4
    generalize cst γ * x.out = g at *
    obtain ⟨c1, c2⟩ := c0 ka K Om gen K0 om ψ (k + 1) hF N φ
    obtain ⟨au, z⟩ := c1.1 x3
    have sm := ((c2 j).2 g 0 ⟨hN, fun g a γ _ => au.2 g a γ trivial⟩ hD.1 fun _ => zero_mem _).1
    refine x4 (((f1 ka K Om gen K0 om ψ 0 hF _ _ sm).2.2.1 _ fun u hu => ?_).symm.trans (z j p q g hD.1))
    obtain ⟨y, hy⟩ := (t4 ka K Om gen K0 om ψ (k + 1) hF g g D D N j hD hD).1 (fun a b p q => by
      rw [divisor_deg_sub₁₁, divisor_deg_sub₁₁]; linarith [r a b p q]) hN u hu
    have e : uj j u * g = uj j (cV y) * g * (g⁻¹ * uj j (u - cV y) * g) := by
      conv_lhs => rw [← add_sub_cancel (cV y) u, uj_add₂]
      group
    rw [e]
    exact au.2 g hD.1 (gl (Matrix.of fun a b => if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then y (a, b) else 0)) trivial _ hy
  · have a1 := ((t0 ka K Om gen K0 om ψ (k + 1) hF _ hD.1).2 D pi ht).2 hD
    have a2 := isDeg_mul_add₂ (gc γ).2 x2
    simpa [hd, Nat.lt_succ_iff, Fin.is_le] using (ga _ _ hD.1 hD.1).2.1.unique a1 a2
  · let L : DoubleCosetMass.DoubleCosetQuotient₃ (cG ka (⨅ j, MaximalParabolicSubgroup₂ (k + 1) j K)) (AdelicCongruenceSubgroup (k + 1) N) → Prop :=
      Quot.lift (fun g => ∃ D', Tri g D' ∧ ∀ i, (D' i).deg = (D i).deg) (by
        rintro a b ⟨γ, p, h, q, rfl⟩
        refine propext ⟨tr _ p q, fun H => ?_⟩
        simpa [mul_assoc] using tr _ (inv_mem p) (inv_mem q) H)
    have : L (Quot.mk _ (cst γ * x.out)) := ⟨D, hD, fun _ => rfl⟩
    rw [← Quot.out_eq (Quot.mk _ (cst γ * x.out))] at this
    exact this
  · exact (Quot.sound ⟨γ, 1, (hJ 1).1 (one_mem _), (mul_one _).symm⟩).symm.trans (Quot.out_eq x)
end PadicSections.G.FunctionFieldLanglands.B2
