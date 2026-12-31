import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermHecke
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N : B.HDiv ka K}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {I : Type} [Fintype I]

theorem au_top_hk_of_level_zero {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) {V : P ka K} (hV : N V = 0) (j : ℤ) : IsLeftRightInvariantOfLevel ⊤ N (ConstantExtensionBaseChange.hk V j φ) :=
  au_top_weighted_coset_sum h hV fun y h hh => ⟨by simpa using fj_biinvariant (c := y) hh (one_mem _), by simpa using fj_biinvariant (c := y) (one_mem _) hh⟩

theorem automorphic_sum_smul (hN : 0 ≤ N) (la : I → Om) {f : I → Fam ka K k → Om} (h : ∀ i, IsLeftRightInvariantOfLevel ⊤ N (f i)) : IsLeftRightInvariantOfLevel ⊤ N (∑ i, la i • f i) :=
  ⟨hN, fun g a γ b x c => by simp only [Finset.sum_apply, Pi.smul_apply, (h _).2 g a γ b x c]⟩

theorem isC0_sum_smul_heckeOperator (hZ : Lo.ZMu) (hQ : OrbitSumCombinatorics.SubspaceSumOverFiniteField) (hG : G1) (hB : B0) (hC : C0) (h1 : F1) (hP : ConstantTermHeckeFormula) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (la : I → Om) (V : I → P ka K) (j : I → ℤ) {n : ℤ} (hn : 0 < n) (ha : ∀ i, N (V i) = 0 ∧ (V i).deg * j i = n)
    (H : ∀ r, 0 < r → r < k → ∀ φ : Fam ka K r → Om, IsLeftRightInvariantOfLevel ⊤ N φ → ∀ g, IsAdelicFamily g → ∑ i, la i * ConstantExtensionBaseChange.hk (V i) (j i) φ g = 0)
    {φ : Fam ka K k → Om} (hφ : IsLeftRightInvariantOfLevel ⊤ N φ) : IsCuspFormWithoutCentralCharacter N (∑ i, la i • ConstantExtensionBaseChange.hk (V i) (j i) φ) := by
  have u1 := fun i => au_top_hk_of_level_zero hφ (ha i).1 (j i)
  have u2 := automorphic_sum_smul hφ.1 la u1
  have c := hC ka K Om gen K0 om ψ k F N (∑ i, la i • ConstantExtensionBaseChange.hk (V i) (j i) φ)
  refine c.1.2 ⟨u2, fun a a0 ak g hg => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ak.le
  have hb := hB ka K Om gen K0 om ψ a F b
  obtain ⟨u, x, y, h, hu, hx, hy, hh, rfl⟩ := (hb 1 1 1 1).2.2.2.2 g hg
  have hg := ad_mul ((hb x 1 y 1).2.1.2 ⟨hx, hy⟩) (ad_K (KN_zero_iff_forall_mem_Kx.1 hh))
  rw [mul_assoc, ((c.2 a).2 _ u ⟨u2.1, fun g x γ _ => u2.2 g x γ trivial⟩ hg hu).2.2, ← one_mul (ct _ _ _),
    ← sum_ct_eq_of_linear_relation hC h1 F Finset.univ la _ 1 _ u1 u2 (fun g _ => by simp) a hg]
  cases isEmpty_or_nonempty I with
  | inl _ => simp
  | inr i₀ =>
  obtain ⟨i₀⟩ := i₀
  obtain ⟨t, ht⟩ := F.2.2.2.2.1.2.2.1 (V i₀)
  have p := hP ka K Om gen K0 om ψ a F b N φ _ t 0 x y h hφ (ha i₀).1 ht hx hy hh
  have e1 := H a a0 ak _ p.1 x hx
  have e2 := H b (by omega) (by omega) _ p.2.1 y hy
  lift n to ℕ using hn.le
  rw [← add_zero 0, ← mul_zero ((Nat.card ka : Om) ^ (b * n))]
  nth_rewrite 1 [← e1]
  rw [mul_zero, ← e2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h2, h3⟩ := ha i
  have h4 : 0 < j i := by
    by_contra e
    exact (h3 ▸ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (not_lt.1 e) : (n : ℤ) ≤ 0).not_gt hn
  generalize j i = m at *
  lift m to ℕ using h4.le
  rw [constantTerm_hecke_eq_add hZ hQ hG hB hC h1 hP F hφ h2 hx hy hh (by omega), mul_assoc b, show (V i).deg * m = n by exact_mod_cast h3]
  ring

theorem heckeConstantTermRelation_of_premises : Lo.ZMu → OrbitSumCombinatorics.SubspaceSumOverFiniteField → B2.G1 → B2.B0 → B2.C0 → B2.F1 → B2.ConstantTermHeckeFormula → ConstantExtensionBaseChange.TwoPlaceOperatorRelation → ConstantExtensionBaseChange.LegRelationFirstReduction := by
  intro hZ hQ hG hB hC h1 hP _ ka K Om _ _ _ _ gen K0 om ψ k F sq N hs hN H
  choose M A h2 h3 using fun r : Set.Ioo 0 k => H r.1 r.2.1 r.2.2
  refine rl_of_fintype_index (Σ r, Fin (M r)) (fun x => A x.1 x.2) (fun x => ?_) fun I _ la a n φ hn ha hr hφ => ?_
  · obtain ⟨j, a, b⟩ := h2 x.1 x.2
    have := x.1.2.2
    exact ⟨j, by omega, b⟩
  have hφ : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨hN, fun g a γ _ h b => by
    rw [mul_assoc, (hφ _ (ad_mul a (ad_K fun V => (b V).1))).1, (hφ g a).2 h b]⟩
  have hj : ∀ i, (a i).2 ≠ 0 := fun i e => hn (by simpa [e] using (ha i).2.symm)
  have H : ∀ r, 0 < r → r < k → ∀ φ : Fam ka K r → Om, IsLeftRightInvariantOfLevel ⊤ N φ → ∀ g, IsAdelicFamily g → ∑ i, la i * ConstantExtensionBaseChange.hk (a i).1 (a i).2 φ g = 0 := fun r r0 rk φ hφ g hg => by
    simpa using h3 ⟨r, r0, rk⟩ I la a n φ hn ha (fun i => hr ⟨_, i⟩) (fun g hg => ⟨fun γ => by
      simpa using hφ.2 g hg γ trivial 1 fun V => cong_one _ _, fun h hh => by
      simpa [show cst 1 = (1 : Fam ka K r) from rfl] using hφ.2 g hg 1 trivial h hh⟩) g hg
  rcases hn.lt_or_gt with hn | hn
  swap
  · exact isC0_sum_smul_heckeOperator hZ hQ hG hB hC h1 hP F la _ _ hn ha H hφ
  have := isC0_precomp hC h1 F (isC0_sum_smul_heckeOperator hZ hQ hG hB hC h1 hP F la (fun i => (a i).1) (fun i => -(a i).2) (neg_pos.2 hn)
    (fun i => ⟨(ha i).1, by rw [mul_neg, (ha i).2]⟩) (fun r r0 rk φ hφ g hg => by
      rw [← H r r0 rk _ (au_top_comp_familyBorelInvolution hφ) _ (isAdelicFamily_familyBorelInvolution hg)]
      simp only [← hk_neg_comp_familyBorelInvolution (au_top_comp_familyBorelInvolution hφ) (ha _).1 (hj _) hg, familyBorelInvolution_involutive]) (au_top_comp_familyBorelInvolution hφ))
  have c := fun φ => (hC ka K Om gen K0 om ψ k F N φ).1
  obtain ⟨u1, u2⟩ := (c _).1 this
  have u3 := automorphic_sum_smul hN la fun i => au_top_hk_of_level_zero hφ (ha i).1 (a i).2
  refine (c _).2 ⟨u3, fun j j0 jk g hg => ?_⟩
  have := sum_ct_eq_of_linear_relation hC h1 F {()} 1 _ 1 _ (fun _ => u3) u1 (fun g hg => by
    simp [hk_neg_comp_familyBorelInvolution hφ (ha _).1 (hj _) (isAdelicFamily_familyBorelInvolution hg), familyBorelInvolution_involutive]) j hg
  rw [u2 j j0 jk g hg] at this
  simpa using this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
