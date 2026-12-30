import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg

theorem cyc {W H : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [Group H] (π : H → W → W) (F : W → W)
    (𝔅 : Set (H →₀ ℂ)) (κ l : W) (adj : ∀ y a b, ⟪a, π y b⟫_ℂ = ⟪π y⁻¹ a, b⟫_ℂ) (mul : ∀ y z, π y (π z κ) = π (y * z) κ) (one : π 1 κ = κ)
    (sa : ∀ a b, ⟪a, F b⟫_ℂ = ⟪F a, b⟫_ℂ) (idem : F (F κ) = F κ) (hF : ∀ w, F w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • π y w) = 0)
    (hl : ∀ y, ⟪l, π y κ⟫_ℂ = 0) : ⟪l, F κ⟫_ℂ = 0 := by
  set N := (Submodule.span ℂ (Set.range fun y => π y κ))ᗮ with hN
  have mem : ∀ n, n ∈ N ↔ ∀ y, ⟪n, π y κ⟫_ℂ = 0 := fun n => by
    rw [hN, Submodule.mem_orthogonal']
    refine ⟨fun h y => h _ (Submodule.subset_span ⟨y, rfl⟩), fun h u hu => ?_⟩
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul c x _ hx => simp [inner_smul_right, hx]
  have inv : ∀ y, ∀ n ∈ N, π y n ∈ N := fun y n hn => (mem _).2 fun z => by
    have := adj y⁻¹ n (π z κ)
    rw [inv_inv, mul] at this
    rw [← this]; exact (mem n).1 hn _
  obtain ⟨b, hb, a, ha, hab⟩ := N.exists_add_mem_mem_orthogonal (F κ)
  have nb : ∀ n ∈ N, ⟪n, F κ⟫_ℂ = ⟪n, b⟫_ℂ := fun n hn => by rw [hab, inner_add_right, ha n hn, add_zero]
  have Fb : F b = b := (hF b).2 fun B hB => by
    have h0 := (hF _).1 idem B hB
    have h1 : (B.sum fun y c => c • π y b) ∈ N := N.sum_mem fun y _ => N.smul_mem _ (inv y b hb)
    have h2 : ∀ n ∈ N, ⟪n, B.sum fun y c => c • π y b⟫_ℂ = ⟪n, B.sum fun y c => c • π y (F κ)⟫_ℂ := fun n hn => by
      simp only [Finsupp.sum, inner_sum, inner_smul_right, adj, nb _ (inv _ n hn)]
    rw [← inner_self_eq_zero (𝕜 := ℂ), h2 _ h1, h0, inner_zero_right]
  have b0 : b = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← nb b hb, sa, Fb, ← one]; exact (mem b).1 hb 1
  rw [nb l ((mem l).2 hl), b0, inner_zero_right]

section
variable {V H X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [MeasurableSpace X] {μ : Measure X}

theorem inner_lp (T : V →L[ℂ] V) (a b : Lp V 2 μ) : ⟪a, T.compLp b⟫_ℂ = ∫ x, ⟪a x, T (b x)⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((T.coeFn_compLp b).mono fun x hx => by simp only [hx])

theorem adj_lp (T : V →L[ℂ] V) (a b : Lp V 2 μ) : ⟪a, T.compLp b⟫_ℂ = ⟪(star T).compLp a, b⟫_ℂ := by
  rw [inner_lp, L2.inner_def]
  exact integral_congr_ae (((star T).coeFn_compLp a).mono fun x hx => by
    dsimp only; rw [hx, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left])

theorem mul_lp (S T : V →L[ℂ] V) (a : Lp V 2 μ) : S.compLp (T.compLp a) = (S * T).compLp a := by
  ext1
  filter_upwards [S.coeFn_compLp (T.compLp a), T.coeFn_compLp a, (S * T).coeFn_compLp a] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem one_lp (a : Lp V 2 μ) : (1 : V →L[ℂ] V).compLp a = a := by
  ext1; exact (1 : V →L[ℂ] V).coeFn_compLp a

theorem sum_lp (ρ : H → V →L[ℂ] V) (B : H →₀ ℂ) (a : Lp V 2 μ) :
    (B.sum fun y c => c • (ρ y).compLp a) = (B.sum fun y c => c • ρ y).compLp a := by
  unfold Finsupp.sum
  induction B.support using Finset.cons_induction with
  | empty => ext1; exact (Lp.coeFn_zero ..).trans (Filter.EventuallyEq.symm ((0 : V →L[ℂ] V).coeFn_compLp a))
  | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, ih, ContinuousLinearMap.add_compLp, ContinuousLinearMap.smul_compLp]

theorem eq_lp [IsFiniteMeasure μ] (S T : V →L[ℂ] V) (a : Lp V 2 μ) :
    S.compLp a = T.compLp a ↔ ∀ s, MeasurableSet s → S (∫ x in s, a x ∂μ) = T (∫ x in s, a x ∂μ) := by
  have ia : Integrable a μ := (Lp.memLp a).integrable (by norm_num)
  simp only [← ContinuousLinearMap.integral_comp_comm _ ia.integrableOn]
  refine ⟨fun h s _ => integral_congr_ae (ae_restrict_of_ae ?_), fun h => Lp.ext ?_⟩
  · filter_upwards [S.coeFn_compLp a, T.coeFn_compLp a] with x h1 h2
    rw [← h1, ← h2, h]
  · filter_upwards [S.coeFn_compLp a, T.coeFn_compLp a, Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (S.integrable_comp ia) (T.integrable_comp ia) fun s hs _ => h s hs] with x h1 h2 h3
    rw [h1, h2, h3]

theorem fix_lp [IsFiniteMeasure μ] (ρ : H → V →L[ℂ] V) (E : V →L[ℂ] V) (𝔅 : Set (H →₀ ℂ))
    (hE : ∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ y w) = 0) (a : Lp V 2 μ) :
    E.compLp a = a ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • (ρ y).compLp a) = 0 := by
  have z : (0 : Lp V 2 μ) = (0 : V →L[ℂ] V).compLp a := by simpa using sum_lp ρ 0 a
  have e : ∀ (B : H →₀ ℂ) w, (B.sum fun y c => c • ρ y) w = B.sum fun y c => c • ρ y w := fun B w => by
    simp [Finsupp.sum]
  conv_lhs => rhs; rw [← one_lp a]
  simp only [sum_lp, z, eq_lp, e, one_apply_eq_self, hE, zero_apply]
  exact ⟨fun h B hB s hs => h s hs B hB, fun h s hs B hB => h B hB s hs⟩

theorem inner_toLp (T : V →L[ℂ] V) {k l : X → V} (hk : MemLp k 2 μ) (hl : MemLp l 2 μ) :
    ⟪hl.toLp l, T.compLp (hk.toLp k)⟫_ℂ = ∫ x, ⟪l x, T (k x)⟫_ℂ ∂μ := by
  rw [inner_lp]
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp, hl.coeFn_toLp] with x h1 h2
  rw [h1, h2]
end

theorem cyclic_subspace_projection : CyclicSubspaceProjection := by
  intro V V' H X X' _ _ _ _ _ _ _ _ _ _ _ μ μ' _ _ ρ ρ' k l k' l' C 𝔅 E E' hρ mk ml mk' ml' hC hC' pE pE' hE hE' hy
  have hk : MemLp k 2 μ := .of_bound mk C (.of_forall fun x => (hC x).1)
  have hl : MemLp l 2 μ := .of_bound ml C (.of_forall fun x => (hC x).2)
  have hk' : MemLp k' 2 μ' := .of_bound mk' C (.of_forall fun x => (hC' x).1)
  have hl' : MemLp l' 2 μ' := .of_bound ml' C (.of_forall fun x => (hC' x).2)
  have := cyc (W := WithLp 2 (Lp V 2 μ × Lp V' 2 μ')) (fun y w => .toLp 2 ((ρ y).compLp w.fst, (ρ' y).compLp w.snd))
    (fun w => .toLp 2 (E.compLp w.fst, E'.compLp w.snd)) 𝔅 (.toLp 2 (hk.toLp k, hk'.toLp k')) (.toLp 2 (hl.toLp l, -hl'.toLp l'))
    (fun y a b => by simp [WithLp.prod_inner_apply, adj_lp, hρ]) (fun y z => by simp [mul_lp]) (by simp [one_lp])
    (fun a b => by simp [WithLp.prod_inner_apply, adj_lp, pE.isSelfAdjoint.star_eq, pE'.isSelfAdjoint.star_eq])
    (by simp [mul_lp, pE.isIdempotentElem.eq, pE'.isIdempotentElem.eq]) (fun w => ?_)
    (fun y => by simp [WithLp.prod_inner_apply, inner_toLp, hy])
  · simpa [WithLp.prod_inner_apply, inner_toLp, sub_eq_zero, ← sub_eq_add_neg] using this
  · have h1 := fix_lp ρ E 𝔅 hE w.fst
    have h2 := fix_lp ρ' E' 𝔅 hE' w.snd
    simp only [Finsupp.sum] at h1 h2
    simp [WithLp.ext_iff, Prod.ext_iff, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, forall_and, h1, h2]

end GeneralLinearForms.JacquetLanglandsSteinberg
