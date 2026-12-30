import Gln.Functoriality.TensorProducts.RankInduction.PaddingClasses
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.T
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (L : LF C)
theorem normalisingProduct_zero_left (M' : Multiset (PP C)) (s : ℂ) : L.aa 0 M' s = 1 := by simp [LF.aa]
theorem aa_add_left (M₁ M₂ M' : Multiset (PP C)) (s : ℂ) : L.aa (M₁ + M₂) M' s = L.aa M₁ M' s * L.aa M₂ M' s := by
  simp [LF.aa, Multiset.map_add, Multiset.prod_add]
theorem aa_add_right (M M'₁ M'₂ : Multiset (PP C)) (s : ℂ) : L.aa M (M'₁ + M'₂) s = L.aa M M'₁ s * L.aa M M'₂ s := by
  simp [LF.aa, Multiset.map_add, Multiset.prod_add, Multiset.prod_map_mul]
theorem aa_zero_right (M : Multiset (PP C)) (s : ℂ) : L.aa M 0 s = 1 := by simp [LF.aa]
theorem bb_add_left (M₁ M₂ M' : Multiset (PP C)) (s : ℂ) : L.bb (M₁ + M₂) M' s = L.bb M₁ M' s * L.bb M₂ M' s := by
  simp only [LF.bb, Multiset.map_add, aa_add_left]
theorem bb_add_right (M M'₁ M'₂ : Multiset (PP C)) (s : ℂ) : L.bb M (M'₁ + M'₂) s = L.bb M M'₁ s * L.bb M M'₂ s := by
  simp only [LF.bb, Multiset.map_add, aa_add_right]
theorem dualNormalisingProduct_zero_left (M' : Multiset (PP C)) (s : ℂ) : L.bb 0 M' s = 1 := by simp [LF.bb, normalisingProduct_zero_left]
theorem bb_zero_right₃ (M : Multiset (PP C)) (s : ℂ) : L.bb M 0 s = 1 := by simp [LF.bb, aa_zero_right]
theorem inner_diff (p : PP C) (M' : Multiset (PP C)) :
    Differentiable ℂ fun s => (M'.map fun q => L.iL (p.1 + q.1) (s + p.2 + q.2)).prod := by
  induction M' using Multiset.induction_on with
  | empty => simp
  | cons q M' ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((L.ent _).comp (by fun_prop)).mul ih
theorem normalisingProduct_differentiable (M M' : Multiset (PP C)) : Differentiable ℂ (L.aa M M') := by
  induction M using Multiset.induction_on with
  | empty => rw [show L.aa 0 M' = fun _ => 1 from funext (normalisingProduct_zero_left L M')]; exact differentiable_const _
  | cons p M ih =>
    have e : L.aa (p ::ₘ M) M' = fun s => (M'.map fun q => L.iL (p.1 + q.1) (s + p.2 + q.2)).prod * L.aa M M' s :=
      funext fun s => by simp [LF.aa]
    rw [e]; exact (inner_diff L p M').mul ih
theorem dualNormalisingProduct_differentiable (M M' : Multiset (PP C)) : Differentiable ℂ (L.bb M M') := by
  unfold LF.bb; exact (normalisingProduct_differentiable L _ _).comp (by fun_prop)
theorem normalisingProduct_ne_zero (M M' : Multiset (PP C)) (s : ℂ) (h : ∀ p ∈ M, ∀ q ∈ M', L.iL (p.1 + q.1) (s + p.2 + q.2) ≠ 0) :
    L.aa M M' s ≠ 0 := by
  unfold LF.aa
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 h0
  refine Multiset.prod_ne_zero (fun h1 => ?_) e
  obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 h1
  exact h p hp q hq e'
theorem exists_aa_ne_zero (M M' : Multiset (PP C)) : ∃ z, L.aa M M' z ≠ 0 := by
  refine ⟨((1 + (M.map fun p => |p.2.re|).sum + (M'.map fun q => |q.2.re|).sum : ℝ) : ℂ), normalisingProduct_ne_zero L M M' _ fun p hp q hq => L.nz _ _ ?_⟩
  have h1 : |p.2.re| ≤ (M.map fun p => |p.2.re|).sum :=
    Multiset.single_le_sum (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ hp)
  have h2 : |q.2.re| ≤ (M'.map fun q => |q.2.re|).sum :=
    Multiset.single_le_sum (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ hq)
  have h3 := neg_abs_le p.2.re
  have h4 := neg_abs_le q.2.re
  simp only [Complex.add_re, Complex.ofReal_re]; linarith
theorem exists_bb_ne_zero (M M' : Multiset (PP C)) : ∃ z, L.bb M M' z ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_aa_ne_zero L (M.map L.du) (M'.map L.du)
  exact ⟨1 - z, by simpa [LF.bb] using hz⟩
theorem ord_fin {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) (s₀ : ℂ) : analyticOrderAt f s₀ ≠ ⊤ := by
  intro htop
  have ev := analyticOrderAt_eq_top.1 htop
  have ha : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
  exact hz (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s₀) ev (mem_univ z))
theorem ord_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (s₀ : ℂ) :
    analyticOrderAt (fun s => f s * g s) s₀ = analyticOrderAt f s₀ + analyticOrderAt g s₀ :=
  analyticOrderAt_mul (hf.analyticAt s₀) (hg.analyticAt s₀)
theorem ord_one (s₀ : ℂ) : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) s₀ = 0 := analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
theorem analyticOrderAt_aa_add_left (M₁ M₂ M' : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.aa (M₁ + M₂) M') s = analyticOrderAt (L.aa M₁ M') s + analyticOrderAt (L.aa M₂ M') s := by
  rw [← ord_mul (normalisingProduct_differentiable L _ _) (normalisingProduct_differentiable L _ _)]; congr 1; funext z; exact aa_add_left L _ _ _ z
theorem analyticOrderAt_normalisingProduct_add_right (M M'₁ M'₂ : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.aa M (M'₁ + M'₂)) s = analyticOrderAt (L.aa M M'₁) s + analyticOrderAt (L.aa M M'₂) s := by
  rw [← ord_mul (normalisingProduct_differentiable L _ _) (normalisingProduct_differentiable L _ _)]; congr 1; funext z; exact aa_add_right L _ _ _ z
theorem analyticOrderAt_bb_add_left (M₁ M₂ M' : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.bb (M₁ + M₂) M') s = analyticOrderAt (L.bb M₁ M') s + analyticOrderAt (L.bb M₂ M') s := by
  rw [← ord_mul (dualNormalisingProduct_differentiable L _ _) (dualNormalisingProduct_differentiable L _ _)]; congr 1; funext z; exact bb_add_left L _ _ _ z
theorem analyticOrderAt_dualNormalisingProduct_add_right (M M'₁ M'₂ : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.bb M (M'₁ + M'₂)) s = analyticOrderAt (L.bb M M'₁) s + analyticOrderAt (L.bb M M'₂) s := by
  rw [← ord_mul (dualNormalisingProduct_differentiable L _ _) (dualNormalisingProduct_differentiable L _ _)]; congr 1; funext z; exact bb_add_right L _ _ _ z
theorem analyticOrderAt_normalisingProduct_sum_left (Ms : List (Multiset (PP C))) (N : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.aa Ms.sum N) s = (Ms.map fun M => analyticOrderAt (L.aa M N) s).sum := by
  induction Ms with
  | nil =>
    simp only [List.sum_nil, List.map_nil]
    rw [show L.aa 0 N = fun _ => 1 from funext (normalisingProduct_zero_left L N)]; exact ord_one s
  | cons M Ms ih => rw [List.sum_cons, analyticOrderAt_aa_add_left, ih, List.map_cons, List.sum_cons]
theorem analyticOrderAt_normalisingProduct_sum_right (M : Multiset (PP C)) (Ns : List (Multiset (PP C))) (s : ℂ) :
    analyticOrderAt (L.aa M Ns.sum) s = (Ns.map fun N => analyticOrderAt (L.aa M N) s).sum := by
  induction Ns with
  | nil =>
    simp only [List.sum_nil, List.map_nil]
    rw [show L.aa M 0 = fun _ => 1 from funext (aa_zero_right L M)]; exact ord_one s
  | cons N Ns ih => rw [List.sum_cons, analyticOrderAt_normalisingProduct_add_right, ih, List.map_cons, List.sum_cons]
theorem analyticOrderAt_dualNormalisingProduct_sum_left (Ms : List (Multiset (PP C))) (N : Multiset (PP C)) (s : ℂ) :
    analyticOrderAt (L.bb Ms.sum N) s = (Ms.map fun M => analyticOrderAt (L.bb M N) s).sum := by
  induction Ms with
  | nil =>
    simp only [List.sum_nil, List.map_nil]
    rw [show L.bb 0 N = fun _ => 1 from funext (dualNormalisingProduct_zero_left L N)]; exact ord_one s
  | cons M Ms ih => rw [List.sum_cons, analyticOrderAt_bb_add_left, ih, List.map_cons, List.sum_cons]
theorem analyticOrderAt_dualNormalisingProduct_sum_right (M : Multiset (PP C)) (Ns : List (Multiset (PP C))) (s : ℂ) :
    analyticOrderAt (L.bb M Ns.sum) s = (Ns.map fun N => analyticOrderAt (L.bb M N) s).sum := by
  induction Ns with
  | nil =>
    simp only [List.sum_nil, List.map_nil]
    rw [show L.bb M 0 = fun _ => 1 from funext (bb_zero_right₃ L M)]; exact ord_one s
  | cons N Ns ih => rw [List.sum_cons, analyticOrderAt_dualNormalisingProduct_add_right, ih, List.map_cons, List.sum_cons]
variable {L} (S : BlockSystem L)
def blockLayers (A : List S.β) : List (PP C) := A.flatMap S.lay
def dl (A : List S.β) : List S.β := A.reverse.map S.du
theorem coe_layers (A : List S.β) : ((blockLayers S A : List (PP C)) : Multiset (PP C)) = (A.map fun X => ((S.lay X : List (PP C)) : Multiset (PP C))).sum := by
  induction A with
  | nil => rfl
  | cons X A ih => rw [blockLayers, List.flatMap_cons, ← Multiset.coe_add, List.map_cons, List.sum_cons, ← ih]; rfl
theorem layers_dl (A : List S.β) : blockLayers S (dl S A) = (blockLayers S A).reverse.map L.du := by
  induction A with
  | nil => rfl
  | cons X A ih =>
    simp only [dl, blockLayers, List.reverse_cons, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, S.layers_dual, List.reverse_append, List.map_append] at ih ⊢
    rw [ih]
theorem dual_dual_parameter (p : PP C) : L.du (L.du p) = p := by simp [LF.du, L.ng_involutive]
theorem dualList_dualList (A : List S.β) : dl S (dl S A) = A := by
  simp [dl, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, S.dualDual₂]
theorem reverse_map_layers_dl (A : List S.β) : (blockLayers S (dl S A)).reverse.map L.du = blockLayers S A := by
  simp [layers_dl, List.map_reverse, List.map_map, Function.comp_def, dual_dual_parameter]
theorem length_layers_dualList (A : List S.β) : (blockLayers S (dl S A)).length = (blockLayers S A).length := by rw [layers_dl]; simp
theorem total_dualList (A B : List S.β) (s : ℂ) :
    S.tot (dl S A) (dl S B) s = (A.map fun X => (B.map fun Y => S.po (S.du X) (S.du Y) s).sum).sum := by
  simp [BlockSystem.tot, dl, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
theorem ordId (A B : List S.β) (q : ℕ → PP C) (d : ℕ) (s : ℂ) (hq : ∀ j, ∀ p ∈ blockLayers S A, (s + p.2 + (q j).2).im ≠ 0) :
    (S.tot (dl S A) (dl S B) (1 - s) : ℕ∞) + analyticOrderAt (L.aa (blockLayers S A) (paddingCharacters q d + blockLayers S B)) s =
      S.tot A B s + analyticOrderAt (L.bb (blockLayers S A) (paddingCharacters q d + blockLayers S B)) s := by
  have pa : analyticOrderAt (L.aa (blockLayers S A) (paddingCharacters q d)) s = 0 := by
    refine analyticOrderAt_eq_zero.2 (Or.inr (normalisingProduct_ne_zero L _ _ _ fun p hp q' hq' => L.nzi _ _ ?_))
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hq')
    have := hq j p (Multiset.mem_coe.1 hp)
    simpa [add_assoc] using this
  have pb : analyticOrderAt (L.bb (blockLayers S A) (paddingCharacters q d)) s = 0 := by
    refine analyticOrderAt_eq_zero.2 (Or.inr ?_)
    unfold LF.bb
    refine normalisingProduct_ne_zero L _ _ _ fun p hp q' hq' => L.nzi _ _ ?_
    obtain ⟨p0, hp0, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨q0, hq0, rfl⟩ := Multiset.mem_map.1 hq'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hq0)
    have := hq j p0 (Multiset.mem_coe.1 hp0)
    simp only [LF.du, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im] at this ⊢
    intro h; apply this; linarith
  rw [analyticOrderAt_normalisingProduct_add_right, analyticOrderAt_dualNormalisingProduct_add_right, pa, pb, zero_add, zero_add, coe_layers, coe_layers, analyticOrderAt_normalisingProduct_sum_left, analyticOrderAt_dualNormalisingProduct_sum_left, total_dualList]
  simp only [List.map_map, Function.comp_def, analyticOrderAt_normalisingProduct_sum_right, analyticOrderAt_dualNormalisingProduct_sum_right]
  unfold BlockSystem.tot
  push_cast [Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [← List.sum_map_add, ← List.sum_map_add]
  congr 1; refine List.map_congr_left fun X _ => ?_
  rw [← List.sum_map_add, ← List.sum_map_add]
  congr 1; refine List.map_congr_left fun Y _ => ?_
  exact S.p2 X Y s
end FontaineMazurTheory.Z.T
