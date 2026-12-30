import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.AdditiveFunctionOnPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Main

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

private theorem sub_map_one_mul_of_degree_two {P R : Type} [Group P] [TopologicalSpace P] [Pf P] [AddCommGroup R] {N : Subgroup P} {Φ : P → R} (h : IsDegreeBelow N (1 + 1) Φ) :
    ∀ x ∈ N, ∀ y ∈ N, Φ (x * y) - Φ 1 = (Φ x - Φ 1) + (Φ y - Φ 1) := by
  intro x hx y hy
  have := (measure_product_lemma_seven P R N [] [] Φ h (by simp) (by simp)).2 x hx y hy
  simpa [IteratedDifference₃] using this

section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]

def KernelDegreeFiltration (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) : Subgroup P := (measure_product_lemma_six p P A.N j).2.1.choose

omit [Pf F] in
theorem coe_degreeFiltration (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) : (KernelDegreeFiltration A j : Set P) = DegreeFiltrationSet p A.N j := (measure_product_lemma_six p P A.N j).2.1.choose_spec

omit [Pf F] in
theorem mem_degreeFiltration (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) (f : P) : f ∈ KernelDegreeFiltration A j ↔ f ∈ DegreeFiltrationSet p A.N j := by rw [← coe_degreeFiltration]; rfl

def FunctionWithSymbol (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : P → ZMod (p ^ k) :=
  (hC p g n P F A j k φ).choose

theorem Dg_succ_symbolFunction (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : IsDegreeBelow A.N (j + 1) (FunctionWithSymbol hC A j k φ) :=
  (hC p g n P F A j k φ).choose_spec.1

theorem Sy_symbolFunction (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : A.IsSymbolOf j (FunctionWithSymbol hC A j k φ) φ :=
  (hC p g n P F A j k φ).choose_spec.2

def DegreeLeadingMeasure (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j : ℕ) (f : P) : TestFunctionFunctional p (Fin j → F) := fun k φ => FunctionWithSymbol hC A j k φ f - FunctionWithSymbol hC A j k φ 1

theorem filledCuspLemma2_key (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) (Ψ : P → ZMod (p ^ k))
    (h1 : IsDegreeBelow A.N (j + 1) Ψ) (h2 : A.IsSymbolOf j Ψ φ) (f : P) (hf : f ∈ KernelDegreeFiltration A j) : DegreeLeadingMeasure hC A j f k φ = Ψ f - Ψ 1 := by
  have h3 := (hB p g n P F A j k _ (Dg_sub₂ (Dg_succ_symbolFunction hC A j k φ) h1)).2.1 (fun t => by
    rw [iteratedDifference_sub₇, Sy_symbolFunction hC A j k φ t, h2 t, sub_self]; rfl)
  have h4 := ((mem_degreeFiltration A j f).1 hf).2 k _ h3
  unfold DegreeLeadingMeasure
  linear_combination h4

theorem exists_Fl_degreeFiltration (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (hL : SL) (A : FilledCuspSurfaceGroup p g n P F) : ∃ L : KernelMeasureFiltration A, L.H = KernelDegreeFiltration A ∧ L.pr = DegreeLeadingMeasure hC A := by
  have hF := measure_product_lemma_six
  have hΦ := Dg_succ_symbolFunction hC A
  have hs := Sy_symbolFunction hC A
  have key := filledCuspLemma2_key hB hC A
  have hH := coe_degreeFiltration A
  have mem := mem_degreeFiltration A
  replace hB := hB p g n P F A
  unfold DegreeLeadingMeasure at key ⊢
  generalize FunctionWithSymbol hC A = Φ at *
  generalize KernelDegreeFiltration A = H at *
  have hNn : A.N.Normal := MonoidHom.normal_ker _
  have one : ∀ k φ q, Φ 1 k φ (q * A.c 1 * q⁻¹) - Φ 1 k φ 1 = φ fun _ => A.φ q := fun k φ q => by
    have := hs 1 k φ fun _ => q
    simpa [IteratedDifference₃, Function.comp_def] using this
  refine ⟨{ H := H, pr := fun j f k φ => Φ j k φ f - Φ j k φ 1, one := ?_, zero := ?_, anti := ?_, cl := ?_, no := ?_
            comm := ?_, sep := ?_, lc := ?_, mul := ?_, ms := ?_, ker := ?_, en := ?_, pt := ?_, lie := ?_ }, rfl, rfl⟩
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    have := hΨ.2 [f] rfl (by simpa using h) 1 A.N.one_mem
    change Ψ (1 * f) - Ψ 1 = 0 at this
    rwa [one_mul, sub_eq_zero] at this
  · ext f
    rw [mem]
    refine ⟨fun h => h.1, fun h => ⟨h, fun k Ψ hΨ => ?_⟩⟩
    exact (hΨ.2 [] rfl (by simp) f h).trans (hΨ.2 [] rfl (by simp) 1 A.N.one_mem).symm
  · intro j f hf
    exact (mem j f).2 ((hF p P A.N j).2.2.1 ((mem _ f).1 hf))
  · intro j
    rw [hH]
    have : DegreeFiltrationSet p A.N j = {f | A.φ f = 1} ∩ ⋂ k, ⋂ Ψ : P → ZMod (p ^ k), ⋂ _ : IsDegreeBelow A.N j Ψ, {f | Ψ f = Ψ 1} := by
      ext f
      simp only [DegreeFiltrationSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    refine (isClosed_eq A.φ.continuous_toFun continuous_const).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun Ψ => isClosed_iInter fun h => h.1.isClosed_fiber _
  · intro j
    refine ⟨fun f hf g => (mem j _).2 ?_⟩
    refine (hF p P A.N j).2.2.2.2 (MulAut.conj g).toMonoidHom ?_ (fun f hf => hNn.conj_mem f hf g) f ((mem j f).1 hf)
    change Continuous fun f => g * f * g⁻¹
    fun_prop
  · intro j g hg f hf
    exact (mem _ _).2 ((hF p P A.N j).2.2.2.1 g hg f ((mem j f).1 hf))
  · intro f hf
    by_contra h
    obtain ⟨j, Ψ, h1, h2⟩ := measure_product_lemma_two p P A.T.pro f h
    exact h2 (((mem j f).1 (hf j)).2 1 Ψ ⟨h1.1, fun l hl _ g _ => h1.2 l hl (fun _ _ => trivial) g trivial⟩)
  · intro j k φ
    exact (hΦ j k φ).1.comp fun a => a - Φ j k φ 1
  · intro j k φ f hf g hg
    have := ((hF p P A.N j).1 g ((mem j g).1 hg) k _ (hΦ j k φ) f ((mem j f).1 hf).1).1
    linear_combination this
  · intro j f hf
    refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩
    · have := key j k (φ + ψ) _ (Dg_add₃ (hΦ j k φ) (hΦ j k ψ)) (fun t => by
        rw [iteratedDifference_add₅, hs j k φ t, hs j k ψ t]; rfl) f hf
      linear_combination this
    · have := key j k' ψ _ (Dg_map₂ θ (hΦ j k φ)) (fun t => by
        rw [iteratedDifference_map₂, hs j k φ t, h]) f hf
      rw [map_sub]
      exact this
  · intro j f hf
    refine ⟨fun h k φ => sub_eq_zero.2 (((mem _ f).1 h).2 k _ (hΦ j k φ)), fun h => (mem _ f).2 ⟨((mem j f).1 hf).1, fun k Ψ hΨ => ?_⟩⟩
    obtain ⟨s, h1⟩ := (hB j k Ψ hΨ).1
    have := key j k s Ψ hΨ h1 f hf
    exact sub_eq_zero.1 (this.symm.trans (h k _))
  · intro σ b τ h j f hf
    have hN := ((hB j 0 _ (hΦ j 0 0)).2.2 σ b τ _ h (hs j 0 0)).1
    refine ⟨(mem j _).2 ((hF p P A.N j).2.2.2.2 σ h.1 hN f ((mem j f).1 hf)), fun k φ ψ hT => ?_⟩
    obtain ⟨-, h1, h2⟩ := (hB j k _ (hΦ j k φ)).2.2 σ b τ _ h (hs j k φ)
    have := key j k ψ _ h1 (fun t => by rw [h2, hT]) f hf
    rw [this]
    simp
  · intro t k φ
    have := additive_conj_cusp_eq_toZModPow_mul A (fun x => Φ 1 k φ x - Φ 1 k φ 1) ((hΦ 1 k φ).1.comp fun a => a - Φ 1 k φ 1) (sub_map_one_mul_of_degree_two (hΦ 1 k φ)) 1 t
    simp only [one] at this
    simp only [one_mul, inv_one, mul_one, map_one] at this
    exact this
  · intro j f hf k s φ h1 h2
    let s1 : LocallyConstant (Fin 1 → F) (ZMod (p ^ k)) := ⟨fun t => s (t 0), h1.comp_continuous (continuous_apply 0)⟩
    let β : P → ZMod (p ^ k) := fun x => Φ 1 k s1 x - Φ 1 k s1 1
    have h3 := fun l => hL P _ A.N β l (sub_map_one_mul_of_degree_two (hΦ 1 k s1))
    have h4 : IsDegreeBelow A.N (j + 2 + 1) (β ^ (j + 2)) := by
      refine ⟨(hΦ 1 k s1).1.comp fun a => (a - Φ 1 k s1 1) ^ (j + 2), fun l hl hN x hx => ?_⟩
      cases l with
      | nil => simp at hl
      | cons a l =>
        have e : l.length = j + 2 := by simpa using hl
        have := h3 l fun y hy => hN y (by simp [hy])
        rw [e] at this
        rw [iteratedDifference_cons_apply, this _ hx, this _ (mul_mem hx (hN a (by simp))), sub_self]
    have h5 : A.IsSymbolOf (j + 2) (β ^ (j + 2)) φ := fun q => by
      have := h3 (List.ofFn fun i => q i * A.c 1 * (q i)⁻¹) (fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        exact conj_cusp_mem_N A _ _) 1 (one_mem _)
      rw [List.length_ofFn, List.map_ofFn, List.prod_ofFn] at this
      rw [this, h2]
      congr 1
      exact Finset.prod_congr rfl fun i _ => one k s1 (q i)
    have h6 : ∀ i, IsDegreeBelow A.N (i + 2) (Φ 1 k s1) := fun i => by
      induction i with
      | zero => exact hΦ 1 k s1
      | succ i ih => exact isDegreeBelow_succ ih
    have h7 : β f = β 1 := congrArg (· - Φ 1 k s1 1) (((mem _ f).1 hf).2 k _ (h6 j))
    refine (key _ k φ _ h4 h5 f hf).trans ?_
    rw [Pi.pow_apply, Pi.pow_apply, h7, sub_self]

def DegreeMeasureFiltration (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (hL : SL) (A : FilledCuspSurfaceGroup p g n P F) : KernelMeasureFiltration A := (exists_Fl_degreeFiltration hB hC hL A).choose

theorem degreeFiltration_fl_H (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (hL : SL) (A : FilledCuspSurfaceGroup p g n P F) : (DegreeMeasureFiltration hB hC hL A).H = KernelDegreeFiltration A := (exists_Fl_degreeFiltration hB hC hL A).choose_spec.1

theorem degreeFiltration_fl_pr (hB : FilledSurfaceGroupLemmaOne) (hC : FilledSurfaceGroupLemmaTwo) (hL : SL) (A : FilledCuspSurfaceGroup p g n P F) : (DegreeMeasureFiltration hB hC hL A).pr = DegreeLeadingMeasure hC A := (exists_Fl_degreeFiltration hB hC hL A).choose_spec.2
end

theorem degreeFiltration_FI_of_SB_SC_SL : FilledSurfaceGroupLemmaOne → FilledSurfaceGroupLemmaTwo → SL → FilledCuspLemma2 := fun hB hC hL _ _ _ _ _ _ _ _ _ _ _ _ A => ⟨DegreeMeasureFiltration hB hC hL A⟩
end ProPGrothendieck.CuspidalExtension
