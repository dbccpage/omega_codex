import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem additiveEnd_mul_apply {E : Cx A} (x y : DegreewiseAddEnd E) (i : ℤ) (v : E.X i) : (x * y) i v = x i (y i v) := rfl
theorem additiveEnd_sub_apply {E : Cx A} (x y : DegreewiseAddEnd E) (i : ℤ) (v : E.X i) : (x - y) i v = x i v - y i v := rfl
theorem addEnd_of_apply {E : Cx A} (x : End E) (i : ℤ) (v : E.X i) : DegreewiseAddEnd.of x i v = app x i v := rfl

theorem commute_additiveEnd_wordPolyEval {E : Cx A} {ι' k' : Type} [Field k'] {f : k' → A} {g : ι' → End E} {ρ : DegreewiseAddEnd E}
    (hg : ∀ ν, Commute ρ (DegreewiseAddEnd.of (g ν))) (hf : ∀ c, Commute ρ (DegreewiseAddEnd.of (f c • 1))) (P : List ι' →₀ k') :
    Commute ρ (DegreewiseAddEnd.of (evalWords f g P)) := by
  have hw : ∀ w : List ι', ∀ i v, ρ i (app (w.map g).prod i v) = app (w.map g).prod i (ρ i v) := by
    intro w i v
    induction w with
    | nil => rfl
    | cons ν w ih =>
      have h1 : ρ i (app (g ν) i (app (w.map g).prod i v)) = app (g ν) i (ρ i (app (w.map g).prod i v)) :=
        DFunLike.congr_fun (congrFun (hg ν).eq i) (app (w.map g).prod i v)
      rw [List.map_cons, List.prod_cons, app_mul, app_mul, h1, ih]
  have hc : ∀ c i v, ρ i (f c • v) = f c • ρ i v := fun c i v => DFunLike.congr_fun (congrFun (hf c).eq i) v
  funext i
  refine AddMonoidHom.ext fun v => ?_
  change ρ i (app (evalWords f g P) i v) = app (evalWords f g P) i (ρ i v)
  simp only [evalWords, Finsupp.sum, app_sum, map_sum, app_smul, hc, hw]

theorem additiveEnd_mem_cycles {E : Cx A} {ϖ : A} {ρ : DegreewiseAddEnd E} (ch : ρ.IsChainEndomorphism) (hϖ : Commute ρ (DegreewiseAddEnd.of (ϖ • 1))) {i : ℤ} {v : E.X i}
    (hv : v ∈ cyc E (.span {ϖ}) i) : ρ i v ∈ cyc E (.span {ϖ}) i := by
  have h1 := mem_cyc rfl hv
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨w, -, hw⟩ := h1
  show dif E i (i + 1) (ρ i v) ∈ Ideal.span {ϖ} • (⊤ : Submodule A (E.X (i + 1)))
  have h2 : ρ (i + 1) (ϖ • w) = ϖ • ρ (i + 1) w := DFunLike.congr_fun (congrFun hϖ.eq (i + 1)) w
  rw [← ch, ← hw, h2]
  exact ideal_smul_mem (Ideal.mem_span_singleton_self ϖ) _

theorem cut_idem (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {op : ι → Y.SequenceOperator}
    (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {a : Fin r} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g))
    (ε : Finset (Fin r) → DegreewiseAddEnd Y.E)
    (hε : ε = fun J => DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1) *
      (1 - σ * DegreewiseAddEnd.of (s • 1))) :
    ∀ J i, ∀ v ∈ cyc Y.E (.span {ϖ}) i, ε J i (ε J i v) - ε J i v ∈ boundary₂ Y.E (.span {ϖ}) i := by
  subst hε
  intro J i v hv
  set g := fun ν => (op (t.lift ν)).E
  set e := evalWords f g t.e
  have cσ : Commute σ (DegreewiseAddEnd.of e) := commute_additiveEnd_wordPolyEval (fun ν => (const _ (Or.inl ⟨ν, rfl⟩)).1)
    (fun c => (const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)).1) t.e
  have cτ : Commute τ (DegreewiseAddEnd.of e) := commute_additiveEnd_wordPolyEval (fun ν => (const _ (Or.inl ⟨ν, rfl⟩)).2)
    (fun c => (const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)).2) t.e
  obtain ⟨wσ, wτ⟩ := const (ϖ • 1) (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)
  have eσ : ∀ i v, σ i (app e i v) = app e i (σ i v) := fun i v => DFunLike.congr_fun (congrFun cσ.eq i) v
  have eτ : ∀ i v, τ i (app e i v) = app e i (τ i v) := fun i v => DFunLike.congr_fun (congrFun cτ.eq i) v
  have στ : ∀ i v, σ i (τ i v) = τ i (σ i v) := fun i v => DFunLike.congr_fun (congrFun comm.eq i) v
  let P : ∀ i, Y.E.X i → Y.E.X i := fun i v => v - σ i (s • v)
  have eP : ∀ i v, P i (app e i v) = app e i (P i v) := by
    intro i v; simp only [P]; rw [← map_smul, eσ, map_sub]
  have PP : ∀ i v, P i (P i v) = P i v := by
    intro i v; simp only [P, smul_sub, right, sub_self, map_zero, sub_zero]
  have PT : ∀ i v, P i (γ • τ i v) = γ • τ i (P i v) := by
    intro i v; simp only [P, map_sub, smul_sub]; rw [smul_comm s γ, lin.1, ← lin.2, στ]
  have Pcyc : P i v ∈ cyc Y.E (.span {ϖ}) i :=
    sub_mem hv (additiveEnd_mem_cycles ch.1 wσ (Submodule.smul_mem _ _ hv))
  by_cases hJ : a ∈ J
  · simp only [if_pos hJ, additiveEnd_mul_apply, additiveEnd_sub_apply, addEnd_of_apply, app_smul, app_one]
    change app e i (γ • τ i (P i (app e i (γ • τ i (P i v))))) - app e i (γ • τ i (P i v)) ∈ _
    rw [eP, PT, PP, eτ, left, ← map_smul, ← app_mul]
    exact idem_E t sec faith (Submodule.smul_mem _ _ (additiveEnd_mem_cycles ch.2 wτ Pcyc))
  · simp only [if_neg hJ, mul_one, additiveEnd_mul_apply, additiveEnd_sub_apply, addEnd_of_apply, app_smul, app_one]
    change app e i (P i (app e i (P i v))) - app e i (P i v) ∈ _
    rw [eP, PP, ← app_mul]
    exact idem_E t sec faith Pcyc

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
