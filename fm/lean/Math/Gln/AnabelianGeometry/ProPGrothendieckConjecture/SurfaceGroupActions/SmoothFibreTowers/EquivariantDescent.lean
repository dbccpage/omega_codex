import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField

theorem eq_desc_le {k K n : Type} [Field k] [Field K] [Algebra k K] (J J' : Submodule k (n → k))
    (H : Submodule.span K (((algebraMap k K) ∘ ·) '' (J : Set (n → k))) ≤ Submodule.span K (((algebraMap k K) ∘ ·) '' (J' : Set (n → k)))) : J ≤ J' := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hl1 : ∀ a, l (algebraMap k K a) = a := fun a => LinearMap.congr_fun hl a
  have key : ∀ u ∈ Submodule.span K (((algebraMap k K) ∘ ·) '' (J' : Set (n → k))), ∀ c : K, (fun i => l (c * u i)) ∈ J' := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      intro c
      have : (fun i => l (c * ((algebraMap k K) ∘ w) i)) = l c • w := by
        funext i
        simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [this]; exact J'.smul_mem _ hw
    | zero => intro c; simp only [Pi.zero_apply, mul_zero, map_zero]; exact J'.zero_mem
    | add u v _ _ hu hv =>
      intro c
      simp only [Pi.add_apply, mul_add, map_add]
      exact J'.add_mem (hu c) (hv c)
    | smul a u _ hu =>
      intro c
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      exact hu _
  intro v hv
  have := key _ (H (Submodule.subset_span ⟨v, hv, rfl⟩)) 1
  simpa [hl1] using this

theorem eval_eq_mul_eval_of_isNormalisedPullback {p : ℕ} [Fact p.Prime] {h : ℕ} {F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)} {A : Matrix (Fin h) (Ix h) ℂ_[p]}
    {F' : MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]} (H : IsNormalisedPullback F A F') : ∃ c : ℂ_[p], c ≠ 0 ∧
    ∀ a b, eval (Sum.elim a b) F' = c * eval (Sum.elim (A *ᵥ a) (A *ᵥ b)) (map (algebraMap _ ℂ_[p]) F) := by
  obtain ⟨-, ⟨e, he⟩, c, hc⟩ := H
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have : F' = 0 := MvPolynomial.funext fun y => by
    have := hc (y ∘ .inl) (y ∘ .inr)
    simpa [NodalCurveReduction.e2] using this
  simp [this] at he

theorem j_eq : C.GridRelationsBaseChange → SurfaceActionWeightCriterion.DecompositionLocalConj → SurfaceActionWeightCriterion.FibreAtEachPlace → PeriodMatrixExists → PeriodRigidity → DeepLayerFormTransport → FormEquivariance := by
  intro jb lo br amx rig trn p _ Y Z W _ G _ _ h r x t c hL _ hW _ _ X t₀ V hV e κ' S S' ω ω' ρ ρ' F F' n hκ hS hS' hC hC'
  obtain ⟨ρ₀, -, hA⟩ := amx p Y.Q G Y.g h r x Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨hlo, hde⟩ := lo p Y Z W V hV
  obtain ⟨A, -, hAm, -⟩ := hA S ω ρ F hC
  obtain ⟨S₁, ω₁, ρ₁, -, -, -, hS₁, hρ₁, hC₁, -⟩ := trn p Y Z _ hlo G h r x X t₀ S e κ' ω ρ F A hL hS hκ hC hAm
  rw [← hde e] at hS₁
  obtain ⟨A₁, F₁, hA₁, hP₁, -, hs₁, -, he₁⟩ := hA S₁ ω₁ ρ₁ _ hC₁
  obtain ⟨A₂, F₂, hA₂, hP₂, -, hs₂, -, he₂⟩ := hA S' ω' ρ' _ hC'
  have hV' : W.π e • V ∈ W.P := (W.plc V).2 hV e
  have ht : Transcendental (Qb p) t₀ := by
    have h1 := hS.1
    have h2 := S.tr
    exact (h1 ▸ (h2 : (fun z : Σ X : ClosedCurveField p, X.Ω => Transcendental (Qb p) z.2) ⟨S.X, S.t⟩) :
      (fun z : Σ X : ClosedCurveField p, X.Ω => Transcendental (Qb p) z.2) ⟨X, t₀⟩)
  have hb := (br p Y Z W _ hV' (hW _ hV').1 (hW _ hV').2 X t₀ ht).2
  have hsy : Y.IsSurfaceSystemOf r.ker x := ⟨hL.2.1, hL.2.2.1⟩
  have h2 : 2 ≤ h := by obtain ⟨x', -, hx⟩ := hL.2.2.1; exact hx.1
  obtain ⟨f₁, d₁, -⟩ := hb S₁ hS₁ r.ker h x hsy
  obtain ⟨f₂, -, -⟩ := hb S' hS' r.ker h x hsy
  obtain ⟨u, hu, hF⟩ := rig p Y.Q G Y.g h r x Y.pro hL S₁ S' F₁ F₂ d₁ (fun m ζ hζ => (f₁ m ζ hζ).trans (f₂ m ζ hζ).symm)
    ⟨_, _, _, _, hC₁, hA₁, hP₁⟩ ⟨_, _, _, _, hC', hA₂, hP₂⟩
  obtain ⟨c₁, hc₁, hv₁⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₁
  obtain ⟨c₂, hc₂, hv₂⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₂
  have J := (jb ℂ_[p] G h (4 * h - 4) h2 (Ix h) (fun q => ρ₀ (κ' q)) F₂ n).2 (Fin h)
  have E₁ := J (fun q => (ρ₁ (κ' q)).map (algebraMap _ ℂ_[p])) _ A₁ (u * c₁) (mul_ne_zero hu hc₁) hs₁ (fun q => he₁ _)
    (fun a b => by rw [hF, smul_eval, hv₁, mul_assoc])
  have E₂ := J (fun q => (ρ' (κ' q)).map (algebraMap _ ℂ_[p])) _ A₂ c₂ hc₂ hs₂ (fun q => he₂ _) hv₂
  have E := E₁.symm.trans E₂
  rw [(jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ₁ (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _),
    (jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ' (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _)] at E
  have E' := le_antisymm (eq_desc_le _ _ E.le) (eq_desc_le _ _ E.ge)
  simp only [hρ₁] at E'
  exact E'
end ProPGrothendieck.SurfaceActionLimitTower.J
