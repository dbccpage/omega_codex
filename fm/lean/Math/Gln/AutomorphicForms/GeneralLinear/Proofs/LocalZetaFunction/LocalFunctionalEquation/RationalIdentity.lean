import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (h : ∀ s ∈ U, f s = g s) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hf.analyticAt w) (fun w _ => hg.analyticAt w) (z₀ := z) (Filter.eventually_of_mem (hU.mem_nhds hz) h)

theorem ts0 {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ζ s a : ℂ) : ∑' e : ℤ, ζ ^ e * qe v n s e * (if e = 0 then a else 0) = a := by
  rw [tsum_eq_single 0]
  · simp [qe]
  · intro e he; simp [he]

theorem core (hq1 : NumberFieldPlaces.St_q1) (hball : St_ball) (hstR : TruncatedZetaOperatorStability) (hlevj : LevelIffLocalLevel) (hcau : St_cau) (hpi : St_pi) (hgjA : GlobalFunctionalEquationSimpleVector) (hana : ZerosPolesFromFunctionalEquations) (hshift : St_shift)
    {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (c : ℤ → ℂ) (ψ : G k f.n → ℂ)
    (S₀ : Finset (Pl k)) (M : (Ad k)ˣ) (ρ V c₁ c₂ : ℝ) (hchr : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) (hCl : InCuspidalClass f ψ) (hMd : IsModulus₂ S₀ M) (hLev : Lev Set.univ M ψ) (hlt : ‖pv v M.val‖ < 1)
    (hSmp : IsSimpleVector v M ψ) (hG : HasScalarZetaCoefficients v μ f c)
    (hIKT : (fun x : Mx f.n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖pv v M.val‖ then (1 : ℂ) else 0) ∈ TsF (v.adicCompletion k) f.n)
    (hIKB : IsCongruenceBiInvariant v (pv v M.val) (fun x : Mx f.n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖pv v M.val‖ then (1 : ℂ) else 0)) (hV : 0 < V)
    (hIo : ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e fun x : Mx f.n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖pv v M.val‖ then (1 : ℂ) else 0) ψ g = if e = 0 then V * ψ g else 0)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hF0 : ConjTransposeFourierTransform v μ (fun x : Mx f.n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖pv v M.val‖ then (1 : ℂ) else 0) = fun y => c₁ * TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖) y)
    (hF1 : ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v f.n (ρ / ‖pv v M.val‖)) = fun y => if ‖y - of.symm 1‖ ≤ ‖pv v M.val‖ then (c₂ : ℂ) else 0)
    (Pg Qg : ℂ[X]) (hRg : Rep v f.n c Pg Qg) :
    Pg ≠ 0 ∧ ∀ (Ψ : Mx f.n (v.adicCompletion k) → ℂ), Ψ ∈ TsF (v.adicCompletion k) f.n → IsCongruenceBiInvariant v (pv v M.val) Ψ → ∀ (P Q P' Q' : ℂ[X]),
    Rep v f.n (tc v μ Ψ ψ) P Q → Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ Ψ) ψ) P' Q' → ∀ X : ℂ, X ≠ 0 → ((c₂ * V : ℝ) : ℂ) * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X)))) := by
  set t := pv v M.val with ht
  set IKf : Mx f.n (v.adicCompletion k) → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0 with hIKf
  set R₁ := ρ / ‖t‖ with hR₁
  have ht0 : t ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) t ψ := (hlevj k v f.n M ψ).1 hSmp.1
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have hR₁p : 0 < R₁ := div_pos hchr.pos htn
  have htR : ‖t‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have sa0 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e IKf) ψ g = (if e = 0 then (V : ℂ) else 0) * ψ g := by
    intro e g; rw [hIo]; split_ifs <;> simp
  have sa1 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) ψ g = c e * ψ g := by
    intro e g
    obtain ⟨R, hRR, hRge⟩ := ((hG.2 ψ hCl).and (eventually_ge_atTop R₁)).exists
    have := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) ψ _ ρ t Cb R₁ R hchr ht0 hlt hLj hCb htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
    rw [ballChar_eq_indicatorChar, this, ← ballChar_eq_indicatorChar]; exact hRR e g
  have sa0b : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ IKf)) ψ g = (c₁ * c e) * ψ g := by
    intro e g; rw [hF0, ioC, sa1]; ring
  have sa1b : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v f.n R₁))) ψ g = (if e = 0 then ((c₂ * V : ℝ) : ℂ) else 0) * ψ g := by
    intro e g
    have : (fun y : Mx f.n (v.adicCompletion k) => if ‖y - of.symm 1‖ ≤ ‖t‖ then (c₂ : ℂ) else 0) = fun y => (c₂ : ℂ) * IKf y := by
      funext y; simp only [hIKf]; split_ifs <;> simp
    rw [hF1, this, ioC, sa0]; split_ifs <;> simp; ring
  set N := TranslatedInnerProduct ψ ψ 1 with hN
  obtain ⟨ω, hω, hAu⟩ := hcau k f ψ {v} hCl
  have hψs : ψ ∈ spn {v} ψ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hA := hAu ψ hψs
  obtain ⟨-, -, hcj, -, hnz, -⟩ := hpi k f.n ω ψ ψ ψ f.pos hω hA hA hA
  have hN0 : N ≠ 0 := fun h => hcf.ne (hnz h)
  have hNc : conj N = N := by have := hcj 1; simpa using this
  have t0 : tc v μ IKf ψ = fun e => if e = 0 then (V : ℂ) * N else 0 := by
    rw [tcS μ IKf ψ _ sa0]; funext e; rw [← hN]; split_ifs <;> simp
  have t1 : tc v μ (TruncatedTraceCharacter₂ v f.n R₁) ψ = fun e => c e * N := tcS μ _ ψ _ sa1
  have t0b : tc v μ (ConjTransposeFourierTransform v μ IKf) ψ = fun e => c e * (c₁ * N) := by
    rw [tcS μ _ ψ _ sa0b]; funext e; ring
  have t1b : tc v μ (ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v f.n R₁)) ψ = fun e => if e = 0 then ((c₂ * V : ℝ) : ℂ) * N else 0 := by
    rw [tcS μ _ ψ _ sa1b]; funext e; rw [← hN]; split_ifs <;> simp
  have r1 : Rep v f.n (fun e => c e * N) (Polynomial.C N * Pg) Qg := rationalRepresentation_mul_const hRg N
  have r0b : Rep v f.n (fun e => c e * (c₁ * N)) (Polynomial.C (c₁ * N) * Pg) Qg := rationalRepresentation_mul_const hRg _
  obtain ⟨ζ, 𝒜, ℬ, σ₀, hζ, ⟨s₀, hs₀, hA₀⟩, hZ⟩ := hgjA k v μ f ψ S₀ M hCl hMd hLev hlt hSmp
  have hb := hball k v f.n _ ρ t R₁ hchr hlt.le hR₁p
  have hP1T : TruncatedTraceCharacter₂ v f.n R₁ ∈ TsF (v.adicCompletion k) f.n := by rw [ballChar_eq_indicatorChar]; exact hb.1
  have hP1B : IsCongruenceBiInvariant v t (TruncatedTraceCharacter₂ v f.n R₁) := by rw [ballChar_eq_indicatorChar]; exact hb.2.2 htR.le
  obtain ⟨Z₀, dZ₀, hZ₀⟩ := hZ IKf hIKT hIKB
  obtain ⟨Z₁, dZ₁, hZ₁⟩ := hZ _ hP1T hP1B
  obtain ⟨σ₁, h1⟩ := hshift k v f.n _ _ _ ζ r1 hζ
  obtain ⟨σ₂, h2⟩ := hshift k v f.n _ _ _ ζ r0b hζ
  have key : ∀ (Ψ : Mx f.n (v.adicCompletion k) → ℂ), Ψ ∈ TsF (v.adicCompletion k) f.n → IsCongruenceBiInvariant v t Ψ → ∀ (P Q P' Q' : ℂ[X]), Rep v f.n (tc v μ Ψ ψ) P Q → Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ Ψ) ψ) P' Q' →
      Pg ≠ 0 ∧ ∀ X : ℂ, X ≠ 0 → ((c₂ * V : ℝ) : ℂ) * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X)))) := by
   intro Ψ hΨ hΨB P Q P' Q' hR hR'
   obtain ⟨Z, dZ, hZZ⟩ := hZ Ψ hΨ hΨB
   obtain ⟨σ₃, h3⟩ := hshift k v f.n _ _ _ ζ hR hζ
   obtain ⟨σ₄, h4⟩ := hshift k v f.n _ _ _ ζ hR' hζ
   set σ := max σ₀ (max σ₁ (max σ₂ (max σ₃ σ₄))) with hσ
   have l0 : ∀ s : ℂ, σ < s.re → σ₀ < s.re := fun s h => lt_of_le_of_lt (le_max_left _ _) h
   have l1 : ∀ s : ℂ, σ < s.re → σ₁ < s.re := fun s h => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h
   have l2 : ∀ s : ℂ, σ < s.re → σ₂ < s.re := fun s h => lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) h
   have l3 : ∀ s : ℂ, σ < s.re → σ₃ < s.re := fun s h => lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) h
   have l4 : ∀ s : ℂ, σ < s.re → σ₄ < s.re := fun s h => lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) h
   have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
   have hc₁c : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
   have hc₂c : (c₂ : ℂ) ≠ 0 := by exact_mod_cast hc₂.ne'
   have z0 : ∀ s : ℂ, σ₀ < s.re → Z₀ s = V * (N * 𝒜 s) := by
     intro s hs; rw [(hZ₀ s hs).1, t0, ts0]; ring
   have hex : ∃ s₁ : ℂ, σ < s₁.re ∧ N * 𝒜 s₁ ≠ 0 := by
     by_contra hcon
     push_neg at hcon
     have : Z₀ = fun _ => 0 := idt dZ₀ (differentiable_const 0) (isOpen_lt continuous_const Complex.continuous_re : IsOpen {s : ℂ | σ < s.re})
       (z := ((σ + 1 : ℝ) : ℂ)) (by simp) (fun s hs => by rw [z0 s (l0 s hs), hcon s hs]; simp)
     have h0 := z0 s₀ hs₀
     rw [this] at h0
     exact mul_ne_zero hVc (mul_ne_zero hN0 hA₀) h0.symm
   have hq : 1 < q v := by have := (hq1 k).1 v; linarith
   obtain ⟨hPg, hid⟩ := hana (q v) ζ V ((c₂ * V / c₁ : ℝ) : ℂ) (fun s => N * 𝒜 s) (fun s => (c₁ * N) * ℬ s) Z₀ Z₁ Z σ Pg Qg P (Polynomial.C N * Q) P' (Polynomial.C (c₁ * N) * Q')
     hq hζ hVc (by exact_mod_cast (div_pos (mul_pos hc₂ hV) hc₁).ne') dZ₀ dZ₁ dZ hRg.1 (mul_ne_zero (by simpa using hN0) hR.1) (mul_ne_zero (by simpa using mul_ne_zero hc₁c hN0) hR'.1) hex (by
       intro s hs X hX
       have hX' : X = qs v s := hX
       subst hX'
       have a1 := h1 s (l1 s hs)
       have a2 := h2 s (l2 s hs)
       have a3 := h3 s (l3 s hs)
       have a4 := h4 s (l4 s hs)
       refine ⟨a1.1, a1.2.1, ?_, ?_, z0 s (l0 s hs), ?_, ?_, ?_, ?_, ?_⟩
       · rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero hN0 a3.1
       · rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero (mul_ne_zero hc₁c hN0) a4.2.1
       · rw [(hZ₀ s (l0 s hs)).2, t0b, a2.2.2.2]
         simp only [Polynomial.eval_mul, Polynomial.eval_C, map_div₀, map_mul, hNc, Complex.conj_ofReal]; ring
       · rw [(hZ₁ s (l0 s hs)).1, t1, a1.2.2.1]
         simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
       · rw [(hZ₁ s (l0 s hs)).2, t1b, ts0]
         simp only [map_mul, hNc, Complex.conj_ofReal]; push_cast; field_simp
       · rw [(hZZ s (l0 s hs)).1, a3.2.2.1]
         simp only [Polynomial.eval_mul, Polynomial.eval_C]; field_simp
       · rw [(hZZ s (l0 s hs)).2, a4.2.2.2]
         simp only [Polynomial.eval_mul, Polynomial.eval_C, map_div₀, map_mul, hNc, Complex.conj_ofReal]; field_simp)
   refine ⟨hPg, fun X hX => ?_⟩
   have := hid X hX
   simp only [Polynomial.eval_mul, Polynomial.eval_C, map_mul, hNc, Complex.conj_ofReal] at this
   apply mul_left_cancel₀ hN0
   push_cast at this ⊢
   field_simp at this
   linear_combination N * this
  have r0 : Rep v f.n (tc v μ IKf ψ) (Polynomial.C ((V : ℂ) * N)) 1 := by rw [t0]; exact rationalRepresentation_single v f.n _
  have r0b' : Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ IKf) ψ) (Polynomial.C (c₁ * N) * Pg) Qg := by rw [t0b]; exact r0b
  exact ⟨(key IKf hIKT hIKB _ _ _ _ r0 r0b').1, fun Ψ hΨ hΨB P Q P' Q' hR hR' => (key Ψ hΨ hΨB P Q P' Q' hR hR').2⟩

end GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
