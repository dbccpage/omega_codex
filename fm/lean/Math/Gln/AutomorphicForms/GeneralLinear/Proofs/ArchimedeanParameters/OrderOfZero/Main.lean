import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ParameterOrderOfZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem exists_placeComponents_eq (A : UniformInfinitePlaces k 𝕜 ι) (g : ι → GL (Fin n) 𝕜) : ∃ x : GL (Fin n) (EE k), ∀ i, A.gI i x = g i := by
  let M : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).val a b
  let M' : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).inv a b
  have h1 : M * M' = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).val * (g i).inv) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).val_inv]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M a c i * M' c b i) = ∑ c, (g i).val a c * (g i).inv c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  have h2 : M' * M = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).inv * (g i).val) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).inv_val]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M' a c i * M c b i) = ∑ c, (g i).inv a c * (g i).val c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  refine ⟨GeneralLinearGroup.map A.E.symm.toRingHom ⟨M, M', h1, h2⟩, fun i => ?_⟩
  apply Units.ext
  ext a b
  show A.E (A.E.symm (M a b)) i = _
  rw [RingEquiv.apply_symm_apply]

theorem fourier_coeff_zero_fun [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    show step c _ (coF c 0 j) g = 0
    rw [ih]
    simp [step, avg]

theorem right_translate_mem_induced {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (y₀ : GL (Fin n) 𝕜) : (fun x => f (x * y₀)) ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hf.1 g
    refine ⟨fun x => Φ (Matrix.of x * y₀.val), ?_, fun h => ?_⟩
    · refine h1.comp (ContDiff.contDiffOn ?_) ?_
      · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        exact ContDiff.sum fun c _ => (contDiff_apply_apply ℝ 𝕜 a c).mul contDiff_const
      · intro x hx
        show (Matrix.of (Matrix.of x * y₀.val)).det ≠ 0
        have : (Matrix.of (Matrix.of x * y₀.val)) = Matrix.of x * y₀.val := rfl
        rw [this, Matrix.det_mul]
        refine mul_ne_zero hx ?_
        exact (Matrix.isUnit_iff_isUnit_det _).1 y₀.isUnit |>.ne_zero
    · have := h2 (h * y₀)
      simp only [MonoidHom.id_apply] at this ⊢
      rw [mul_assoc, this]; rfl
  · show f (y * dg t * g * y₀) = _ * f (g * y₀)
    rw [mul_assoc]; exact hf.2 y t _ hy
end

theorem pol_ne {Z : ℂ → ℂ} {s₁ : ℂ} {p : ℕ} (h : Pol Z s₁ p) : ∃ s, Z s ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨σ, D, E, _, hE, hZ, hne, _⟩ := h
  apply hne
  have a1 : AnalyticOnNhd ℂ E Set.univ := fun z _ => hE.analyticAt z
  have : E = 0 := by
    refine a1.eq_of_eventuallyEq (fun z _ => analyticAt_const) (z₀ := ((σ + 1 : ℝ) : ℂ)) ?_
    have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re} := by
      show σ < (((σ + 1 : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]; linarith
    filter_upwards [ho.mem_nhds hm] with s hs
    rw [← hZ s hs, hc s, zero_mul]; rfl
  rw [this, analyticOrderAt_eq_top]
  exact Eventually.of_forall fun _ => rfl

theorem tensor_comm₄ (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => mul_comm _ _

theorem tR_comm (a b : Multiset (ℤ × ℂ)) : tR a b = tR b a := by
  unfold tR
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => add_comm _ _

theorem par_eig {k : Type} [Field k] [NumberField k] {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  have : {v : Pl k | ¬ ∃ a, Sat v f.φ a} ⊆ (S : Set (Pl k)) := by
    intro v hv
    by_contra hn
    exact hv ⟨a v, h v hn⟩
  exact (S.finite_toSet.subset this)

theorem core (hcs : St_cs) (hcnt : ArchimedeanParameters.St_cnt) (hnz : ArchimedeanParameters.St_nz) (hwf : ArchimedeanWhittaker.St_wf) (hggI : ArchimedeanRankinSelberg.PrincipalSeriesWeakEquation₂) (hozL : LocalIntegralPole) (hqi : FieldWithSingleComplexPlace) (hrs : RankinSelbergForFactoredVectors) (hozP : ProductPoleOrderOfVanishing) (hnuk : ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure)
    (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (Φ : Form k → ι → Multiset CharacterEntry) (hμ : IsSelfDualMeasure μ) (hPh : ComplexPlaceParameterProperties A μ Φ)
    (c d : Form k) (hcd : c.n ≤ d.n) (S : Finset (Pl k)) (a b : Sys k) (H : ℂ → ℂ) (u : ℝ) (s₁ : ℂ) (hUn : IsUnramifiedCharacterOff (1 : k) S) (hc : Par c S a) (hd : Par d S b) (hH : DifferentiableOn ℂ H {s | 0 < s.re})
    (hE : IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / (s - 1 - u * I))) (h1 : 1 / 2 ≤ s₁.re) (h2 : s₁.re < 1) :
    ((∑ w, (tR (Φ c w) (Φ d w)).count (0, -s₁) : ℕ) : ℕ∞) ≤ analyticOrderAt H s₁ := by
  have eigc := par_eig hc
  have eigd := par_eig hd
  obtain ⟨ν, hν⟩ := hnuk ℂ c.n
  choose L₁ X hLX h2X hβX using fun w => hcnt (Φ c w) (Φ d w) s₁ (hPh.ht c w) (hPh.ht d w) (hPh.mir c w) h1 h2
  let β : ι → List CharacterEntry := fun w => (Φ d w).toList
  have hβc : ∀ w, (β w : Multiset CharacterEntry) = Φ d w := fun w => Multiset.coe_toList _
  have lenβ : ∀ w, (β w).length = d.n := fun w => by rw [Multiset.length_toList]; exact hPh.card d w eigd
  have lenL : ∀ w, (L₁ w ++ X w).length = c.n := fun w => by
    rw [← hPh.card c w eigc, ← hLX w]; rfl
  have hXlt : ∀ w, (X w).length < d.n := fun w => by
    have := h2X w; rw [hPh.card c w eigc] at this
    have := c.pos; omega
  choose f₀ hf₀ hW1 using fun w => hnz ℂ μ hμ d.n 1 (β w) one_ne_zero (lenβ w)
  choose f hf y Φ' hΦ' hPol using fun w => hozL ℂ μ hμ hqi d.n c.n hcd ν hν (β w) (L₁ w) (X w) (Wf μ 1 (β w) (f₀ w)) s₁ _ (lenβ w) (lenL w) (hXlt w)
    ((hwf ℂ μ d.n 1 hμ one_ne_zero (β w)).1 _ (hf₀ w)) ((hggI ℂ μ hμ d.n (β w) (lenβ w) _ (hf₀ w)).2 1 one_ne_zero) ⟨1, hW1 w⟩ (hβX w (β w) (hβc w)).1 (hβX w (β w) (hβc w)).2
  let W' : ι → GL (Fin d.n) ℂ → ℂ := fun w g => Wf μ 1 (β w) (f₀ w) (g * y w)
  let W'' : ι → GL (Fin c.n) ℂ → ℂ := fun w => Wf μ (-1) (L₁ w ++ X w) (f w)
  have eW : ∀ w, Wf μ 1 (β w) (fun x => f₀ w (x * y w)) = W' w := fun w => by
    funext g; show lam μ 1 (β w) (fun x => f₀ w (x * g * y w)) = lam μ 1 (β w) (fun x => f₀ w (x * (g * y w)))
    simp only [mul_assoc]
  obtain ⟨Md, 𝒰d, _, hCSd, hned, hSatd⟩ := hcs k d S b hd
  obtain ⟨Mc, 𝒰c, _, hCSc, hnec, hSatc⟩ := hcs k c S a hc
  obtain ⟨κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := (hPh.mdl d β eigd hβc).2 1 Md 𝒰d (Or.inl rfl) hCSd hned
  obtain ⟨v, hv𝒰, hSm, _, hco⟩ := hm (fun w x => f₀ w (x * y w)) (fun w => right_translate_mem_induced (hf₀ w) (y w))
  obtain ⟨κ', ⟨y₀', hy₀', hκ'⟩, hm'⟩ := (hPh.mdl c (fun w => L₁ w ++ X w) eigc hLX).2 (-1) Mc 𝒰c (Or.inr rfl) hCSc hnec
  obtain ⟨v', hv𝒰', hSm', _, hco'⟩ := hm' f hf
  have hF : WhittakerFactorsAtInfinity A 1 v κ W' := ⟨⟨y₀, hy₀, hκ⟩, fun z x hz => by
    rw [hco z x hz]; congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Int.cast_one, eW w]⟩
  have hF' : WhittakerFactorsAtInfinity A (-1) v' κ' W'' := ⟨⟨y₀', hy₀', hκ'⟩, fun z x hz => by
    rw [hco' z x hz]; congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Int.cast_neg, Int.cast_one]⟩
  have hv0 : v ≠ 0 := by
    intro e
    obtain ⟨x, hx⟩ := exists_placeComponents_eq A fun w => (y w)⁻¹
    have t := hF.2 y₀ x hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k d.n)) (y₀ * jE x) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_fun]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [hx w]; show Wf μ 1 (β w) (f₀ w) ((y w)⁻¹ * y w) ≠ 0
    rw [inv_mul_cancel]; exact hW1 w
  have hne'' : ∀ w, ∃ g, W'' w g ≠ 0 := by
    intro w
    by_contra hcon
    push_neg at hcon
    obtain ⟨s, hs⟩ := pol_ne (hPol w)
    apply hs
    unfold zetaWithLastRowTest
    have : (fun x => archZetaIntegrand hcd (fun g => Wf μ 1 (β w) (f₀ w) (g * y w)) (Wf μ (-1) (L₁ w ++ X w) (f w)) s x * Φ' w (ArchimedeanWhittaker.lastRow₃ x)) = fun _ => 0 := by
      funext x; unfold archZetaIntegrand; rw [show Wf μ (-1) (L₁ w ++ X w) (f w) x = 0 from hcon x]; ring
    rw [this]; unfold UnipotentQuotientIntegral₄ inI; simp
  have hv0' : v' ≠ 0 := by
    intro e
    choose g hg using hne''
    obtain ⟨x, hx⟩ := exists_placeComponents_eq A g
    have t := hF'.2 y₀' x hy₀'
    rw [e] at t
    have z : co (((-1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k c.n)) (y₀' * jE x) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_fun]; rfl
    rw [z] at t
    refine mul_ne_zero hκ' (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [hx w]; exact hg w
  have hWT : ∀ w, IsWhittakerTypeWithGauges 1 (W' w) ∧ IsWhittakerTypeWithGauges (-1) (W'' w) := fun w =>
    ⟨by rw [← eW w]; exact (hwf ℂ μ d.n 1 hμ one_ne_zero (β w)).1 _ (right_translate_mem_induced (hf₀ w) (y w)),
     (hwf ℂ μ c.n (-1) hμ (neg_ne_zero.2 one_ne_zero) _).1 _ (hf w)⟩
  obtain ⟨Hh, u', σ, hHh, hrel⟩ := hrs k ℂ ι A μ hμ d c hcd ν S b a v v' κ κ' W' W'' Φ' hν hUn ((hCSd.2 v hv𝒰).1.resolve_left hv0)
    ((hCSc.2 v' hv𝒰').1.resolve_left hv0') (hSatd v hv𝒰) (hSatc v' hv𝒰') hSm hSm' hF hF' hWT hΦ'
  have hE' : IsEuler S (fun w => eulerFactorPolynomial (ten (b w) (a w))) (fun s => H s / (s - 1 - u * I)) := by
    have : (fun w => eulerFactorPolynomial (ten (b w) (a w))) = fun w => eulerFactorPolynomial (ten (a w) (b w)) := funext fun w => by rw [tensor_comm₄]
    rw [this]; exact hE
  have hs₁ : 0 < s₁.re := by linarith
  have hUo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have fin := hozP ι (fun w => zetaWithLastRowTest μ ν hcd (W' w) (W'' w) (Φ' w)) _ (fun s => Hh s * (s - 1 - u * I)) (fun s => (s - 1 - u' * I) * H s) s₁ (max σ 2) hs₁ hPol
    (hHh.mul (by fun_prop)) (DifferentiableOn.mul (by fun_prop) hH) (fun s hs hne => by
      have e := (hrel _ hE' s (lt_of_le_of_lt (le_max_left _ _) hs)).2 hne
      have s1 : s - 1 - u * I ≠ 0 := by
        intro t
        have := congrArg Complex.re t
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero] at this
        have := lt_of_le_of_lt (le_max_right σ 2) hs
        linarith
      show Hh s * (s - 1 - u * I) = _ * ((s - 1 - u' * I) * H s)
      rw [e, mul_assoc, mul_assoc, div_mul_cancel₀ _ s1])
  have o1 : analyticOrderAt (fun s : ℂ => s - 1 - u' * I) s₁ = 0 := by
    rw [AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)]
    intro t
    have := congrArg Complex.re t
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero] at this
    linarith
  have o2 := analyticOrderAt_mul (f := fun s : ℂ => s - 1 - u' * I) (g := H) (z₀ := s₁) (by fun_prop) (hH.analyticAt (hUo.mem_nhds hs₁))
  rw [o1, zero_add] at o2
  rw [← o2]; exact fin

theorem main : St_cs → ArchimedeanParameters.St_cnt → ArchimedeanParameters.St_nz → ArchimedeanWhittaker.St_wf → ArchimedeanRankinSelberg.PrincipalSeriesWeakEquation₂ → LocalIntegralPole → FieldWithSingleComplexPlace → RankinSelbergForFactoredVectors → ProductPoleOrderOfVanishing → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → RankinSelbergOrderOfVanishing := by
  intro hcs hcnt hnz hwf hggI hozL hqi hrs hozP hnuk k _ _ _ _ ι _ A μ Φ hμ hPh c d S a b H u s₁ hUn hc hd hH hE h1 h2
  rcases le_total c.n d.n with h | h
  · exact core hcs hcnt hnz hwf hggI hozL hqi hrs hozP hnuk k ι A μ Φ hμ hPh c d h S a b H u s₁ hUn hc hd hH hE h1 h2
  · have hE' : IsEuler S (fun w => eulerFactorPolynomial (ten (b w) (a w))) (fun s => H s / (s - 1 - u * I)) := by
      have : (fun w => eulerFactorPolynomial (ten (b w) (a w))) = fun w => eulerFactorPolynomial (ten (a w) (b w)) := funext fun w => by rw [tensor_comm₄]
      rw [this]; exact hE
    have := core hcs hcnt hnz hwf hggI hozL hqi hrs hozP hnuk k ι A μ Φ hμ hPh d c h S b a H u s₁ hUn hd hc hH hE' h1 h2
    simp only [tR_comm (Φ d _) (Φ c _)] at this
    exact this

end GeneralLinearForms.Proofs₂.ParameterOrderOfZero
