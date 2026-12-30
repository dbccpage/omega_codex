import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.PolynomialNonvanishing
set_option autoImplicit false
open MeasureTheory Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem quot_zero (P : ℂ → ℂ) : LocalCorrespondence.Quot x P 0 0 :=
  ⟨⟨0, 0, fun s => by simp⟩, 0, fun s _ => by simp⟩

theorem quot_add {P Ψ₁ Ψ₂ e₁ e₂ : ℂ → ℂ} (h₁ : LocalCorrespondence.Quot x P Ψ₁ e₁) (h₂ : LocalCorrespondence.Quot x P Ψ₂ e₂) :
    LocalCorrespondence.Quot x P (Ψ₁ + Ψ₂) (e₁ + e₂) := by
  obtain ⟨⟨p₁, N₁, hp₁⟩, c₁, hc₁⟩ := h₁
  obtain ⟨⟨p₂, N₂, hp₂⟩, c₂, hc₂⟩ := h₂
  refine ⟨⟨p₁ * X ^ N₂ + p₂ * X ^ N₁, N₁ + N₂, fun s => ?_⟩, max c₁ c₂, fun s hs => ?_⟩
  · simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← hp₁, ← hp₂]; ring
  · simp only [Pi.add_apply, hc₁ s (lt_of_le_of_lt (le_max_left _ _) hs), hc₂ s (lt_of_le_of_lt (le_max_right _ _) hs)]
    ring

theorem quot_smul {P Ψ e : ℂ → ℂ} (a : ℂ) (h : LocalCorrespondence.Quot x P Ψ e) : LocalCorrespondence.Quot x P (a • Ψ) (a • e) := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := h
  refine ⟨⟨C a * p, N, fun s => ?_⟩, c, fun s hs => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, ← hp]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hc s hs]; ring

theorem quot_span {P : ℂ → ℂ} {S : Set (ℂ → ℂ)} (h : ∀ Ψ ∈ S, ∃ e, LocalCorrespondence.Quot x P Ψ e) {Ψ : ℂ → ℂ}
    (hΨ : Ψ ∈ Submodule.span ℂ S) : ∃ e, LocalCorrespondence.Quot x P Ψ e := by
  induction hΨ using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, quot_zero P⟩
  | add y z _ _ hy hz => obtain ⟨e₁, h₁⟩ := hy; obtain ⟨e₂, h₂⟩ := hz; exact ⟨_, quot_add h₁ h₂⟩
  | smul a y _ hy => obtain ⟨e, he⟩ := hy; exact ⟨_, quot_smul a he⟩

theorem seq_inj (x : LocalCorrespondence.LF) (c : ℝ) (sg : ℝ) (hsg : sg ≠ 0) :
    Function.Injective fun k : ℕ => (x.q : ℂ) ^ ((sg * (c + 1 + k) : ℝ) : ℂ) := by
  intro a b hab
  have h := congrArg norm hab
  simp only [norm_residueCard_cpow₂, Complex.ofReal_re] at h
  have hq1 : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  have hm : StrictMono fun t : ℝ => (x.q : ℝ) ^ t := fun u v huv => (Real.rpow_lt_rpow_left_iff hq1).2 huv
  have := hm.injective h
  have : (a : ℝ) = b := by
    have := mul_left_cancel₀ hsg this; linarith
  exact_mod_cast this

theorem poly_eq_of (x : LocalCorrespondence.LF) (f g : ℂ[X]) (c : ℝ) (sg : ℝ) (hsg : sg ≠ 0)
    (h : ∀ t : ℝ, c < t → f.eval ((x.q : ℂ) ^ ((sg * t : ℝ) : ℂ)) = g.eval ((x.q : ℂ) ^ ((sg * t : ℝ) : ℂ))) : f = g := by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (seq_inj x c sg hsg)
  intro k
  exact h _ (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)

theorem quot_uniq {P Ψ e₁ e₂ : ℂ → ℂ} (h₁ : LocalCorrespondence.Quot x P Ψ e₁) (h₂ : LocalCorrespondence.Quot x P Ψ e₂) : e₁ = e₂ := by
  obtain ⟨⟨p₁, N₁, hp₁⟩, c₁, hc₁⟩ := h₁
  obtain ⟨⟨p₂, N₂, hp₂⟩, c₂, hc₂⟩ := h₂
  have key : p₁ * X ^ N₂ = p₂ * X ^ N₁ := by
    apply poly_eq_of x _ _ (max c₁ c₂) 1 one_ne_zero
    intro t ht
    simp only [one_mul, eval_mul, eval_pow, eval_X, ← hp₁, ← hp₂]
    rw [hc₁ _ (by simp; exact lt_of_le_of_lt (le_max_left _ _) ht),
      hc₂ _ (by simp; exact lt_of_le_of_lt (le_max_right _ _) ht)]
    ring
  funext s
  have hz : ((x.q : ℂ) ^ s) ^ (N₁ + N₂) ≠ 0 :=
    pow_ne_zero _ (by rw [Complex.cpow_def_of_ne_zero (residueCard_cast_ne_zero₁₁ x)]; exact Complex.exp_ne_zero _)
  have k := congrArg (eval ((x.q : ℂ) ^ s)) key
  simp only [eval_mul, eval_pow, eval_X, ← hp₁, ← hp₂] at k
  apply mul_right_cancel₀ hz
  rw [pow_add]; linear_combination k

theorem cop_X (p : ℂ[X]) (hp : p.coeff 0 = 1) (d : ℕ) : IsCoprime p (X ^ d) := by
  apply IsCoprime.pow_right
  refine ⟨1, -p.divX, ?_⟩
  have := X_mul_divX_add p
  rw [hp, C_1] at this
  linear_combination -this

theorem residueCard_cpow_ne_zero₂ (x : LocalCorrespondence.LF) (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (residueCard_cast_ne_zero₁₁ x)]; exact Complex.exp_ne_zero _

theorem dvd_step {P P' Ψ₀ e₀ : ℂ → ℂ} {p p' : ℂ[X]} (hp : p.coeff 0 = 1)
    (hP : ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) (hP' : ∀ s, P' s = p'.eval ((x.q : ℂ) ^ (-s)))
    (h1 : LocalCorrespondence.Quot x P Ψ₀ 1) (h2 : LocalCorrespondence.Quot x P' Ψ₀ e₀) : p ∣ p' := by
  obtain ⟨-, c₁, hc₁⟩ := h1
  obtain ⟨⟨p₀, N₀, hp₀⟩, c₀, hc₀⟩ := h2
  set d₀ := p₀.natDegree
  have key : X ^ d₀ * p' = p * (X ^ N₀ * reflect d₀ p₀) := by
    apply poly_eq_of x _ _ (max c₀ c₁) (-1) (by norm_num)
    intro t ht
    have hs : (((-1) * t : ℝ) : ℂ) = -(t : ℂ) := by push_cast; ring
    rw [hs]
    set Z : ℂ := (x.q : ℂ) ^ (t : ℂ) with hZ
    set Y : ℂ := (x.q : ℂ) ^ (-(t : ℂ)) with hY
    have hZ0 : Z ≠ 0 := residueCard_cpow_ne_zero₂ x _
    have hYZ : Y * Z = 1 := by rw [hY, hZ, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero₁₁ x)]; simp
    let _ : Invertible Z := invertibleOfNonzero hZ0
    have hinv : ⅟Z = Y := by rw [invOf_eq_inv]; exact (eq_inv_of_mul_eq_one_left hYZ).symm
    have hr : eval Y (reflect d₀ p₀) * Z ^ d₀ = eval Z p₀ := by
      have := eval₂_reflect_mul_pow (RingHom.id ℂ) Z d₀ p₀ le_rfl
      rw [hinv] at this; exact this
    have ht0 : max c₀ c₁ < ((t : ℝ) : ℂ).re := by simpa using ht
    have A : P' t = e₀ t * P t := by
      rw [hc₀ _ (lt_of_le_of_lt (le_max_left _ _) ht0)]
      have h1' := hc₁ _ (lt_of_le_of_lt (le_max_right _ _) ht0)
      simp only [Pi.one_apply] at h1'
      linear_combination P' t * h1'
    have hYZn : ∀ k : ℕ, Y ^ k * Z ^ k = 1 := fun k => by rw [← mul_pow, hYZ, one_pow]
    have E := (hp₀ (t : ℂ)).trans hr.symm
    have B : e₀ t * Y ^ d₀ = eval Y (reflect d₀ p₀) * Y ^ N₀ := by
      linear_combination (-(e₀ t * Y ^ d₀)) * hYZn N₀ + Y ^ (N₀ + d₀) * E +
        (eval Y (reflect d₀ p₀) * Y ^ N₀) * hYZn d₀
    simp only [eval_mul, eval_pow, eval_X]
    rw [← hP, ← hP', A]
    linear_combination P t * B
  exact (cop_X p hp d₀).dvd_of_dvd_mul_left (by rw [key]; exact dvd_mul_right _ _)

theorem poly_eq_dvd {p p' : ℂ[X]} (hp : p.coeff 0 = 1) (hp' : p'.coeff 0 = 1) (h1 : p ∣ p') (h2 : p' ∣ p) :
    p = p' := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  have p0 : p ≠ 0 := fun h => by simp [h] at hp
  have huu : u * u' = 1 := by
    apply mul_left_cancel₀ p0
    rw [mul_one, ← mul_assoc, ← hu, ← hu']
  have hd : u.natDegree = 0 := natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.2 ⟨u', huu⟩)
  have hc : u.coeff 0 = 1 := by
    have := congrArg (fun f => f.coeff 0) hu
    simp only [mul_coeff_zero, hp, hp', one_mul] at this
    exact this.symm
  rw [hu, eq_C_of_natDegree_eq_zero hd, hc, C_1, mul_one]

theorem fac_eq {P P' : ℂ → ℂ} {p p' : ℂ[X]} (hp : p.coeff 0 = 1) (hp' : p'.coeff 0 = 1)
    (hP : ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) (hP' : ∀ s, P' s = p'.eval ((x.q : ℂ) ^ (-s)))
    {S : Set (ℂ → ℂ)} (h1 : ∃ Ψ ∈ Submodule.span ℂ S, LocalCorrespondence.Quot x P Ψ 1)
    (h1' : ∃ Ψ ∈ Submodule.span ℂ S, LocalCorrespondence.Quot x P' Ψ 1)
    (h2 : ∀ Ψ ∈ S, ∃ e, LocalCorrespondence.Quot x P Ψ e) (h2' : ∀ Ψ ∈ S, ∃ e, LocalCorrespondence.Quot x P' Ψ e) : P = P' := by
  obtain ⟨Ψ₀, m₀, q₀⟩ := h1
  obtain ⟨Ψ₁, m₁, q₁⟩ := h1'
  obtain ⟨e₀, r₀⟩ := quot_span h2' m₀
  obtain ⟨e₁, r₁⟩ := quot_span h2 m₁
  have := poly_eq_dvd hp hp' (dvd_step hp hP hP' q₀ r₀) (dvd_step hp' hP' hP q₁ r₁)
  funext s; rw [hP, hP', this]

theorem functionalEquation_of_mem_span {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ}
    (H : ∀ Ψ ∈ 𝓘, ∃ e e', LocalCorrespondence.Quot x P Ψ.1 e ∧ LocalCorrespondence.Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s)
    {Ψ : (ℂ → ℂ) × (ℂ → ℂ)} (hΨ : Ψ ∈ Submodule.span ℂ 𝓘) :
    ∃ e e', LocalCorrespondence.Quot x P Ψ.1 e ∧ LocalCorrespondence.Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s := by
  induction hΨ using Submodule.span_induction with
  | mem y hy => exact H y hy
  | zero => exact ⟨0, 0, quot_zero P, quot_zero Pd, fun s => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨e₁, f₁, a₁, b₁, c₁⟩ := hy
    obtain ⟨e₂, f₂, a₂, b₂, c₂⟩ := hz
    exact ⟨_, _, quot_add a₁ a₂, quot_add b₁ b₂, fun s => by simp only [Pi.add_apply, c₁, c₂]; ring⟩
  | smul a y _ hy =>
    obtain ⟨e, f, a₁, b₁, c₁⟩ := hy
    exact ⟨_, _, quot_smul a a₁, quot_smul a b₁, fun s => by simp only [Pi.smul_apply, smul_eq_mul, c₁]; ring⟩

theorem functionalEquation_factors_unique₂ {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε P' Pd' ε' : ℂ → ℂ}
    (h : LocalCorrespondence.HasLocalFactors x 𝓘 P Pd ε) (h' : LocalCorrespondence.HasLocalFactors x 𝓘 P' Pd' ε') (hN : IsNormalizedLocalFactors x P Pd ε) (hN' : IsNormalizedLocalFactors x P' Pd' ε') :
    P = P' ∧ Pd = Pd' ∧ ε = ε' := by
  obtain ⟨⟨p, hp, hP⟩, ⟨pd, hpd, hPd⟩, -⟩ := hN
  obtain ⟨⟨p', hp', hP'⟩, ⟨pd', hpd', hPd'⟩, -⟩ := hN'
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have eP : P = P' := fac_eq hp hp' hP hP' a1 b1
    (fun Ψ ⟨y, hy, e⟩ => by obtain ⟨e1, -, q1, -⟩ := a3 y hy; exact ⟨e1, e ▸ q1⟩)
    (fun Ψ ⟨y, hy, e⟩ => by obtain ⟨e1, -, q1, -⟩ := b3 y hy; exact ⟨e1, e ▸ q1⟩)
  have ePd : Pd = Pd' := fac_eq hpd hpd' hPd hPd' a2 b2
    (fun Ψ ⟨y, hy, e⟩ => by obtain ⟨-, e1, -, q1, -⟩ := a3 y hy; exact ⟨e1, e ▸ q1⟩)
    (fun Ψ ⟨y, hy, e⟩ => by obtain ⟨-, e1, -, q1, -⟩ := b3 y hy; exact ⟨e1, e ▸ q1⟩)
  subst eP ePd
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨Ψ₀, m₀, q₀⟩ := a1
  rw [← LinearMap.coe_fst (R := ℂ) (M₂ := ℂ → ℂ), Submodule.span_image, Submodule.mem_map] at m₀
  obtain ⟨Ψ, hΨ, rfl⟩ := m₀
  obtain ⟨e, f, qe, qf, hf⟩ := functionalEquation_of_mem_span a3 hΨ
  obtain ⟨e2, f2, qe2, qf2, hf2⟩ := functionalEquation_of_mem_span b3 hΨ
  have E1 : e = 1 := quot_uniq qe q₀
  have E2 : e2 = 1 := quot_uniq qe2 q₀
  have F : f = f2 := quot_uniq qf qf2
  funext s
  have := (hf s).symm.trans ((congrFun F (1 - s)).trans (hf2 s))
  simpa [E1, E2] using this

theorem gam_eq (D : LocalCorrespondence.Ms x) {n m : ℕ} (hm : m < n) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) {ω : x.Kˣ →* ℂˣ}
    (hω : τ.IsCentralCharacter ω) {P Pd ε : ℂ → ℂ} (hL : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε) (hN : IsNormalizedLocalFactors x P Pd ε) (s : ℂ) :
    rankinSelbergGamma D σ τ s = ε s * P s / Pd (1 - s) := by
  have h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε := ⟨P, Pd, ε, hL, hN⟩
  rw [rankinSelbergGamma, dif_pos h]
  obtain ⟨hL', hN'⟩ := h.choose_spec.choose_spec.choose_spec
  have hN2 : IsNormalizedLocalFactors x P Pd (fun s => (ω (-1) : ℂ) ^ (n - 1) * ε s) := by
    obtain ⟨a, b, c, j, c0, hc⟩ := hN
    exact ⟨a, b, (ω (-1) : ℂ) ^ (n - 1) * c, j, mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) c0,
      fun s => by simp only [hc]; ring⟩
  have hN2' : IsNormalizedLocalFactors x h.choose h.choose_spec.choose
      (fun s => (ω (-1) : ℂ) ^ (n - 1) * h.choose_spec.choose_spec.choose s) := by
    obtain ⟨a, b, c, j, c0, hc⟩ := hN'
    exact ⟨a, b, (ω (-1) : ℂ) ^ (n - 1) * c, j, mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) c0,
      fun s => by simp only [hc]; ring⟩
  obtain ⟨e1, e2, e3⟩ := functionalEquation_factors_unique₂ ((hL' ω hω).1 hm) ((hL ω hω).1 hm) hN2' hN2
  have e3' : h.choose_spec.choose_spec.choose = ε := by
    funext t
    have := congrFun e3 t
    exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) this
  rw [e3', e2, e1]

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
