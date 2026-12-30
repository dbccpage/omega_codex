import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.LocalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Auto
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions
  GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.SelbergMembership_loc GeneralLinearForms.Main.Top GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {v : Pl k} {f : Form k}

theorem refl (hf : Eigen f) {o} (hg : HasRationalZetaIntegral v f o) (z : ℂ) (hz : z ≠ 0) : o (q v / conj z) = -o z := by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF k v).2.1
  obtain ⟨φ₀, hφ₀⟩ := s_LocalZetaFunction_eigenformClassNonempty k f hf
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := s_LocalZetaFunction_St_gs1 k v μ f φ₀ hφ₀
  have hG := s_LocalZetaFunction_St_gs2 k v μ f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders k v μ f o c φ₀ hφ₀ hg hG
  have hRg : LocalZetaFunction.Rep v f.n c P Q := ⟨hQ, σ, hS⟩
  obtain ⟨-, M, φ, -, hlt, ht0, hCl, hSmp, C, hC, hid⟩ := localZetaFunction_lfe_holds k v μ f c 1 hf hG
  obtain ⟨ρ, hρ⟩ := s_LocalZetaFunction_St_chr k v
  obtain ⟨hIKT, hIKB, V, hV, hIo⟩ := congruence_indicator_is_test_function k v f.n μ (pv v M.val) ht0 hlt
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, -⟩ := s_LocalZetaFunction_St_loc2 k v f.n μ (pv v M.val) ρ hρ ht0 hlt
  set t := pv v M.val with htdef
  set IKf : Mx f.n (v.adicCompletion k) → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0 with hIKf
  set R₁ := ρ / ‖t‖ with hR₁
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) t φ := (s_LocalZetaFunction_levelIffLocalLevel k v f.n M φ).1 hSmp.1
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have htR : ‖t‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have sa0 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e IKf) φ g = (if e = 0 then (V : ℂ) else 0) * φ g := by
    intro e g; rw [hIo (G k f.n) (finitePlaceEmbedding v) φ hLj]; split_ifs <;> simp
  have sa1 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) φ g = c e * φ g := by
    intro e g
    obtain ⟨R, hRR, hRge⟩ := ((hG.2 φ hCl).and (eventually_ge_atTop R₁)).exists
    have := s_LocalZetaFunction_St_stR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ _ ρ t Cb R₁ R hρ ht0 hlt hLj hCb htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
    rw [ballChar_eq_indicatorChar, this, ← ballChar_eq_indicatorChar]; exact hRR e g
  have sa0b : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ IKf)) φ g = (c₁ * c e) * φ g := by
    intro e g; rw [hF0, ioC, sa1]; ring
  set N := TranslatedInnerProduct φ φ 1 with hN
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau k f φ {v} hCl
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hA := hAu φ hφs
  obtain ⟨-, -, -, -, hnz, -⟩ := s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω hA hA hA
  have hN0 : N ≠ 0 := fun h => hcf.ne (hnz h)
  have t0 : tc v μ IKf φ = fun e => if e = 0 then (V : ℂ) * N else 0 := by
    rw [tcS μ IKf φ _ sa0]; funext e; rw [← hN]; split_ifs <;> simp
  have t0b : tc v μ (ConjTransposeFourierTransform v μ IKf) φ = fun e => c e * (c₁ * N) := by
    rw [tcS μ _ φ _ sa0b]; funext e; ring
  have r0 : LocalZetaFunction.Rep v f.n (tc v μ IKf φ) (Polynomial.C ((V : ℂ) * N)) 1 := by rw [t0]; exact rationalRepresentation_single v f.n _
  have r0b : LocalZetaFunction.Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ IKf) φ) (Polynomial.C (c₁ * N) * P) Q := by rw [t0b]; exact rationalRepresentation_mul_const hRg _
  have hq2 : 2 ≤ q v := (numberFieldPlaces_residueCard_holds k).1 v
  have hq : 0 < q v := by linarith
  have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hc₁c : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  have hO := fun z (hz : z ≠ 0) => GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities.rootMultiplicity_reflected_eq P Q hP hQ (C * (V * N)) (conj (c₁ * N)) (mul_ne_zero hC (mul_ne_zero hVc hN0)) (by simpa using mul_ne_zero hc₁c hN0) (q v) hq z hz (by
    intro X hX
    have := hid φ ⟨hφs, hSmp.1⟩ IKf hIKT hIKB _ _ _ _ P Q r0 r0b hRg X hX
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, map_mul] at this ⊢
    linear_combination this)
  have q0 : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have e : (q v / conj z)⁻¹ = conj (1 / (q v * z⁻¹)) := by simp [div_eq_mul_inv]
  have := hO z⁻¹ (inv_ne_zero hz)
  rw [ho z hz, ho _ (div_ne_zero q0 (by simpa using hz)), e]
  omega

theorem exists_iwahori_exponents_eq (hf : Eigen f) (α : Multiset ℂ) (h0 : 0 ∉ α) (hn : α.card = f.n)
    (h : ∀ z ≠ 0, ((lr (FunctorialLifts₂.sat f) v).count z : ℤ) - (lr (FunctorialLifts₂.sat f) v).count (q v / conj z) = α.count z - α.count (z / q v)) : ∃ l : List ℂ, HasIwahoriExponents v f l ∧ l = α := by
  obtain ⟨o, β, ho, hp, -⟩ := Local.LocalInverseRoots.form (v := v) hf
  rw [Local.LocalInverseRoots.eq (β := β) ⟨_, fun _ => o, EpsilonFactors₂.Loc.has hf, fun _ => ho, by simpa using hp⟩] at h
  obtain ⟨l, p, l0, p0, ln, hx, hl⟩ := s_WhittakerRays_St_o4 k v f o ho hf
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  have q0 : 0 < q v := one_pos.trans hq
  obtain ⟨-, c, -⟩ := s_ComplexPlaces_signedRootCountBalance Unit Unit Finset.univ Finset.univ (q v) 1 1 (fun _ => l) (fun _ => p) (fun _ => α) hq (fun _ _ => ⟨one_pos, by simpa using l0, p0⟩)
    (fun _ _ => ⟨one_pos, h0⟩) fun z hz => by
    have n := norm_pos_iff.2 hz
    have z' : q v / conj z ≠ 0 := div_ne_zero (ofReal_ne_zero.2 q0.ne') (by simpa using hz)
    have nz : ‖q v / conj z‖ ^ 2 < q v ↔ q v < ‖z‖ ^ 2 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg q0.le, div_pow, div_lt_iff₀ (by positivity), sq, mul_lt_mul_iff_right₀ q0]
    have r := refl hf ho z hz
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, pow_one, Multiset.coe_count]
    rw [← hl z hz, ← h z hz, hp, hp, r]
    simp only [nz]
    rcases lt_trichotomy (‖z‖ ^ 2) (q v) with t | t | t
    · simp [hz, t, t.not_gt]
    · have : q v / conj z = z := by rw [div_eq_iff (by simpa using hz), mul_conj', ← t]; simp
      rw [this] at r
      simp [t]; omega
    · simp [z', t, t.not_gt]
  have e : (l : Multiset ℂ) = α := Multiset.ext.2 fun z => by
    by_cases hz : z = 0
    · rw [hz, Multiset.count_eq_zero.2 h0, Multiset.count_eq_zero.2 (by simpa using l0)]
    · simpa using c z hz
  exact ⟨l, hx (by rw [← hn, ← e]; rfl), e⟩

theorem count_geometric_telescope (Q x z : ℂ) (hQ : Q ≠ 0) (n : ℕ) : (((Multiset.range n).map (x * Q ^ ·)).count z : ℤ) - ((Multiset.range n).map (x * Q ^ ·)).count (z / Q) =
    (if z = x then 1 else 0) - if z = x * Q ^ n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Multiset.range_succ, Multiset.map_cons, Multiset.count_cons, div_eq_iff hQ, mul_assoc, ← pow_succ]
    push_cast
    linear_combination ih

theorem unit {w x : ℂ} {r : ℝ} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hr : 0 < r) (h : w = r * x) : w = x := by
  have := congrArg norm h
  rw [norm_mul, hw, hx, Complex.norm_of_nonneg hr.le, mul_one] at this
  rw [h, ← this]; simp

variable (hl : EpsilonFactors₂.Local k) (hi : EpsilonFactors₂.Iwahori k) (hf : Eigen f)
include hl hi hf
theorem epsilon_iwahori_exponents {l : List ℂ} (h : HasIwahoriExponents v f l) : ‖(EpsilonFactors₂.epsilonExponentAndRootNumber v f).2‖ = 1 ∧ ∃ d : ℕ, ∃ r > (0 : ℝ),
    (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 = r * (l : Multiset ℂ).prod ^ d * ((l : Multiset ℂ).map (-·)).prod / ((lr (FunctorialLifts₂.sat f) v).map (-·)).prod := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨d, hd, -⟩ := EpsilonFactors₂.Loc.dif (K := k)
  exact ⟨((hl f v hf _ _ _).2 ⟨rfl, rfl⟩).2.1, d v, by simpa using (hi f v l D _ h hD (hd D hD v)).2⟩

theorem good (c : (lr (FunctorialLifts₂.sat f) v).card = f.n) (p : (lr (FunctorialLifts₂.sat f) v).prod = 1) : (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 = 1 := by
  obtain ⟨o, β, ho, hp, -, x⟩ := Local.LocalInverseRoots.form (v := v) hf
  have e := Local.LocalInverseRoots.eq (β := β) ⟨_, fun _ => o, EpsilonFactors₂.Loc.has hf, fun _ => ho, by simpa using hp⟩
  obtain ⟨l, y, rfl⟩ := x (e ▸ c)
  obtain ⟨n, d, r, hr, h⟩ := epsilon_iwahori_exponents hl hi hf y
  rw [← e, p, one_pow, mul_div_assoc, div_self, mul_one] at h
  · exact unit n norm_one hr h
  · rw [Multiset.prod_map_neg, p]; simp

theorem bad {m : ℕ} {b : ℂ} (hn : f.n = m + 1) (hb : q v * b ^ 2 = 1) (e : lr (FunctorialLifts₂.sat f) v = {b ^ m}) : (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2 = (-√(q v) * b) ^ m := by
  have q0 : 0 < q v := two_pos.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  obtain ⟨t, ht, tq⟩ : ∃ t > (0 : ℝ), q v = t ^ 2 := ⟨_, Real.sqrt_pos.2 q0, (Real.sq_sqrt q0.le).symm⟩
  have t0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  obtain ⟨u, rfl⟩ : ∃ u, b = u / t := ⟨b * t, by field_simp⟩
  have u2 : u ^ 2 = 1 := by rw [tq] at hb; push_cast at hb; field_simp at hb; exact hb
  have u1 := mul_self_eq_one_iff.1 (sq u ▸ u2)
  have u0 : u ≠ 0 := by rintro rfl; simp at u2
  have uc : conj u = u := by rcases u1 with rfl | rfl <;> simp
  have um : u ^ m * u ^ m = 1 := by rw [← mul_pow, ← sq, u2, one_pow]
  obtain ⟨l, x, hx⟩ := exists_iwahori_exponents_eq (v := v) hf ((Multiset.range (m + 1)).map ((u / t) ^ m * (q v : ℂ) ^ ·)) (by simp [-Multiset.range_succ, u0, t0, q0.ne']) (by simp [hn]) fun z hz => by
    rw [count_geometric_telescope _ _ _ (ofReal_ne_zero.2 q0.ne'), e, Multiset.count_singleton, Multiset.count_singleton]
    have : q v / conj z = (u / t) ^ m ↔ z = (u / t) ^ m * (q v : ℂ) ^ (m + 1) := by
      rw [← (starRingEnd ℂ).injective.eq_iff, tq]
      simp only [map_div₀, conj_ofReal, conj_conj, map_pow, uc, div_pow]
      push_cast
      rw [div_eq_div_iff hz (pow_ne_zero _ t0), div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ t0)]
      refine ⟨fun h => ?_, fun h => mul_right_cancel₀ (pow_ne_zero m t0) ?_⟩
      · linear_combination -z * t ^ m * um - u ^ m * t ^ m * h
      · linear_combination -u ^ m * h - (t : ℂ) ^ 2 * t ^ m * t ^ m * um
    simp only [this]
    push_cast
    rfl
  obtain ⟨n, d, r, hr, h⟩ := epsilon_iwahori_exponents hl hi hf x
  obtain ⟨c, hc, pr⟩ : ∃ c > (0 : ℝ), (l : Multiset ℂ).prod = c := by
    refine ⟨(t⁻¹ ^ m) ^ (m + 1) * ∏ i ∈ .range (m + 1), q v ^ i, by positivity, ?_⟩
    have : (u ^ m) ^ (m + 1) = 1 := by rw [← pow_mul]; obtain ⟨j, hj⟩ := m.even_mul_succ_self; rw [hj, ← two_mul, pow_mul, u2, one_pow]
    rw [hx, ← Finset.range_val, ← Finset.prod_eq_multiset_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, div_eq_mul_inv, mul_pow, mul_pow, this]
    simp
  rw [Multiset.prod_map_neg, pr, e, hx] at h
  have s : (-(√(q v) : ℂ) * (u / t)) ^ m = (-1) ^ m * u ^ m := by rw [tq, Real.sqrt_sq ht.le, ← mul_pow]; congr 1; field_simp
  rw [s]
  refine unit (r := r * c ^ d * c * t ^ m) n (by rcases u1 with rfl | rfl <;> simp) (by positivity) (h.trans ?_)
  simp only [Multiset.card_map, Multiset.card_range, Multiset.map_singleton, Multiset.prod_singleton, div_pow]
  push_cast
  field_simp
  linear_combination -(-1) ^ m * r * c * c ^ d * um

end GeneralLinearForms.ClassicalNewforms.Auto
