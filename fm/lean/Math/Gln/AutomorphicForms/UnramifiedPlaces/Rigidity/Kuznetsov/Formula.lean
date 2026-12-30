import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.AdelicLemmas

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (Bump zInf FarRight)
variable {n r d : ℕ}

theorem scale {S : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {f f' : Fn (r + 1)} {J J' : ℂ → ℂ} (h : Cont (zI S K c f) J) (h' : Cont (zI S K c f') J') {a : ℂ}
    (e : f' = a • f) {s : ℂ} (hs : 1 < s.re) : J' s = a * J s :=
  Cont.uniq h' (Cont.smul h a fun _ => by rw [e, zetaIntegral_smul]) hs
theorem size_pos (z : Fin d → ℂ) : 0 < size z := by unfold size; positivity
theorem nrm_nonneg (f : Fn n) : 0 ≤ nrm f := Real.sqrt_nonneg _
theorem nrm_bdd (H : HilbertSpaceProperties n) (L : ℝ) : ∃ B, ∀ f : Fn n, (∀ g, ‖f g‖ ≤ L) → nrm f ≤ B := by
  have := H.fin
  refine ⟨√(L ^ 2 * (slabMeasure n).real Set.univ), fun f h => Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)⟩
  refine norm_integral_le_of_norm_le_const (f := fun g => ‖f g‖ ^ 2) (.of_forall fun g => ?_)
  rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (h g) 2
theorem num {a ν B x y j : ℝ} (ν0 : 0 ≤ ν) (hν : ν ≤ Real.exp y * B) (h : |a| * B ≤ Real.exp j) : a * (Real.exp x * ν) ≤ Real.exp (j + x + y) := by
  calc a * (Real.exp x * ν) ≤ |a| * (Real.exp x * (Real.exp y * B)) := mul_le_mul (le_abs_self a) (by gcongr) (by positivity) (abs_nonneg a)
    _ = |a| * B * Real.exp x * Real.exp y := by ring
    _ ≤ _ := by rw [Real.exp_add, Real.exp_add]; gcongr

theorem moments {S : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {z : Class (r + 1) → Fin d → ℂ} (hz : Capelli z) {ι : Type} {φ : ι → Class (r + 1) → Fn (r + 1)} {M : ι → ℝ}
    (hφ : ∀ i (σ : Class (r + 1)), σ.Has (φ i σ))
    (hK : ∀ β, Bump β → ∃ C : ℝ, ∀ i, ∃ J : Class (r + 1) → ℂ → ℂ, (∀ σ, Cont (zI S K c (sm β (φ i σ))) (J σ)) ∧
      ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ F : Finset (Class (r + 1)), ∑ σ ∈ F, ‖J σ s‖ ≤ C * M i) :
    ∀ (N : ℕ) β, Bump β → ∃ C : ℝ, ∀ i (J : Class (r + 1) → ℂ → ℂ), (∀ σ, Cont (zI S K c (sm β (φ i σ))) (J σ)) →
      ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ F : Finset (Class (r + 1)), ∑ σ ∈ F, ‖J σ s‖ * size (z σ) ^ N ≤ C * M i
  | 0, β, hβ => by
    obtain ⟨C, h⟩ := hK β hβ
    refine ⟨C, fun i J hJ s hs F => ?_⟩
    obtain ⟨J', h1, h2⟩ := h i
    exact (Finset.sum_congr rfl fun σ _ => by rw [pow_zero, mul_one, Cont.uniq (hJ σ) (h1 σ) hs.1]).trans_le (h2 s hs F)
  | N + 1, β, hβ => by
    obtain ⟨C, h⟩ := moments hz hφ hK N β hβ
    choose β' b1 _ b3 using fun l => hz β l hβ
    choose C' h' using fun l => moments hz hφ hK N (β' l) (b1 l)
    refine ⟨C + ∑ l, C' l, fun i J hJ s hs F => ?_⟩
    have e (σ) : ‖J σ s‖ * size (z σ) ^ (N + 1) = ‖J σ s‖ * size (z σ) ^ N + ∑ l, ‖z σ l * J σ s‖ * size (z σ) ^ N := by
      simp only [norm_mul, ← Finset.sum_mul]
      rw [pow_succ, show ∑ l, ‖z σ l‖ = size (z σ) - 1 by rw [size]; ring]; ring
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm, add_mul, Finset.sum_mul]
    exact add_le_add (h i J hJ s hs F) (Finset.sum_le_sum fun l _ =>
      h' l i (fun σ s => z σ l * J σ s) (fun σ => Cont.smul (hJ σ) _ fun _ => by rw [b3 l σ _ (hφ i σ), zetaIntegral_smul]) s hs F)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions KuznetsovSpectralSide
open GeneralLinearForms.WhittakerRays (act)

theorem s_trace (hil : HilbertPeterssonConvolutionStatement) (dec : St_dec) (proj : St_proj) (ser : St_series) (maj : St_major) (main : St_main) (fac : St_factor)
    (kuz : St_kuznetsov) : St_trace := by
  intro r hr
  obtain ⟨S₁, h₁⟩ := fac r hr
  refine ⟨S₁, fun S hS c 𝒯 P f π d z hc hG hP hf hπ hz => ?_⟩
  obtain ⟨m₁, L, hser⟩ := ser r hr S P f hf
  filter_upwards [eventually_ge_atTop m₁] with m₀ hm w hw hne
  obtain ⟨D, hD⟩ := h₁ S hS c hc w hw
  obtain ⟨C₁, hK⟩ := kuz r hr S c hc w hw D hD
  obtain ⟨ε, ε0, hM⟩ := maj r hr S P 𝒯 f hP hf
  obtain ⟨β₀, β, K, C, n₀, n₁, hT⟩ := main r hr S c P f π hc hf hπ w hw hne ε ε0
  obtain ⟨Cg, hG⟩ := hG
  obtain ⟨Cl, hl⟩ := hD.log
  have H := hil (r + 1) (by omega)
  have De := dec (r + 1) (by omega)
  obtain ⟨T, hT⟩ := hT.choice
  choose φ hφ using fun j => proj (r + 1) (by omega) (series w (2 * j) f) β₀ (hser w hw _).1 (hser w hw _).2.1 (hser w hw _).2.2.1 n₀.1
  obtain ⟨Ψ, eΨ⟩ : ∃ Ψ : ℕ → Fn (r + 1), ∀ j, Ψ j = blockAction w (T j) (sm β₀ (series w (2 * j) f)) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, eψ⟩ : ∃ ψ : ℕ → Class (r + 1) → Fn (r + 1), ∀ j, ψ j = fun σ => blockAction w (T j) (φ j σ) := ⟨_, fun _ => rfl⟩
  have dΨ j : Dec (Ψ j) (ψ j) := by rw [eΨ, eψ]; exact (De _ _ (hφ j)).fin _
  have lΨ j (h : Shift j (T j)) : Level S m₀ w (4 * j) (Ψ j) := by
    have l := level_map' (level_mono (hser w hw (2 * j)).2.2.2.1 hm le_rfl) fun v U => fixedAt_smoothing H n₀.1
    rw [eΨ]; exact level_map hw l (fun v e U => fixedAt_actAt_of_ne e _) (fixedAt_principalCongruence_shift h l.2.1)
  have lψ j (h : Shift j (T j)) σ : Level S m₀ w (4 * j) (ψ j σ) := level_map' (lΨ j h) fun v U e => (De _ _ (dΨ j)).fix v U e σ
  obtain ⟨B, B0, nΨ⟩ : ∃ B, 0 ≤ B ∧ ∀ j, nrm (Ψ j) ≤ mass (T j) * B := by
    obtain ⟨B, hB⟩ := nrm_bdd H L
    obtain ⟨Ω, L₀, -, O⟩ := exists_isAdmissibleOperator_smoothing H n₀.1
    refine ⟨|L₀| * |B|, by positivity, fun j => ?_⟩
    rw [eΨ]
    refine ((H.op _ _ _ (H.opAct _)).nrm_le _ (De _ _ (hφ j)).fa).trans ?_
    rw [mass_map (jFin_inj w), mass_map up_inj]
    exact mul_le_mul_of_nonneg_left ((O.nrm_le _ (hser w hw _).1).trans (mul_le_mul (le_abs_self _)
      ((hB _ (hser w hw _).2.2.2.2.2).trans (le_abs_self _)) (nrm_nonneg _) (abs_nonneg _))) (mass_nonneg _)
  have mom := moments (S := S) (K := K) (c := only w c) hz (ι := {j // 1 ≤ j ∧ Shift j (T j)}) (φ := fun j => ψ j)
    (M := fun j => Real.exp (C₁ * (4 * j.1 : ℕ)) * nrm (Ψ j)) (fun j => (dΨ j).1) fun β hβ => (hK K β m₀ hβ).imp fun C h j =>
      (h (4 * j.1) (by have := j.2.1; omega) _ _ (dΨ j) (lΨ j j.2.2)).imp fun J e => ⟨e.1, fun s hs F => (e.2.2 s hs F).trans_eq (mul_assoc _ _ _)⟩
  have hJ : ∀ᶠ j : ℕ in atTop, ∃ J : Class (r + 1) → ℂ → ℂ, ∀ σ, Cont (zI S K (only w c) (sm β (ψ j σ))) (J σ) := by
    obtain ⟨C₀, h₀⟩ := hK K β m₀ n₁.1
    filter_upwards [hT, eventually_ge_atTop 1] with j h j1
    exact (h₀ (4 * j) (by omega) _ _ (dΨ j) (lΨ j h.1)).imp fun _ e => e.1
  obtain ⟨J, hJ⟩ := hJ.choice
  have occ : ∀ᶠ j : ℕ in atTop, ∀ s : ℝ, 1 < s → ∀ σ, J j σ s ≠ 0 → ∀ m, 4 * j ≤ m → ClassOccurs S m₀ w m σ := by
    filter_upwards [hT, hJ] with j h e s hs σ z m hm
    have nz : ψ j σ ≠ 0 := fun y => z ((scale (e σ) (e σ) (a := 0) (by rw [← smoothing_smul₃, y, smul_zero]) hs).trans (zero_mul _))
    have l := level_mono (lψ j h.1 σ) le_rfl hm
    have a := (dΨ j).1 σ
    exact ⟨⟨_, nz, a, l.2.2⟩, fun v hv => ⟨_, nz, a, l.1 v hv⟩, _, nz, a, l.2.1⟩
  have c1 := Nat.le_ceil C₁
  generalize ⌈C₁⌉₊ = C₂ at c1
  refine ⟨C + 4 * C₂ + Cg + 4, fun j s σ => D σ s * J j σ s, ?_, fun N => ?_, ?_, fun I V A hV => ?_⟩
  · filter_upwards [occ] with j h s hs σ e
    exact h s hs.1 σ (right_ne_zero_of_mul e) _ (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨CN, hN⟩ := mom N β n₁.1
    filter_upwards [occ, hT, hJ, eventually_ge_atTop 1, ev_exp (|Real.exp Cl * CN| * B)] with j h t e j1 x s hs F
    have a := mul_le_mul_of_nonneg_left (hN ⟨j, j1, t.1⟩ _ e s hs F) (Real.exp_pos Cl).le
    rw [Finset.mul_sum, ← mul_assoc] at a
    refine (Finset.sum_le_sum fun σ _ => ?_).trans (a.trans ((num (nrm_nonneg _) ((nΨ j).trans (mul_le_mul_of_nonneg_right t.2.1 B0)) x).trans
      (Real.exp_le_exp.2 ?_)))
    · by_cases y : J j σ s = 0
      · simp [y]
      obtain ⟨d0, d1⟩ := hl σ (h s hs.1 σ y _ le_rfl).1 s hs
      have := (size_pos (z σ)).le
      rw [norm_mul, mul_right_comm ‖D σ s‖, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Real.exp_log (norm_pos_iff.2 d0), ← Real.exp_add]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans d1)
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      have : (0 : ℝ) ≤ Cg := Cg.cast_nonneg
      push_cast; nlinarith
  · filter_upwards [occ, hT, hJ, ev_nat Cl] with j h t e x s hs
    obtain ⟨J', a, b⟩ := t.2.2 _ (hφ j)
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have k : (C + 1 : ℝ) * j ≤ (C + 4 * C₂ + Cg + 4 : ℕ) * j := mul_le_mul_of_nonneg_right (by exact_mod_cast by omega) j0
    have s1 : s ≤ 1 + Real.exp (-(C * j)) := hs.2.trans (by gcongr; omega)
    have s2 : s ≤ 2 := s1.trans (by
      have : Real.exp (-(C * j)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      linarith)
    have b := b s ⟨hs.1, s1⟩
    have e := e π
    rw [eψ] at e
    rw [Cont.uniq a e hs.1] at b
    obtain ⟨d0, d1⟩ := hl π (h s hs.1 π (norm_pos_iff.1 ((Real.exp_pos _).trans_le b)) _ le_rfl).1 s ⟨hs.1, s2⟩
    rw [norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    rw [← Real.exp_log (norm_pos_iff.2 d0), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 d1).1])
  · obtain ⟨β', b1, b2, b3⟩ := capelli_list hz n₁.1 I
    obtain ⟨μ, μ1, μ2⟩ := hecke_list (r := r) (insert w S) V hV
    obtain ⟨R, Cm, hM⟩ := hM β₀ β' n₀ ⟨b1, fun x hx => n₁.2 x (b2 hx)⟩ w hw μ μ1
    have lq : 0 < Real.log (q w) := Real.log_pos (q_one w)
    obtain ⟨A', eA⟩ : ∃ A', A' * Real.log (q w) = A + C + 1 := ⟨_, div_mul_cancel₀ _ lq.ne'⟩
    obtain ⟨Ca, hG⟩ := hG K R A'
    obtain ⟨C₀, h₀⟩ := hK K β' m₀ b1
    filter_upwards [hT, hJ, eventually_ge_atTop 1, ev_nat (Cm / Real.log (q w)), ev_exp (|Ca * Cm * Real.exp (A' * Cm)| * 1)] with j t e j1 x y s hs
    have d' := (De _ _ (dΨ j)).fin μ
    have eμ σ := μ2 σ _ ((dΨ j).1 σ) (lψ j t.1 σ).2.2
    obtain ⟨J', a, b, -⟩ := h₀ (4 * j) (by omega) _ _ d' (level_dec d' fun σ => by
      rw [eμ]; exact level_map' (lψ j t.1 σ) fun v U => fixedAt_smul _)
    have arc := hM j _ t.1
    rw [← eΨ] at arc
    obtain ⟨Λ, l1, l2⟩ := hG _ (sub_nonneg.2 ((div_le_iff₀ lq).1 x)) _ _ (De _ _ ((De _ _ d').inf β' b1)).fa.toAu arc
    have E σ : (I.map (z σ)).prod * (V.map σ.tr).prod * (D σ s * J j σ s) = D σ s * J' σ s := by
      have k : sm β' (act μ (ψ j σ)) = ((I.map (z σ)).prod * (V.map σ.tr).prod) • sm β (ψ j σ) := by
        rw [b3 σ (act μ (ψ j σ)) (d'.1 σ), eμ σ, smoothing_smul₃, smul_smul]
      rw [scale (e σ) (a σ) k (s := s) hs.1]; ring
    have u := Cont.uniq b l1 (s := s) hs.1
    rw [tsum_congr E, u]
    refine (l2 s hs).trans ?_
    have s1 : 1 ≤ (s - 1)⁻¹ := (one_le_inv₀ (sub_pos.2 hs.1)).2 (by linarith [hs.2])
    have k := num (x := -((A + C + 1) * j)) (mass_nonneg _) (t.2.1.trans_eq (mul_one _).symm) y
    rw [ofReal_re, show -(A' * (j * Real.log (q w) - Cm)) = A' * Cm + -((A + C + 1) * j) by rw [← eA]; ring, Real.exp_add]
    calc _ = (s - 1)⁻¹ ^ Cg * (Ca * Cm * Real.exp (A' * Cm) * (Real.exp (-((A + C + 1) * j)) * mass (T j))) := by ring
      _ ≤ (s - 1)⁻¹ ^ Cg * Real.exp (-(A * j)) := mul_le_mul_of_nonneg_left (k.trans_eq (by congr 1; ring)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s1 (by omega)) (Real.exp_pos _).le

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
