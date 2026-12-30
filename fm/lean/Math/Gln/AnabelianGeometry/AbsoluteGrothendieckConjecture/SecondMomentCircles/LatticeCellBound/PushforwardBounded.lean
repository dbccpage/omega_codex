import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.FourierBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem a_ind_comap {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (Y : C(X, Z))
    {f : LocallyConstant Z ℂ_[p]} {S : Set Z} (hf : IsInd p f S) :
    IsInd p (LocallyConstant.comap Y f) (Y ⁻¹' S) := fun x => hf (Y x)

theorem rational_push_res {ι : Type} (μ : Dist p (Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (U : Set (Lat p ι)) (Y : C(Lat p ι, Lat p ι × Lat p ι)) (hR : Rat p μ) (hg : IsInd p g U) :
    Rat p (push p (res p μ g) Y) := by
  intro f S hf
  rw [base_push_apply, base_res_apply]
  exact hR _ _ (d_ind_mul hg (a_ind_comap Y hf))

theorem a_le_iff {a d : ℤ_[p]} {r : ℝ} (hd : ‖d‖ ≤ r) : ‖a + d‖ ≤ r ↔ ‖a‖ ≤ r := by
  constructor
  · intro h
    calc ‖a‖ = ‖(a + d) + (-d)‖ := by rw [add_neg_cancel_right]
      _ ≤ max ‖a + d‖ ‖-d‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ r := max_le h (by rwa [norm_neg])
  · intro h
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h hd)

theorem a_U2_mul {c a : ℤ_[p]} (hc : c ∈ U2 p) : c * a ∈ U2 p ↔ a ∈ U2 p := by
  have hc1 := U2_norm hc
  have e : c * a - 1 = c * (a - 1) + (c - 1) := by ring
  have hc2 : ‖c - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hc
  show ‖c * a - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) ↔ ‖a - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
  rw [e, a_le_iff hc2, norm_mul, hc1, one_mul]

theorem norm_eq_one_of_eigenforms_close {ι : Type} (K κ : ℕ) (hκ : 2 ≤ κ) (hκK : κ ≤ K)
    (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p]) (hγ : ‖γ - 1‖ ≤ InvPrimePow₂ p κ) (x : Lat p ι)
    (hx : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K) :
    ‖γ‖ = 1 ∧ ‖s x‖ = 1 ∧ ‖s' x‖ = 1 := by
  have hγ1 : ‖γ‖ = 1 := by
    have : ‖γ - 1‖ < ‖(1 : ℤ_[p])‖ := by
      rw [norm_one]; exact lt_of_le_of_lt hγ (prime_zpow_neg_lt_one κ (by omega))
    rw [ultrametric_norm_eq_of_norm_sub_lt this, norm_one]
  have hs'x : ‖s' x‖ = 1 := U2_norm hx.1
  have hsx : ‖s x‖ = 1 := by
    have : ‖s x - γ * s' x‖ < ‖γ * s' x‖ := by
      rw [norm_mul, hγ1, hs'x, one_mul]
      exact lt_of_le_of_lt hx.2 (prime_zpow_neg_lt_one K (by omega))
    rw [ultrametric_norm_eq_of_norm_sub_lt this, norm_mul, hγ1, hs'x, one_mul]
  exact ⟨hγ1, hsx, hs'x⟩

theorem stable_of_eigenforms_eigenprojectors {ι : Type} (K κ : ℕ) (hκ : 2 ≤ κ) (hκK : κ ≤ K)
    (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p]) (hγ : ‖γ - 1‖ ≤ InvPrimePow₂ p κ)
    (P P' : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (Y : C(Lat p ι, Lat p ι × Lat p ι))
    (hY : ∀ x, s' x ∈ U2 p → s x • (Y x).1 = P x ∧ s' x • (Y x).2 = P' x)
    (g : LocallyConstant (Lat p ι) ℂ_[p])
    (hg : IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K})
    (T : Lat p ι → Lat p ι) (c c' : ℤ_[p]) (hc : c ∈ U2 p) (hc' : c' ∈ U2 p)
    (hcc : ‖c - c'‖ ≤ InvPrimePow₂ p K)
    (hsT : ∀ x, s (T x) = c * s x) (hs'T : ∀ x, s' (T x) = c' * s' x)
    (hPT : ∀ x, P (T x) = c • P x) (hP'T : ∀ x, P' (T x) = c' • P' x)
    (f : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p]) (x : Lat p ι) :
    (g * LocallyConstant.comap Y f) (T x) = (g * LocallyConstant.comap Y f) x := by
  have hc1 := U2_norm hc
  have hc1' := U2_norm hc'
  have hγ1 : ‖γ‖ = 1 := by
    have : ‖γ - 1‖ < ‖(1 : ℤ_[p])‖ := by
      rw [norm_one]; exact lt_of_le_of_lt hγ (prime_zpow_neg_lt_one κ (by omega))
    rw [ultrametric_norm_eq_of_norm_sub_lt this, norm_one]
  have hmem : (s' (T x) ∈ U2 p ∧ ‖s (T x) - γ * s' (T x)‖ ≤ InvPrimePow₂ p K) ↔
      (s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K) := by
    rw [hsT, hs'T, a_U2_mul hc']
    apply and_congr_right
    intro _
    have e : c * s x - γ * (c' * s' x) = c * (s x - γ * s' x) + (c - c') * γ * s' x := by ring
    have hd : ‖(c - c') * γ * s' x‖ ≤ InvPrimePow₂ p K := by
      rw [norm_mul, norm_mul, hγ1, mul_one]
      exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hcc
    rw [e, a_le_iff hd, norm_mul, hc1, one_mul]
  show g (T x) * f (Y (T x)) = g x * f (Y x)
  by_cases hx : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K
  · have hTx := hmem.2 hx
    obtain ⟨-, hsx, hs'x⟩ := norm_eq_one_of_eigenforms_close K κ hκ hκK s s' γ hγ x hx
    have hne : c * s x ≠ 0 := by
      rw [← norm_pos_iff, norm_mul, hc1, hsx]; norm_num
    have hne' : c' * s' x ≠ 0 := by
      rw [← norm_pos_iff, norm_mul, hc1', hs'x]; norm_num
    obtain ⟨h1, h2⟩ := hY x hx.1
    obtain ⟨h3, h4⟩ := hY (T x) hTx.1
    rw [hsT, hPT, ← h1, smul_smul] at h3
    rw [hs'T, hP'T, ← h2, smul_smul] at h4
    have hYT : Y (T x) = Y x :=
      Prod.ext (smul_right_injective _ hne h3) (smul_right_injective _ hne' h4)
    rw [(hg _).1 hTx, (hg _).1 hx, hYT]
  · rw [(hg _).2 (fun h => hx (hmem.1 h)), (hg _).2 hx, zero_mul, zero_mul]

theorem apply_end_pow_eq_of_invariant {ι : Type} (F : LocallyConstant (Lat p ι) ℂ_[p])
    (Φ : Module.End ℤ_[p] (Lat p ι)) (h : ∀ x, F (Φ x) = F x) (n : ℕ) (x : Lat p ι) :
    F ((Φ ^ n) x) = F x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, h]

theorem a_pow_sub (hU1 : U1_Cut p) {u u' : ℤ_[p]} (hu : u ∈ U2 p) (hu' : u' ∈ U2 p)
    (K e : ℕ) (h : ‖u - u'‖ = InvPrimePow₂ p K) : ‖u ^ (p ^ e) - u' ^ (p ^ e)‖ = InvPrimePow₂ p (K + e) := by
  have hb1 : ‖u'‖ = 1 := U2_norm hu'
  have hbi : u' * u'.inv = 1 := PadicInt.mul_inv hb1
  set w := u * u'.inv with hwdef
  have hwu : w * u' = u := by
    rw [hwdef, mul_assoc, mul_comm u'.inv, hbi, mul_one]
  have hw : w ∈ U2 p := by
    show ‖u * u'.inv - 1‖ ≤ _
    have e : u * u'.inv - 1 = ((u - 1) - (u' - 1)) * u'.inv := by
      rw [sub_sub_sub_cancel_right, sub_mul, hbi]
    rw [e, norm_mul]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) ?_
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu ?_)
    rw [norm_neg]; exact hu'
  have hw1 : ‖w - 1‖ = ‖u - u'‖ := by
    have : u - u' = (w - 1) * u' := by rw [sub_mul, hwu, one_mul]
    rw [this, norm_mul, hb1, mul_one]
  have e2 : u ^ (p ^ e) - u' ^ (p ^ e) = (w ^ (p ^ e) - 1) * u' ^ (p ^ e) := by
    rw [← hwu, mul_pow]; ring
  rw [e2, norm_mul, norm_pow, hb1, one_pow, mul_one, hU1 w hw (p ^ e), hw1, h, Nat.cast_pow,
    PadicInt.norm_p_pow]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [InvPrimePow₂]
  rw [← zpow_add₀ hp0]
  congr 1
  push_cast
  ring

theorem pushforward_eigenprojector_bounded (hD2L : LocallyConstantHasLevel p) (hOB : LatticeOrbitBound p) (hUNI : AuxiliaryLinearStatement p) (hU1 : U1_Cut p)
    {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p])
    (Y : C(Lat p ι, Lat p ι × Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (hSU : ∀ v ∈ S, v ∈ U2 p) (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (hu : u ∈ S)
    (hu' : u' ∈ S) (huu : ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ))) (hκ : 2 ≤ κ) (hκK : κ ≤ K)
    (hs : ∀ x, s (Φ x) = u * s x) (hs' : ∀ x, s' (Φ x) = u' * s' x)
    (hO : HasOrderTwoGrowth p μ) (hI : Inv p μ Φ) (hSc : Sc p μ)
    (hY : ∀ x, s' x ∈ U2 p →
      s x • (Y x).1 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x ∧
      s' x • (Y x).2 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x)
    (hγ : ‖γ - 1‖ ≤ InvPrimePow₂ p κ)
    (hg : IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}) :
    ∃ R₀ : ℝ, BddInd p (push p (res p μ g) Y) R₀ := by
  obtain ⟨c, hc⟩ := hO
  obtain ⟨e, he⟩ := hUNI ι Φ S hSU hΦ
  have hPΦ : ∀ v ∈ S, ∀ x, aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) (Φ x) =
      v • aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) x := by
    intro v hv x
    have hcm := commute_aeval_of_commute₄ Φ Φ rfl ((∏ w ∈ S, (X - C w)) /ₘ (X - C v))
    rw [← apply_aeval_prod_divByMonic_eq_smul Φ S hΦ v hv x, ← Module.End.mul_apply, ← hcm]
    rfl
  set q := p ^ e with hq
  set Ψ := Φ ^ q with hΨdef
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ 2 with hb
  have hb1 : ‖b - 1‖ = InvPrimePow₂ p 2 := by
    rw [hb, add_sub_cancel_left, PadicInt.norm_p_pow]
  have hbU : b ∈ U2 p := (a_U2_iff b).2 hb1.le
  have hΨ : ∀ x i, ‖Ψ x i - x i‖ < 1 := fun x i => by
    have := he 0 x i
    rw [add_zero] at this
    exact lt_of_le_of_lt this (prime_zpow_neg_lt_one 1 le_rfl)
  have huU := hSU u hu
  have hu'U := hSU u' hu'
  let l : Fin 2 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := ![s, s']
  let uv : Fin 2 → ℤ_[p] := ![u ^ q, u' ^ q]
  have heig : ∀ j x, l j (Ψ x) = uv j * l j x := by
    intro j x
    fin_cases j
    · exact eigenform_end_pow_apply Φ s u hs q x
    · exact eigenform_end_pow_apply Φ s' u' hs' q x
  have hU2 : ∀ j, uv j ∈ U2 p := by
    intro j
    fin_cases j
    · exact pow_mem_principalUnits huU q
    · exact pow_mem_principalUnits hu'U q
  have hsep : ‖uv 0 - uv 1‖ = InvPrimePow₂ p (K + e) := a_pow_sub hU1 huU hu'U K e huu
  have hIΨ : Inv p μ Ψ := invariant_end_pow μ Φ hI q
  have hIb : Inv p μ (fun x => b • x) := hSc b hbU
  refine ⟨(p : ℝ) ^ c * (p : ℝ) ^ (2 * (0 + (K + e) + 2)), ?_⟩
  intro f T hf
  rw [base_push_apply, base_res_apply]
  have hFb : ∀ x, (g * LocallyConstant.comap Y f) (b • x) = (g * LocallyConstant.comap Y f) x :=
    fun x => stable_of_eigenforms_eigenprojectors K κ hκ hκK s s' γ hγ _ _ Y hY g hg (fun x => b • x) b b hbU hbU
      (by rw [sub_self, norm_zero]; exact (invPrimePow_pos K).le)
      (fun x => by rw [map_smul, smul_eq_mul]) (fun x => by rw [map_smul, smul_eq_mul])
      (fun x => map_smul _ _ _) (fun x => map_smul _ _ _) f x
  have hFΦ : ∀ x, (g * LocallyConstant.comap Y f) (Φ x) = (g * LocallyConstant.comap Y f) x :=
    fun x => stable_of_eigenforms_eigenprojectors K κ hκ hκK s s' γ hγ _ _ Y hY g hg Φ u u' huU hu'U (le_of_eq huu)
      hs hs' (hPΦ u hu) (hPΦ u' hu') f x
  have hFΨ : ∀ x, (g * LocallyConstant.comap Y f) (Ψ x) = (g * LocallyConstant.comap Y f) x :=
    apply_end_pow_eq_of_invariant _ Φ hFΦ q
  have hF1 : ∀ x, ‖(g * LocallyConstant.comap Y f) x‖ ≤ 1 := fun x => by
    show ‖g x * f (Y x)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (d_ind_norm_le hg x) (norm_nonneg _) (d_ind_norm_le hf (Y x))
  obtain ⟨n0, hn0⟩ := hD2L ι ℂ_[p] (g * LocallyConstant.comap Y f)
  have hlev : Lev p (g * LocallyConstant.comap Y f) (n0 + 1) := d_lev_mono hn0 (Nat.le_succ n0)
  have hsupp : ∀ x, (g * LocallyConstant.comap Y f) x ≠ 0 →
      (∀ j, InvPrimePow₂ p 0 ≤ ‖l j x‖) ∧ ∀ g', IsInd p g' (cell p (n0 + 1) x) →
        ‖μ g'‖ ≤ (p : ℝ) ^ (2 * (n0 + 1) + c) := by
    intro x hx
    refine ⟨?_, fun g' hg' => hc (n0 + 1) x g' hg'⟩
    have hgx : s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K := by
      by_contra hn
      apply hx
      show g x * f (Y x) = 0
      rw [(hg x).2 hn, zero_mul]
    obtain ⟨-, hsx, hs'x⟩ := norm_eq_one_of_eigenforms_close K κ hκ hκK s s' γ hγ x hgx
    have hP0 : InvPrimePow₂ p 0 = 1 := by simp [InvPrimePow₂]
    intro j
    fin_cases j
    · show InvPrimePow₂ p 0 ≤ ‖s x‖
      rw [hsx, hP0]
    · show InvPrimePow₂ p 0 ≤ ‖s' x‖
      rw [hs'x, hP0]
  have hOBr := hOB ι μ b 2 Ψ l uv (K + e) (n0 + 1) 0 ((p : ℝ) ^ (2 * (n0 + 1) + c))
    (g * LocallyConstant.comap Y f) hbU hb1 hΨ hIb hIΨ heig hU2 hsep hlev hFb hFΨ hF1 hsupp
    (Nat.succ_pos n0) (by positivity)
  have hpos : (p : ℝ) ^ (2 * (n0 + 1)) ≠ 0 := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  calc _ ≤ _ := hOBr
    _ = _ := by rw [pow_add]; field_simp

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
