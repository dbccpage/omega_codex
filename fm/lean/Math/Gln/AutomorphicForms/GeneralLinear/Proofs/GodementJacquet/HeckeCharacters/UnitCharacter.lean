import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeCharacters.AvoidingRoots
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.IdeleLemmas

open scoped BigOperators Classical
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Complex

noncomputable section
namespace GeneralLinearForms.GodementJacquet.MixedEmbeddingComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (placeCoord_mul placeCoord_one archCharacter_mul archCharacter_one)

variable {k : Type} [Field k] [NumberField k]

theorem cz_mixedEmbedding (w : InfinitePlace k) (x : k) : cz w (mixedEmbedding k x) = w.embedding x := by
  by_cases h : w.IsReal
  · rw [cz, dif_pos h]
    exact InfinitePlace.embedding_of_isReal_apply h x
  · rw [cz, dif_neg h]
    rfl

theorem norm_component_mixedEmbedding (w : InfinitePlace k) (x : k) : ‖cz w (mixedEmbedding k x)‖ = w x := by
  rw [cz_mixedEmbedding, InfinitePlace.norm_embedding_eq]

theorem norm_component_mixedEmbedding_ne_zero (w : InfinitePlace k) {x : k} (hx : x ≠ 0) : ‖cz w (mixedEmbedding k x)‖ ≠ 0 := by
  rw [norm_component_mixedEmbedding]; exact (map_ne_zero w).2 hx

theorem norm_om_mixedEmbedding (m : InfinitePlace k → ℕ) {x : k} (hx : x ≠ 0) : ‖om m (mixedEmbedding k x)‖ = 1 := by
  unfold om
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, norm_norm, div_self (norm_component_mixedEmbedding_ne_zero w hx), one_pow]

theorem ag_mixedEmbedding_mul (m : ℕ) (t : InfinitePlace k → ℝ) {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    ag m t (mixedEmbedding k (x * y)) = ag m t (mixedEmbedding k x) * ag m t (mixedEmbedding k y) := by
  unfold ag
  have e : (∑ w, t w * w.mult * Real.log ‖cz w (mixedEmbedding k (x * y))‖) =
      (∑ w, t w * w.mult * Real.log ‖cz w (mixedEmbedding k x)‖) + ∑ w, t w * w.mult * Real.log ‖cz w (mixedEmbedding k y)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, placeCoord_mul, norm_mul, Real.log_mul (norm_component_mixedEmbedding_ne_zero w hx) (norm_component_mixedEmbedding_ne_zero w hy)]; ring
  rw [e, map_mul, archCharacter_mul, ofReal_add, mul_add, Complex.exp_add]; ring

theorem u_ne (u : (𝓞 k)ˣ) : ((u : 𝓞 k) : k) ≠ 0 := by
  simp

def X (m : ℕ) (t : InfinitePlace k → ℝ) : (𝓞 k)ˣ →* ℂ where
  toFun u := ag m t (mixedEmbedding k ((u : 𝓞 k) : k))
  map_one' := by
    show ag m t (mixedEmbedding k (((1 : (𝓞 k)ˣ) : 𝓞 k) : k)) = 1
    simp [ag, archCharacter_one, placeCoord_one]
  map_mul' u v := by
    show ag m t (mixedEmbedding k (((u * v : (𝓞 k)ˣ) : 𝓞 k) : k)) = _
    have e : (((u * v : (𝓞 k)ˣ) : 𝓞 k) : k) = ((u : 𝓞 k) : k) * ((v : 𝓞 k) : k) := by simp
    rw [e]
    exact ag_mixedEmbedding_mul m t (u_ne u) (u_ne v)

def pw (w : InfinitePlace k) : logSpace k →ₗ[ℝ] ℝ := if h : w = w₀ then 0 else LinearMap.proj ⟨w, h⟩

theorem placeWeight_single (w v : InfinitePlace k) (hv : v ≠ w₀) :
    pw w (Pi.single (⟨v, hv⟩ : {w : InfinitePlace k // w ≠ w₀}) (1 : ℝ)) = if w = v then 1 else 0 := by
  unfold pw
  by_cases h : w = w₀
  · rw [dif_pos h, if_neg (fun e : w = v => hv (e.symm.trans h))]; rfl
  · rw [dif_neg h]
    show (Pi.single (⟨v, hv⟩ : {w : InfinitePlace k // w ≠ w₀}) (1 : ℝ) : _ → ℝ) ⟨w, h⟩ = _
    rw [Pi.single_apply]
    simp only [Subtype.mk.injEq]

theorem E_eq (s : logSpace k) (u : (𝓞 k)ˣ) :
    ∑ w : InfinitePlace k, pw w s * w.mult * Real.log ‖cz w (mixedEmbedding k ((u : 𝓞 k) : k))‖ =
      ∑ i, s i * logEmbedding k (Additive.ofMul u) i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have h0 : pw (w₀ : InfinitePlace k) s = 0 := by unfold pw; rw [dif_pos rfl]; rfl
  rw [h0, zero_mul, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : pw w.1 s = s w := by unfold pw; rw [dif_neg w.2]; rfl
  rw [h1, logEmbedding_component, norm_component_mixedEmbedding, mul_assoc]

theorem X_tors (t : InfinitePlace k → ℝ) (ζ : torsion k) : X (torsionOrder k) t (ζ : (𝓞 k)ˣ) = 1 := by
  have hn : ∀ w : InfinitePlace k, w (((ζ : (𝓞 k)ˣ) : 𝓞 k) : k) = 1 := fun w => (mem_torsion k).1 ζ.2 w
  have hp : ((((ζ : (𝓞 k)ˣ) : 𝓞 k) : k)) ^ torsionOrder k = 1 := by
    have h1 : ζ ^ torsionOrder k = 1 := pow_card_eq_one'
    have h2 : ((ζ : (𝓞 k)ˣ)) ^ torsionOrder k = 1 := by exact_mod_cast congrArg Subtype.val h1
    have h3 := congrArg (fun u : (𝓞 k)ˣ => ((u : 𝓞 k) : k)) h2
    simpa using h3
  show ag _ t (mixedEmbedding k _) = 1
  unfold ag om
  have e1 : ∀ w : InfinitePlace k, (cz w (mixedEmbedding k (((ζ : (𝓞 k)ˣ) : 𝓞 k) : k)) /
      ‖cz w (mixedEmbedding k (((ζ : (𝓞 k)ˣ) : 𝓞 k) : k))‖) ^ (2 * torsionOrder k) = 1 := by
    intro w
    rw [norm_component_mixedEmbedding, hn, ofReal_one, div_one, cz_mixedEmbedding, mul_comm, pow_mul, ← map_pow, hp, map_one, one_pow]
  rw [Finset.prod_eq_one fun w _ => e1 w, one_mul]
  have e2 : (∑ w : InfinitePlace k, t w * w.mult * Real.log ‖cz w (mixedEmbedding k (((ζ : (𝓞 k)ˣ) : 𝓞 k) : k))‖) = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [norm_component_mixedEmbedding, hn, Real.log_one, mul_zero]
  rw [e2]; simp

theorem main : ExistsGenericCharacterTrivialOnUnits := by
  intro k _ _
  let B : Module.Basis (Fin (NumberField.Units.rank k)) ℝ (logSpace k) :=
    (basisUnitLattice k).ofZLatticeBasis ℝ (unitLattice k)
  let α : Fin (NumberField.Units.rank k) → ℂ := fun j =>
    om (fun _ => 2 * torsionOrder k) (mixedEmbedding k (((fundSystem k j : (𝓞 k)ˣ) : 𝓞 k) : k))
  let l : {p : InfinitePlace k × InfinitePlace k × InfinitePlace k // p.2.1 ≠ p.1} → logSpace k →ₗ[ℝ] ℝ :=
    fun p => pw p.1.2.1 + pw p.1.2.2 - (2 : ℝ) • pw p.1.1
  have hl : ∀ p, l p ≠ 0 := by
    rintro ⟨⟨w, w', w''⟩, hne⟩ h0
    have hne' : w' ≠ w := hne
    by_cases hw : w = w₀
    · have hw' : w' ≠ w₀ := fun e => hne' (e.trans hw.symm)
      have h1 := congrArg (fun L : logSpace k →ₗ[ℝ] ℝ => L (Pi.single (⟨w', hw'⟩ : {w : InfinitePlace k // w ≠ w₀}) (1 : ℝ))) h0
      simp only [l, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, placeWeight_single, LinearMap.zero_apply,
        if_neg hne'.symm, if_true, smul_eq_mul, mul_zero, sub_zero] at h1
      split_ifs at h1 <;> norm_num at h1
    · have h1 := congrArg (fun L : logSpace k →ₗ[ℝ] ℝ => L (Pi.single (⟨w, hw⟩ : {w : InfinitePlace k // w ≠ w₀}) (1 : ℝ))) h0
      simp only [l, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, placeWeight_single, LinearMap.zero_apply,
        if_neg hne', if_true, smul_eq_mul, mul_one, zero_add] at h1
      split_ifs at h1 <;> norm_num at h1
  obtain ⟨s, hs, hB⟩ := pick B (fun j => -arg (α j)) l hl
  refine ⟨torsionOrder k, fun w => pw w s, torsionOrder_pos k, fun w w' w'' h => ?_, fun u => ?_⟩
  · by_contra hne
    refine hs ⟨(w, w', w''), hne⟩ ?_
    simp only [l, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  · have hf : ∀ j, X (torsionOrder k) (fun w => pw w s) (fundSystem k j) = 1 := by
      intro j
      obtain ⟨n, hn⟩ := hB j
      show ag _ _ (mixedEmbedding k _) = 1
      unfold ag
      rw [E_eq s, logEmbedding_fundSystem]
      have e1 : ∑ i, s i * ((basisUnitLattice k j : unitLattice k) : logSpace k) i = -arg (α j) + 2 * Real.pi * n := by
        rw [← hn]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Module.Basis.ofZLatticeBasis_apply]
      rw [e1]
      have e2 : α j = Complex.exp (arg (α j) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I (α j)
        rw [norm_om_mixedEmbedding _ (u_ne _), ofReal_one, one_mul] at this
        exact this.symm
      show α j * _ = 1
      generalize arg (α j) = a at e2 ⊢
      rw [e2, ← Complex.exp_add]
      have e4 : (a : ℂ) * I + I * ((-a + 2 * Real.pi * n : ℝ) : ℂ) = n * (2 * Real.pi * I) := by
        push_cast; ring
      rw [e4, Complex.exp_int_mul_two_pi_mul_I]
    obtain ⟨⟨ζ, e⟩, hu, -⟩ := exist_unique_eq_mul_prod k u
    show X (torsionOrder k) (fun w => pw w s) u = 1
    rw [hu, map_mul, X_tors, one_mul, map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_zpow, hf, one_zpow]

end GeneralLinearForms.GodementJacquet.MixedEmbeddingComponents
