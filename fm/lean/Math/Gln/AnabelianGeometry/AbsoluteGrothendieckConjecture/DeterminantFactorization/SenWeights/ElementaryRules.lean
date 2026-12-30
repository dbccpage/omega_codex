import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_add₂ (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b :=
  smul_add (σ : padicAbsGaloisGroup p) a b

theorem padicInertia_smul_sub₂ (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b :=
  smul_sub (σ : padicAbsGaloisGroup p) a b

theorem inertia_smul_mul₇ (σ : padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b :=
  smul_mul' (σ : padicAbsGaloisGroup p) a b

theorem hasSenWeight_zero : HasSenWeight p (fun _ => 0) 0 := by
  refine ⟨⊤, 0, isOpen_univ, fun σ _ => ?_⟩
  have h : σ • (0 : ℂ_[p]) = 0 := smul_zero (σ : padicAbsGaloisGroup p)
  beta_reduce
  rw [h]
  ring

theorem hasSenWeight_congr_of_eqOn_open (f g : padicInertiaSubgroup p → ℂ_[p]) (γ : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hfg : ∀ σ ∈ H, f σ = g σ) (hf : HasSenWeight p f γ) : HasSenWeight p g γ := by
  obtain ⟨H', v, hH', hv⟩ := hf
  refine ⟨H ⊓ H', v, hH.inter hH', fun σ hσ => ?_⟩
  rw [← hfg σ hσ.1]
  exact hv σ hσ.2

theorem hasSenWeight_add {f g : padicInertiaSubgroup p → ℂ_[p]} {γ δ : ℂ_[p]} (hf : HasSenWeight p f γ) (hg : HasSenWeight p g δ) :
    HasSenWeight p (fun σ => f σ + g σ) (γ + δ) := by
  obtain ⟨H1, v1, hH1, hv1⟩ := hf
  obtain ⟨H2, v2, hH2, hv2⟩ := hg
  refine ⟨H1 ⊓ H2, v1 + v2, hH1.inter hH2, fun σ hσ => ?_⟩
  beta_reduce
  rw [inertia_smul_add₂]
  linear_combination hv1 σ hσ.1 + hv2 σ hσ.2

theorem hasSenWeight_sub {f g : padicInertiaSubgroup p → ℂ_[p]} {γ δ : ℂ_[p]} (hf : HasSenWeight p f γ) (hg : HasSenWeight p g δ) :
    HasSenWeight p (fun σ => f σ - g σ) (γ - δ) := by
  obtain ⟨H1, v1, hH1, hv1⟩ := hf
  obtain ⟨H2, v2, hH2, hv2⟩ := hg
  refine ⟨H1 ⊓ H2, v1 - v2, hH1.inter hH2, fun σ hσ => ?_⟩
  beta_reduce
  rw [padicInertia_smul_sub₂]
  linear_combination hv1 σ hσ.1 - hv2 σ hσ.2

theorem hasSenWeight_sum {ι : Type} (s : Finset ι) (f : ι → padicInertiaSubgroup p → ℂ_[p]) (γ : ι → ℂ_[p])
    (hs : ∀ i ∈ s, HasSenWeight p (f i) (γ i)) : HasSenWeight p (fun σ => ∑ i ∈ s, f i σ) (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasSenWeight_zero : HasSenWeight p (fun _ => 0) 0)
  | insert a s ha ih =>
    have h := hasSenWeight_add (hs a (Finset.mem_insert_self a s))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h

theorem hasSenWeight_const_mul (f : padicInertiaSubgroup p → ℂ_[p]) (γ r : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hr : ∀ σ ∈ H, σ • r = r) (hf : HasSenWeight p f γ) :
    HasSenWeight p (fun σ => r * f σ) (r * γ) := by
  obtain ⟨H', v, hH', hv⟩ := hf
  refine ⟨H ⊓ H', r * v, hH.inter hH', fun σ hσ => ?_⟩
  beta_reduce
  rw [inertia_smul_mul₇, hr σ hσ.1]
  linear_combination r * hv σ hσ.2

theorem exists_open_fixing_rootsOfUnity (n : ℕ) (a : ℤ_[p]) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    ∀ σ ∈ H, (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 ∧ σ • padicIntToComplexPadic p a = padicIntToComplexPadic p a ∧
      ∀ ζ : ℂ_[p], ζ ^ p ^ n = 1 → σ • ζ = ζ := by
  refine ⟨cyclotomicKerModPow p n, cyclotomicKerModPow_open n, fun σ hσ => ?_⟩
  have hs : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ((cyclotomicKerModPow_iff n σ).1 hσ)
  have hd : (p : ℤ_[p]) ^ n ∣ ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := Ideal.mem_span_singleton.1 hs
  have h1 : PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have h0 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
      rw [PadicInt.ker_toZModPow]
      exact hs
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h0
    exact h0
  refine ⟨hd, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ a, fun ζ hζ => ?_⟩
  rw [inertiaCyclotomicChar_cyc n ζ hζ σ, h1, ZMod.val_one_eq_one_mod]
  have hm := Nat.mod_add_div 1 (p ^ n)
  calc ζ ^ (1 % p ^ n) = ζ ^ (1 % p ^ n) * (ζ ^ p ^ n) ^ (1 / p ^ n) := by
        rw [hζ, one_pow, mul_one]
    _ = ζ := by rw [← pow_mul, ← pow_add, hm, pow_one]

theorem hasSenWeight_padicLogSeries (c : padicInertiaSubgroup p → ℂ_[p]) (k : ℤ) (l : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hl : l ≠ 0)
    (hc : ∀ σ ∈ H, c σ * l = cyclotomicCharPow p σ k * σ • l) :
    HasSenWeight p (fun σ => padicLogSeries p (c σ)) k := by
  obtain ⟨G', hG', -, a, ha⟩ := log_factor_sub_weight_log_eq_coboundary (c := c) (w := k) hH le_rfl hl
    (fun σ hσ => (mul_comm _ _).trans (hc σ hσ))
  exact ⟨G', a, hG', fun σ hσ => ha σ hσ⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
