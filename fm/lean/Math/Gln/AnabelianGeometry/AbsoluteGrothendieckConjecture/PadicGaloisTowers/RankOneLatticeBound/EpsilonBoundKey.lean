import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Recombination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem iota_sub_norm (σ : padicInertiaSubgroup p) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) - 1‖ =
      ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ := by
  rw [← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, padicComplex_norm_algebraMap, PadicInt.norm_def,
    PadicInt.coe_sub, PadicInt.coe_one]

theorem inertia_smul_sub_smul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • x - σ • y = σ • (x - y) :=
  (smul_sub _ _ _).symm

theorem prime_zpow_neg_le_of_le {a b : ℕ} (h : a ≤ b) : (p : ℝ) ^ (-(b : ℤ)) ≤ (p : ℝ) ^ (-(a : ℤ)) :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

open Classical in
theorem rankOne_epsilon_bound_key (hconj : AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia p) (hax : AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots p)
    (hon : AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod p) (hTow : AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots p)
    (hTBk : AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.twistedOperatorLowerBound p) (hp2 : p ≠ 2)
    (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) M]
    (hMst : ∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M) {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)
    {n1 : ℕ} (hn1 : ∀ m, n1 ≤ m → basisImageVectorSet b m = basisImageVectorSet b n1)
    (N : Finset (Fin r → ℂ_[p])) (hN : (N : Set (Fin r → ℂ_[p])) = basisImageVectorSet b n1)
    (l : Fin r → ℂ_[p]) (hl : ∀ v ∈ N, ∑ i, l i * v i = if v = basisImageVector b 1 then 1 else 0)
    (U : Subgroup (padicInertiaSubgroup p)) (hU : ∀ σ : padicInertiaSubgroup p, (∀ y ∈ M, σ • y = y) → σ ∈ U)
    (ν : ℕ) (o : ℂ_[p]) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * σ • o - o‖ ≤ ε) :
    ‖o‖ ≤ ((∑ i, ‖l i‖ * ‖((b i : M) : ℂ_[p])‖) + 1) * (p : ℝ) ^ (ν + n1 + 6) * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set n := max ν (max n1 1) with hn
  set ζ : ℕ → ℂ_[p] := compatibleRootSystem with hζdef
  have hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j) := compatibleRootSystem_prim
  have hc : ∀ j, ζ (j + 1) ^ p = ζ j := compatibleRootSystem_pow
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖o‖ / ε) hp1
  set m := max n k with hm
  have hnm : n ≤ m := le_max_left _ _
  have hνm : ν ≤ m := (le_max_left _ _).trans hnm
  have hn1m : n1 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hnm
  have hpm : (p : ℝ) ^ (-(m : ℤ)) * ‖o‖ ≤ ε := by
    have h1 : ‖o‖ ≤ ε * (p : ℝ) ^ m := by
      have := (div_lt_iff₀ hε0).1 (hk.trans_le (pow_le_pow_right₀ hp1.le (le_max_right n k)))
      linarith
    rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos hp0 m)]
    linarith
  have hGm : ∀ σ : padicInertiaSubgroup p, (∀ y ∈ M, σ • y = y) →
      ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) → ‖σ • o - o‖ ≤ ε := by
    intro σ hσM hσm
    have h1 := hε σ (hU σ hσM) (hσm.trans (prime_zpow_neg_le_of_le hνm))
    have e : σ • o - o = (algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * σ • o - o) -
        (algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) - 1) * σ • o := by ring
    rw [e]
    refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_sub_le_max₇ _ _).trans (max_le h1 ?_)
    rw [norm_mul, iota_sub_norm, sub_isom]
    exact (mul_le_mul_of_nonneg_right hσm (norm_nonneg _)).trans hpm
  obtain ⟨o1, halg, hoo1⟩ := completedMaxUnramified_dense o ε hε0
  have hζi : IsIntegral (completedMaxUnramified p) (ζ m) :=
    IsIntegral.of_pow (pow_pos hp.out.pos m) (by rw [(hζ m).pow_eq_one]; exact isIntegral_one)
  have hfdE : FiniteDimensional (completedMaxUnramified p) (IntermediateField.adjoin (completedMaxUnramified p) {ζ m}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  have hfdF : FiniteDimensional (completedMaxUnramified p) (cyclotomicCompositum M (ζ m)) :=
    IntermediateField.finiteDimensional_sup _ _
  have hint : IsIntegral (cyclotomicCompositum M (ζ m)) o1 := halg.isIntegral.tower_top
  obtain ⟨x, hxF, hx1⟩ := hax (completedMaxUnramified p) (completedMaxUnramified_closed p) (cyclotomicCompositum M (ζ m)) hfdF o1 ε hint
    (fun z hz => by
      obtain ⟨σ, hσF, hσz⟩ := hconj _ hfdF o1 z hint hz
      have hσM : ∀ y ∈ M, σ • y = y := fun y hy =>
        hσF y ((le_sup_left : M ≤ cyclotomicCompositum M (ζ m)) hy)
      have hσm := (fixesRootOfUnityIff_holds m (ζ m) (hζ m) σ).1
        (hσF _ ((le_sup_right : IntermediateField.adjoin (completedMaxUnramified p) {ζ m} ≤ cyclotomicCompositum M (ζ m))
          (IntermediateField.mem_adjoin_simple_self _ _)))
      rw [← hσz]
      have e : σ • o1 - o1 = (σ • o1 - σ • o) + (σ • o - o) + (o - o1) := by ring
      rw [e]
      refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le
        ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le ?_ (hGm σ hσM hσm))) hoo1.le)
      rw [inertia_smul_sub_smul, sub_isom, norm_sub_rev]
      exact hoo1.le)
  have hpp : ε ≤ (p : ℝ) ^ 2 * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hp1.le)
  have hox : ‖o - x‖ ≤ (p : ℝ) ^ 2 * ε := by
    have e : o - x = (o - o1) + (o1 - x) := by ring
    rw [e]
    exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le (hoo1.le.trans hpp) hx1)
  have h1n : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn1n : n1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨γ, hγb, hγn⟩ := exists_fixes_basis_norm_char_sub_one_eq b hon hn1 hn1n h1n
  have hγM : ∀ y ∈ M, γ • y = y := fun y hy => by
    have := agree_M b (σ := γ) (τ := 1) (fun j => by rw [hγb j, inertia_one_smul₂]) hy
    rw [mem_inertiaEqualizerField_iff, inertia_one_smul₂] at this
    exact this
  set ι := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) with hι
  have hδ : ‖ι * γ • x - x‖ ≤ (p : ℝ) ^ 2 * ε := by
    have hγU := hε γ (hU γ hγM) (by rw [hγn]; exact prime_zpow_neg_le_of_le (le_max_left _ _))
    have e : ι * γ • x - x = ι * (γ • x - γ • o) + (ι * γ • o - o) + (o - x) := by ring
    rw [e]
    refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le
      ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le ?_ (hγU.trans hpp))) hox)
    rw [norm_mul, hι, norm_algebraMap_inertiaCyclotomicChar, one_mul, inertia_smul_sub_smul, sub_isom, norm_sub_rev]
    exact hox
  have hNm : (N : Set (Fin r → ℂ_[p])) = basisImageVectorSet b m := hN.trans (hn1 m hn1m).symm
  have hsum := liftConjugateSum_sum b (hζ m) hNm l hl hxF
  have htb : ∀ i, ‖liftConjugateSum b m N x i‖ ≤
      (p : ℝ) ^ (n + 3) * (‖((b i : M) : ℂ_[p])‖ * ((p : ℝ) ^ 2 * ε)) := by
    intro i
    have hmem := liftConjugateSum_mem b (hζ m) hNm hMst hconj hxF i
    have h1 := hTBk hp2 ζ hζ hc (hTow ζ hζ hc) n m h1n hnm γ hγn _ hmem
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (liftConjugateSum_bound b (hζ m) hNm hMst γ hγb hxF i).trans
      (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))
  set C := ∑ i, ‖l i‖ * ‖((b i : M) : ℂ_[p])‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hxb : ‖x‖ ≤ C * ((p : ℝ) ^ (n + 5) * ε) := by
    rw [← hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_mul]
    calc ‖l i‖ * ‖liftConjugateSum b m N x i‖
        ≤ ‖l i‖ * ((p : ℝ) ^ (n + 3) * (‖((b i : M) : ℂ_[p])‖ * ((p : ℝ) ^ 2 * ε))) :=
          mul_le_mul_of_nonneg_left (htb i) (norm_nonneg _)
      _ = (‖l i‖ * ‖((b i : M) : ℂ_[p])‖) * ((p : ℝ) ^ (n + 5) * ε) := by ring
      _ ≤ C * ((p : ℝ) ^ (n + 5) * ε) :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ‖l i‖ * ‖((b i : M) : ℂ_[p])‖)
              (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i))
            (by positivity)
  have hnle : n + 5 ≤ ν + n1 + 6 := by omega
  have hpow : (p : ℝ) ^ (n + 5) ≤ (p : ℝ) ^ (ν + n1 + 6) := pow_le_pow_right₀ hp1.le hnle
  have hp2le : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (ν + n1 + 6) := pow_le_pow_right₀ hp1.le (by omega)
  have e : o = x + (o - x) := by ring
  rw [e]
  refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.ultrametric_norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine hxb.trans ?_
    have : C * ((p : ℝ) ^ (n + 5) * ε) ≤ C * ((p : ℝ) ^ (ν + n1 + 6) * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hε0.le) hC0
    nlinarith [pow_pos hp0 (ν + n1 + 6)]
  · refine hox.trans ?_
    have h3 : 0 ≤ C * ((p : ℝ) ^ (ν + n1 + 6) * ε) :=
      mul_nonneg hC0 (mul_nonneg (pow_pos hp0 _).le hε0.le)
    have h4 : (p : ℝ) ^ 2 * ε ≤ (p : ℝ) ^ (ν + n1 + 6) * ε :=
      mul_le_mul_of_nonneg_right hp2le hε0.le
    nlinarith

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
