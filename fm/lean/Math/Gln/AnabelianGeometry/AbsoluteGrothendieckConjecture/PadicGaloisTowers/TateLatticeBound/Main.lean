import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Recombination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.Axioms

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_cyclotomicCharacter_sub_one_map (σ : padicInertiaSubgroup p) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) - 1‖ =
      ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ := by
  rw [← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, padicComplex_norm_algebraMap, PadicInt.norm_def,
    PadicInt.coe_sub, PadicInt.coe_one]

variable (p) in
theorem tateBoundReduction_holds : tateBoundReduction p := by
  intro hp3 hconj hax hon htow htk U hU
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨M, hMfd, hMst, hMU⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p U hU
  have := hMfd
  have : Module.Free (completedMaxUnramified p) M := Module.Free.of_divisionRing _ _
  set b := Module.finBasis (completedMaxUnramified p) M with hbdef
  obtain ⟨n1, hstab⟩ := basisImageVectorSet_stab b
  have hfin : (basisImageVectorSet b n1).Finite :=
    (basisImageVectorSet_finite b).subset (basisImageVectorSet_anti b (Nat.zero_le _))
  set N := hfin.toFinset with hNdef
  have hNc : (N : Set _) = basisImageVectorSet b n1 := hfin.coe_toFinset
  have hv0V : basisImageVector b 1 ∈ basisImageVectorSet b n1 := ⟨1, by simp, rfl⟩
  have hv0 : basisImageVector b 1 ∈ N := by rw [← Finset.mem_coe, hNc]; exact hv0V
  obtain ⟨l, hl⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.characterDualFamily_holds p M _ b N (fun v hv => by
      rw [← Finset.mem_coe, hNc] at hv
      obtain ⟨σ, -, hσ⟩ := hv
      exact ⟨σ, fun i => (congrFun hσ i).symm⟩) _ hv0
  have hl1 : ∑ i, l i * basisImageVector b 1 i = 1 := by rw [hl _ hv0, if_pos rfl]
  have hl0 : ∀ v ∈ N, v ≠ basisImageVector b 1 → ∑ i, l i * v i = 0 := fun v hv hne => by
    rw [hl v hv, if_neg hne]
  set B : ℝ := ∑ i, ‖((b i : M) : ℂ_[p])‖ with hB
  set Λ : ℝ := ∑ i, ‖l i‖ with hΛ
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hbB : ∀ i, ‖((b i : M) : ℂ_[p])‖ ≤ B := fun i =>
    Finset.single_le_sum (f := fun i => ‖((b i : M) : ℂ_[p])‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ * B + 1) hp1
  refine ⟨((n1 + 6 + k : ℕ) : ℝ), ?_⟩
  intro ν o ε h
  rw [← Nat.cast_add, Real.rpow_natCast]
  set C : ℝ := (p : ℝ) ^ (ν + (n1 + 6 + k)) with hC
  have hC0 : 0 < C := pow_pos hp0 _
  have key : ∀ ε : ℝ, 0 < ε → (∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * σ • o - o‖ ≤ ε) →
      ‖o‖ ≤ C * ε := by
    intro ε hε h
    set n := max ν (max n1 1) with hn
    have hnν : ν ≤ n := le_max_left _ _
    have hnn1 : n1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have h1n : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hnle : n ≤ ν + n1 + 1 := max_le (by omega) (max_le (by omega) (by omega))
    obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (‖o‖ / ε) hp1
    set m := max n m0 with hm
    have hnm : n ≤ m := le_max_left _ _
    have hom : ‖o‖ ≤ (p : ℝ) ^ m * ε := by
      have h1 : ‖o‖ / ε < (p : ℝ) ^ m :=
        hm0.trans_le (pow_le_pow_right₀ hp1.le (le_max_right _ _))
      rw [div_lt_iff₀ hε] at h1
      exact h1.le
    have hzm : (p : ℝ) ^ (-(m : ℤ)) * ‖o‖ ≤ ε := by
      rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos hp0 m)]
      exact hom
    set ζ := compatibleRootSystem (p := p) m with hζdef
    have hζ : IsPrimitiveRoot ζ (p ^ m) := compatibleRootSystem_prim m
    have hFfd := compositumWithCyclotomicLayer_fd (M := M) hζ
    have hσF : ∀ σ : padicInertiaSubgroup p, (∀ y ∈ compositumWithCyclotomicLayer M ζ, σ • y = y) → ‖σ • o - o‖ ≤ ε := by
      intro σ hσ
      have hσU : σ ∈ U := hMU σ fun y hy => hσ y ((le_sup_left : M ≤ compositumWithCyclotomicLayer M ζ) hy)
      have hσζ : σ • ζ = ζ := hσ ζ ((le_sup_right : IntermediateField.adjoin (completedMaxUnramified p) {ζ} ≤
        compositumWithCyclotomicLayer M ζ) (IntermediateField.mem_adjoin_simple_self _ _))
      have hχm := (fixesRootOfUnityIff_holds m ζ hζ σ).1 hσζ
      have hχν : ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) :=
        hχm.trans (zpow_le_zpow_right₀ hp1.le (by omega))
      have hA := h σ hσU hχν
      set c := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p])
      have e : σ • o - o = (c * σ • o - o) + -((c - 1) * σ • o) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA ?_)
      rw [norm_neg, norm_mul, norm_inertia_smul₂, norm_cyclotomicCharacter_sub_one_map]
      exact (mul_le_mul_of_nonneg_right hχm (norm_nonneg _)).trans hzm
    obtain ⟨x, hxF, hox⟩ := axApproximationFiniteExtension_holds p hconj hax _ hFfd o ε hε hσF
    obtain ⟨γ, hγb, hγχ⟩ := exists_fixes_basis_norm_char_sub_one_eq b hon hstab hnn1 h1n
    have hγU : γ ∈ U := hMU γ (smul_eq_self_of_fixes_basis b hγb)
    have hγν : ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
      rw [hγχ]; exact zpow_le_zpow_right₀ hp1.le (by omega)
    set cγ := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p]) with hcγ
    have hP2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1.le
    have hδ : ‖cγ * (γ • x) - x‖ ≤ (p : ℝ) ^ 2 * ε := by
      have e : cγ * (γ • x) - x = (cγ * (γ • (x - o)) + (cγ * γ • o - o)) + (o - x) := by
        rw [padicInertia_smul_sub₃]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) hox)
      · rw [norm_mul, norm_algebraMap_inertiaCyclotomicChar, one_mul, norm_inertia_smul₂, norm_sub_rev]; exact hox
      · exact (h γ hγU hγν).trans (by nlinarith)
    have hNm : (N : Set _) = basisImageVectorSet b m := hNc.trans (hstab m (by omega)).symm
    have hsum := chosenLiftConjugateSum_sum b hζ hNm hxF l hl1 hl0
    set Q : ℝ := (p : ℝ) ^ (n + 3) with hQ
    have hQ1 : 1 ≤ Q := one_le_pow₀ hp1.le
    have ht : ∀ i, ‖chosenLiftConjugateSum b m N x i‖ ≤ Q * (B * ((p : ℝ) ^ 2 * ε)) := by
      intro i
      have hmem : chosenLiftConjugateSum b m N x i ∈ AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.completedMaxUnramifiedAdjoin p (compatibleRootSystem m) :=
        chosenLiftConjugateSum_mem b hζ hNm hconj hMst hxF i
      have h1 := htk (by omega) compatibleRootSystem compatibleRootSystem_prim compatibleRootSystem_pow
        (htow _ compatibleRootSystem_prim compatibleRootSystem_pow) n m h1n hnm γ hγχ _ hmem
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (chosenLiftConjugateSum_bound b hζ hMst hxF hγb i).trans
        (mul_le_mul (hbB i) hδ (norm_nonneg _) hB0)
    have hx : ‖x‖ ≤ Λ * (Q * (B * ((p : ℝ) ^ 2 * ε))) := by
      rw [← hsum, hΛ, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)
    have hE0 : 0 ≤ (p : ℝ) ^ 2 * ε := by positivity
    have hpow : Q * (p : ℝ) ^ 2 * (p : ℝ) ^ k ≤ C := by
      rw [hQ, hC, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hp1.le (by omega)
    have e : o = (o - x) + x := by ring
    calc ‖o‖ = ‖(o - x) + x‖ := by rw [← e]
      _ ≤ ‖o - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ (p : ℝ) ^ 2 * ε + Λ * (Q * (B * ((p : ℝ) ^ 2 * ε))) := add_le_add hox hx
      _ ≤ (Λ * B + 1) * (Q * ((p : ℝ) ^ 2 * ε)) := by
          have : (p : ℝ) ^ 2 * ε ≤ Q * ((p : ℝ) ^ 2 * ε) := le_mul_of_one_le_left hE0 hQ1
          nlinarith
      _ ≤ (p : ℝ) ^ k * (Q * ((p : ℝ) ^ 2 * ε)) :=
          mul_le_mul_of_nonneg_right hk.le (by positivity)
      _ = (Q * (p : ℝ) ^ 2 * (p : ℝ) ^ k) * ε := by ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right hpow hε.le
  have hε0 : 0 ≤ ε := by
    have h1 := h 1 U.one_mem (by simp)
    rw [map_one, Units.val_one, PadicInt.coe_one, map_one, one_mul, padicInertia_one_smul₃, sub_self,
      norm_zero] at h1
    exact h1
  rcases hε0.lt_or_eq with hpos | hzero
  · exact key ε hpos h
  · rw [← hzero, mul_zero]
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have h2 := key (‖o‖ / (2 * C)) (div_pos hlt (by positivity))
      (fun σ hσ h1 => (h σ hσ h1).trans (by rw [← hzero]; positivity))
    rw [mul_div_assoc', mul_comm 2 C, mul_div_mul_left _ _ hC0.ne'] at h2
    linarith

theorem tateBoundRankOneLattice_of_prime (p : ℕ) [Fact p.Prime] : tateBoundRankOneLattice p := by
  intro T2 hp3 hconj hax hon htow htk
  exact latticeTateCondition_rankOneBase_of_openSubgroups T2 (tateBoundReduction_holds p hp3 hconj hax hon htow htk)

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation
