import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.PowerNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Main

noncomputable section

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

variable {p : ℕ} [hp : Fact p.Prime]

section

variable {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ} (b : Module.Basis (Fin r) (completedMaxUnramified p) M)
  {m : ℕ} {ζ : ℂ_[p]} {N : Finset (Fin r → ℂ_[p])}

include b in
theorem norm_scaled_smul_coord_sub_le (hζ : IsPrimitiveRoot ζ (p ^ m)) (hMst : ∀ σ : padicInertiaSubgroup p, ∀ y ∈ M, σ • y ∈ M)
    {x : ℂ_[p]} (hx : x ∈ compositumWithCyclotomicLayer M ζ) {γ : padicInertiaSubgroup p}
    (hγ : ∀ i, γ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) (a : ℤ_[p]) (i : Fin r) :
    ‖padicIntToCp a * (γ • chosenLiftConjugateSum b m N x i) - chosenLiftConjugateSum b m N x i‖ ≤
      ‖((b i : M) : ℂ_[p])‖ * ‖padicIntToCp a * (γ • x) - x‖ := by
  set c := padicIntToCp a with hc
  have hγM := smul_eq_self_of_fixes_basis b hγ
  have hxb : x * ((b i : M) : ℂ_[p]) ∈ compositumWithCyclotomicLayer M ζ :=
    mul_mem hx ((le_sup_left : M ≤ compositumWithCyclotomicLayer M ζ) (b i).2)
  have hcomm : ∀ ρ : padicInertiaSubgroup p, ∀ y ∈ compositumWithCyclotomicLayer M ζ, γ • ρ • y = ρ • γ • y := by
    intro ρ y hy
    rw [← padicInertia_mul_smul, ← padicInertia_mul_smul]
    refine agree_F b ζ (fun j => ?_) ?_ y hy
    · rw [padicInertia_mul_smul, padicInertia_mul_smul, hγ j]
      exact hγM _ (hMst ρ _ (b j).2)
    · rw [inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one, inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one, map_mul, map_mul,
        mul_comm (inertiaCyclotomicChar p γ)]
  have hterm : ∀ v ∈ N, c * (γ • (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])))) -
      chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])) =
      chosenInertiaLift b m v • ((c * (γ • x) - x) * ((b i : M) : ℂ_[p])) := by
    intro v _
    rw [hcomm _ _ hxb, padicInertia_smul_mul₂ γ, hγ i]
    have hcf : chosenInertiaLift b m v • c = c := inertia_smul_padicIntToCp a _
    rw [sub_mul, mul_assoc, padicInertia_smul_sub₃, padicInertia_smul_mul₂ _ c, hcf, padicInertia_smul_mul₂,
      padicInertia_smul_mul₂]
  have e : c * (γ • chosenLiftConjugateSum b m N x i) - chosenLiftConjugateSum b m N x i =
      ∑ v ∈ N, chosenInertiaLift b m v • ((c * (γ • x) - x) * ((b i : M) : ℂ_[p])) := by
    unfold chosenLiftConjugateSum
    have hs : γ • ∑ v ∈ N, chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p])) =
        ∑ v ∈ N, γ • (chosenInertiaLift b m v • (x * ((b i : M) : ℂ_[p]))) := Finset.smul_sum
    rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v _ => ?_
  rw [norm_inertia_smul₂, norm_mul, mul_comm]

end

theorem norm_inertiaCyclotomicChar_pow_sub_one_le (σ : padicInertiaSubgroup p) (i : ℕ) :
    ‖(inertiaCyclotomicChar p σ : ℤ_[p]) ^ i - 1‖ ≤ ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ :=
  padicInt_norm_pow_sub_one_le₂ _ i

theorem norm_inertiaCyclotomicChar_pow (σ : padicInertiaSubgroup p) (i : ℕ) : ‖(inertiaCyclotomicChar p σ : ℤ_[p]) ^ i‖ = 1 := by
  rw [norm_pow, PadicInt.norm_units, one_pow]

theorem tate_bound_cyclotomic_pow_openSubgroup (hp3 : 3 ≤ p) {i : ℕ} (hi : 1 ≤ i) (U : Subgroup (padicInertiaSubgroup p))
    (hU : IsOpen (U : Set (padicInertiaSubgroup p))) : ∃ cT : ℝ,
      ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
        (∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
          ‖padicIntToCp ((inertiaCyclotomicChar p σ : ℤ_[p]) ^ i) * σ • o - o‖ ≤ ε) →
        ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by
  have hp2 : p ≠ 2 := by omega
  have hconj := AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p
  have hax := AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots_holds (p := p)
  have hon := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p
  have htow := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerOfCompatibleRoots_holds (p := p)
  obtain ⟨kk, hkk⟩ := norm_pow_sub_one_eq_zpow_neg_add (p := p) hp2 hi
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
  have hbB : ∀ i, ‖((b i : M) : ℂ_[p])‖ ≤ B := fun i =>
    Finset.single_le_sum (f := fun i => ‖((b i : M) : ℂ_[p])‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ * B + 1) hp1
  refine ⟨((n1 + 6 + kk + k : ℕ) : ℝ), ?_⟩
  intro ν o ε h
  rw [← Nat.cast_add, Real.rpow_natCast]
  set C : ℝ := (p : ℝ) ^ (ν + (n1 + 6 + kk + k)) with hC
  have hC0 : 0 < C := pow_pos hp0 _
  have key : ∀ ε : ℝ, 0 < ε → (∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖padicIntToCp ((inertiaCyclotomicChar p σ : ℤ_[p]) ^ i) * σ • o - o‖ ≤ ε) →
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
      set c := padicIntToCp ((inertiaCyclotomicChar p σ : ℤ_[p]) ^ i)
      have e : σ • o - o = (c * σ • o - o) + -((c - 1) * σ • o) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA ?_)
      rw [norm_neg, norm_mul, norm_inertia_smul₂, padicIntToCp_sub_norm]
      exact (mul_le_mul_of_nonneg_right ((norm_inertiaCyclotomicChar_pow_sub_one_le σ i).trans hχm)
        (norm_nonneg _)).trans hzm
    obtain ⟨x, hxF, hox⟩ := axApproximationFiniteExtension_holds p hconj hax _ hFfd o ε hε hσF
    obtain ⟨γ, hγb, hγχ⟩ := exists_fixes_basis_norm_char_sub_one_eq b hon hstab hnn1 h1n
    have hγU : γ ∈ U := hMU γ (smul_eq_self_of_fixes_basis b hγb)
    have hγν : ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
      rw [hγχ]; exact zpow_le_zpow_right₀ hp1.le (by omega)
    set aγ : ℤ_[p] := (inertiaCyclotomicChar p γ : ℤ_[p]) ^ i with haγ
    set cγ := padicIntToCp aγ with hcγ
    have hP2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1.le
    have hδ : ‖cγ * (γ • x) - x‖ ≤ (p : ℝ) ^ 2 * ε := by
      have e : cγ * (γ • x) - x = (cγ * (γ • (x - o)) + (cγ * γ • o - o)) + (o - x) := by
        rw [padicInertia_smul_sub₃]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) hox)
      · rw [norm_mul, padicIntToCp_norm (norm_inertiaCyclotomicChar_pow γ i), one_mul, norm_inertia_smul₂, norm_sub_rev]
        exact hox
      · exact (h γ hγU hγν).trans (by nlinarith)
    have hNm : (N : Set _) = basisImageVectorSet b m := hNc.trans (hstab m (by omega)).symm
    have hsum := chosenLiftConjugateSum_sum b hζ hNm hxF l hl1 hl0
    set Q : ℝ := (p : ℝ) ^ (n + kk + 3) with hQ
    have hQ1 : 1 ≤ Q := one_le_pow₀ hp1.le
    have ha1 : ‖aγ - 1‖ ≤ (p : ℝ)⁻¹ := by
      refine (norm_inertiaCyclotomicChar_pow_sub_one_le γ i).trans ?_
      rw [hγχ, ← zpow_neg_one]
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    have hak : (p : ℝ) ^ (-((n + kk : ℕ) : ℤ)) ≤ ‖aγ - 1‖ := (hkk _ n h1n hγχ).symm.le
    have ht : ∀ j, ‖chosenLiftConjugateSum b m N x j‖ ≤ Q * (B * ((p : ℝ) ^ 2 * ε)) := by
      intro j
      have hmem : chosenLiftConjugateSum b m N x j ∈ AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.completedMaxUnramifiedAdjoin p (compatibleRootSystem m) :=
        chosenLiftConjugateSum_mem b hζ hNm hconj hMst hxF j
      have h1 := norm_le_twisted_coboundary_cyclotomic hp2 compatibleRootSystem_prim compatibleRootSystem_pow
        (htow _ compatibleRootSystem_prim compatibleRootSystem_pow) h1n hnm γ hγχ ha1 hak hmem
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (norm_scaled_smul_coord_sub_le b hζ hMst hxF hγb aγ j).trans
        (mul_le_mul (hbB j) hδ (norm_nonneg _) hB0)
    have hx : ‖x‖ ≤ Λ * (Q * (B * ((p : ℝ) ^ 2 * ε))) := by
      rw [← hsum, hΛ, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht j) (norm_nonneg _)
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
    rw [map_one, Units.val_one, one_pow, padicIntToCp, PadicInt.coe_one, map_one, one_mul,
      padicInertia_one_smul₃, sub_self, norm_zero] at h1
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

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
