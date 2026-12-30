import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.LinearFactors

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type}

theorem invariant_effective_zero (τ : Equiv.Perm X) : Eff τ 0 = {0} := by
  ext E
  constructor
  · rintro ⟨h0, -, h2⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h0 x).1 h2
    ext x
    by_contra hx
    exact hx (this x (Finsupp.mem_support_iff.2 hx))
  · rintro rfl
    exact ⟨le_rfl, fun _ => rfl, by simp [dg]⟩

theorem finsum_mem_one_eq_ncard {Y K : Type} [Field K] {s : Set Y} (hs : s.Finite) : ∑ᶠ _ ∈ s, (1 : K) = s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Set.ncard_eq_toFinset_card s hs]; simp

theorem mul_ncard_effective_eq_sum (hN : NewtonEulerProductLogDeriv) (τ : Equiv.Perm X) (K : Type) [Field K]
    (hfix : ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite) :
    (∀ n : ℕ, (Eff τ n).Finite) ∧ ((Eff τ 0).ncard : K) = 1 ∧ ∀ n : ℕ, (n : K) * ((Eff τ n).ncard : K) =
      ∑ m ∈ Finset.Icc 1 n, ({x : X | (τ ^ m) x = x}.ncard : K) * ((Eff τ (n - m)).ncard : K) := by
  have h := hN X τ K (fun _ => 1) hfix fun _ _ _ _ => (one_mul _).symm
  refine ⟨fun n => (h n).1, by rw [invariant_effective_zero]; simp, fun n => ?_⟩
  rw [← finsum_mem_one_eq_ncard (h n).1, (h n).2]
  exact Finset.sum_congr rfl fun m hm => by rw [finsum_mem_one_eq_ncard (h _).1, finsum_mem_one_eq_ncard (hfix m (Finset.mem_Icc.1 hm).1)]

theorem mk_sub_deg_smul_single_mem {τ : Equiv.Perm X} {P0 : X} (h0 : τ P0 = P0) (Pr : AddSubgroup (X →₀ ℤ)) {E : X →₀ ℤ}
    (hE : Inv τ E) : QuotientAddGroup.mk' Pr (E - dg E • Finsupp.single P0 1) ∈ InvariantDegreeZeroClasses τ Pr := by
  refine ⟨_, ⟨fun x => ?_, ?_⟩, rfl⟩
  · simp only [Finsupp.sub_apply, Finsupp.smul_apply, hE x, invariant_single_of_fixed h0 1 x]
  · rw [zetaNorm_degree_sub, zetaNorm_degree_zsmul, zetaNorm_degree_single, mul_one, sub_self]

theorem invariantClassNorm_surjective (hN : NewtonEulerProductLogDeriv) (hC : ClassesStatement) (p : ℕ) (hp : 1 ≤ p) (τ : Equiv.Perm X) (P0 : X)
    (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ) (hQ : 2 ≤ Q) (h0 : τ P0 = P0) (hdg : ∀ E ∈ Pr, dg E = 0)
    (hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain τ E ∈ Pr) (hfix : ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite)
    (hc : Cnt τ Pr Q g) : Function.Surjective (invariantClassNorm τ Pr hPr p) := by
  classical
  intro c0
  by_contra hc0
  obtain ⟨hfin, hcls⟩ := hC X τ P0 Pr Q g hQ h0 hdg (mul_ncard_effective_eq_sum hN τ ℂ hfix).1 hc
  have hne : QuotientAddGroup.mk' (invariantClassNorm τ Pr hPr p).range c0 ≠ 0 := fun e =>
    hc0 ((QuotientAddGroup.eq_zero_iff _).1 e)
  obtain ⟨ψ0, hψ0⟩ := AddChar.exists_apply_ne_zero.2 hne
  let ψ : AddChar (InvariantDegreeZeroClasses τ Pr) ℂ := ψ0.compAddMonoidHom (QuotientAddGroup.mk' (invariantClassNorm τ Pr hPr p).range)
  have hψ1 : ψ ≠ 1 := fun e => hψ0 (by change ψ c0 = 1; rw [e]; rfl)
  have hψN : ∀ c : InvariantDegreeZeroClasses (τ ^ p) Pr, ψ (invariantClassNorm τ Pr hPr p c) = 1 := fun c => by
    have : QuotientAddGroup.mk' (invariantClassNorm τ Pr hPr p).range (invariantClassNorm τ Pr hPr p c) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨c, rfl⟩
    change ψ0 (QuotientAddGroup.mk' _ _) = 1
    rw [this, AddChar.map_zero_eq_one]
  let χ : (X →₀ ℤ) → ℂ := fun E => if h : Inv τ E then ψ ⟨_, mk_sub_deg_smul_single_mem h0 Pr h⟩ else 0
  have hχ : ∀ (E : X →₀ ℤ) (c : InvariantDegreeZeroClasses τ Pr), Inv τ E →
      (c : (X →₀ ℤ) ⧸ Pr) = QuotientAddGroup.mk' Pr (E - dg E • Finsupp.single P0 1) → χ E = ψ c :=
    fun E c hE e => by
      change dite _ _ _ = _
      rw [dif_pos hE]
      exact congrArg ψ (Subtype.ext e.symm)
  have hmul : ∀ E E' : X →₀ ℤ, Inv τ E → Inv τ E' → χ (E + E') = χ E * χ E' := fun E E' h h' => by
    rw [hχ E ⟨_, mk_sub_deg_smul_single_mem h0 Pr h⟩ h rfl, hχ E' ⟨_, mk_sub_deg_smul_single_mem h0 Pr h'⟩ h' rfl, ← AddChar.map_add_eq_mul]
    refine hχ _ _ (fun x => by rw [Finsupp.add_apply, Finsupp.add_apply, h x, h' x]) ?_
    rw [AddSubgroup.coe_add, ← map_add, zetaNorm_degree_add, add_smul]
    congr 1
    abel
  have hc0 : ∑ᶠ E ∈ Eff τ 0, χ E = 1 := by
    rw [invariant_effective_zero, finsum_mem_singleton, hχ 0 0 (fun _ => rfl) (by simp [dg]), AddChar.map_zero_eq_one]
  have hR := isLogDerivativeSeries_of_recurrence (fun n => ∑ᶠ E ∈ Eff τ n, χ E) _ hc0 fun n => (hN X τ ℂ χ hfix hmul n).2
  obtain ⟨s, -, e⟩ := exists_mk_eq_prod_one_sub_C_mul_X (fun n => ∑ᶠ E ∈ Eff τ n, χ E) (2 * g) hc0 fun n hn =>
    (hcls n (by omega)).2 ℂ ψ χ hψ1 hχ
  rw [e] at hR
  have hS := eq_of_seriesWithoutConstantTerm_eq (isLogDerivativeSeries_unique_right hR (isLogDerivativeSeries_prod s))
  have h0p : ∀ i : ℕ, (τ ^ i) P0 = P0 := fun i => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h0 i
  have hone : ∀ (m : ℕ) (x : X), (τ ^ (p * m)) x = x → χ (nm τ (p * m) x) = 1 := fun m x hx => by
    have h1 : Inv (τ ^ p) (nm (τ ^ p) m x) := by
      rw [orbitSum_eq_divisorNorm_single]
      exact invariant_divisorNorm (invariant_single_of_fixed (by rwa [← pow_mul]) 1)
    rw [← hψN ⟨_, mk_sub_deg_smul_single_mem (h0p p) Pr h1⟩, ← divisorNorm_orbitSum]
    refine hχ _ _ (invariant_divisorNorm h1) ?_
    rw [N_mk τ Pr hPr p _ _ rfl, map_sub (divisorNorm τ p), map_zsmul, divisorNorm_of_invariant p (invariant_single_of_fixed h0 1), degree_divisorNorm,
      ← natCast_zsmul, smul_smul, mul_comm]
  have hfix' : ∀ m : ℕ, 1 ≤ m → {x : X | ((τ ^ p) ^ m) x = x}.Finite := fun m hm => by
    rw [← pow_mul]; exact hfix _ (Nat.mul_pos hp hm)
  obtain ⟨hf, ha0, ha⟩ := mul_ncard_effective_eq_sum hN (τ ^ p) ℂ hfix'
  have hR' := isLogDerivativeSeries_of_recurrence (fun n => ((Eff (τ ^ p) n).ncard : ℂ)) _ ha0 ha
  have h4 : (seriesWithoutConstantTerm fun m => ({x : X | ((τ ^ p) ^ m) x = x}.ncard : ℂ)) =
      seriesWithoutConstantTerm fun m => -((s.map fun b => b ^ p).map fun b => b ^ m).sum := by
    ext m
    rw [seriesWithoutConstantTerm, seriesWithoutConstantTerm, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hm
    · rfl
    · have h5 := hS (p * m) (Nat.mul_pos hp (by omega))
      rw [finsum_mem_congr (t := {x : X | (τ ^ (p * m)) x = x}) rfl (g := fun _ => 1) (hone m),
        finsum_mem_one_eq_ncard (hfix _ (Nat.mul_pos hp (by omega)))] at h5
      rw [← pow_mul, h5]
      simp [pow_mul]
  rw [h4] at hR'
  have h6 := coeff_prod_one_sub_C_mul_X_eq_zero (s.map fun b => b ^ p) _ (Nat.lt_succ_self _)
  rw [← isLogDerivativeSeries_unique_left hR' (isLogDerivativeSeries_prod _), PowerSeries.coeff_mk, Nat.cast_eq_zero, Set.ncard_eq_zero (hf _)] at h6
  refine Set.eq_empty_iff_forall_notMem.1 h6 (Finsupp.single P0 ((s.map fun b => b ^ p).card.succ : ℕ))
    ⟨?_, invariant_single_of_fixed (h0p p) _, zetaNorm_degree_single _ _⟩
  exact Finsupp.single_nonneg.2 (Int.natCast_nonneg _)

end
end AbsoluteGrothendieck.ClassGroupPTorsion
