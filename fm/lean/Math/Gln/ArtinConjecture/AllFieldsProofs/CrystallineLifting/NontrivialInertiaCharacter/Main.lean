import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

open PadicHodge

namespace ArtinAllFieldsProofs.NontrivialInertiaCharacter
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem adjoin_roots_open (n : ℕ) (hn : 0 < n) :
    IsOpen ((IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ n = 1}).fixingSubgroup : Set (Γ p)) := by
  classical
  have hs : {x : PadicAlgCl p | x ^ n = 1}.Finite := by
    exact (Polynomial.nthRoots n (1 : PadicAlgCl p)).toFinset.finite_toSet.subset fun x hx => by
      simpa [Polynomial.mem_nthRoots hn] using hx
  have := hs.to_subtype
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ n = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.fixingSubgroup_isOpen _

theorem isOpen_levelSubgroup₆ (n : ℕ) : IsOpen (CyclotomicLevelSubgroup₂ p n : Set (Γ p)) := by
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) n
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ p ^ n = 1}).fixingSubgroup)
    (fun g hg => (fix_iff hζ g).1 ?_) (adjoin_roots_open _ (pow_pos hp.out.pos n))
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg ζ
    (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)

theorem adjoin_roots_normal (n : ℕ) :
    ((IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ n = 1}).fixingSubgroup : Subgroup (Γ p)).Normal := by
  refine ⟨fun g hg s => (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_⟩
  refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ_[p] (s * g * s⁻¹ : Gal(PadicAlgCl p/ℚ_[p]))).2 ?_
  intro x hx
  have h1 : (s⁻¹ x) ^ n = 1 := by rw [← map_pow, show x ^ n = 1 from hx, map_one]
  have h2 : g (s⁻¹ x) = s⁻¹ x := (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg _
    (IntermediateField.subset_adjoin _ _ h1)
  show s (g (s⁻¹ x)) = x
  rw [h2]
  exact AlgEquiv.apply_symm_apply s x

theorem no_root {n : ℕ} (hn : n = p ^ 2 - 1) {z : ℚ_[p]} (hz : z ^ n = 1) : z ^ (p - 1) = 1 := by
  have p2 : 2 ≤ p := hp.out.two_le
  have e : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  have n0 : n ≠ 0 := by rw [hn, e]; exact Nat.mul_ne_zero (by omega) (by omega)
  have hz1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) n0).1 (by rw [← norm_pow, hz, norm_one])
  obtain ⟨a, rfl⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = z := ⟨⟨z, hz1.le⟩, rfl⟩
  have ha : a ^ n = 1 := Subtype.ext (by rw [PadicInt.coe_pow, PadicInt.coe_one]; exact hz)
  have ha0 : PadicInt.toZMod a ≠ 0 := fun h => by
    have := congrArg PadicInt.toZMod ha
    rw [map_pow, h, zero_pow n0, map_one] at this
    exact zero_ne_one this
  let b := a ^ (p - 1)
  have hb : PadicInt.toZMod b = 1 := by rw [map_pow, ZMod.pow_card_sub_one_eq_one ha0]
  have hb1 : b ^ (p + 1) = 1 := by rw [← pow_mul, ← e, ← hn, ha]
  have hg : (∑ i ∈ Finset.range (p + 1), b ^ i) ≠ 0 := fun h => by
    have := congrArg PadicInt.toZMod h
    simp [map_sum, hb] at this
  have : b - 1 = 0 := by
    have := geom_sum_mul b (p + 1)
    rw [hb1, sub_self, mul_eq_zero] at this
    exact this.resolve_left hg
  have e2 : ((a ^ (p - 1) : ℤ_[p]) : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := congrArg _ (sub_eq_zero.1 this)
  rwa [PadicInt.coe_pow, PadicInt.coe_one] at e2

theorem exists_notMem :
    ∃ s : Γ p, s ∉ (IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}).fixingSubgroup := by
  by_contra! h
  have p2 : 2 ≤ p := hp.out.two_le
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  have : NeZero ((p ^ 2 - 1 : ℕ) : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) ζ).2 fun g =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 (h g) ζ (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hz1 : z ^ (p ^ 2 - 1) = 1 := (algebraMap ℚ_[p] (PadicAlgCl p)).injective (by
    rw [map_pow, hz, hζ.pow_eq_one, map_one])
  have h2 : p ^ 2 - 1 ≤ p - 1 := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ (by rw [← hz, ← map_pow, no_root rfl hz1, map_one]))
  have : p * p = p ^ 2 := (sq p).symm
  have : 2 * p ≤ p * p := Nat.mul_le_mul_right p p2
  omega

theorem exists_inert {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ σ ∈ H, Deg σ 0 0 ∧ ∀ i : ℕ, i ≠ 0 → epsL σ ^ i ≠ 1 := by
  obtain ⟨σ, hσ, hd, h1⟩ := PhiModuleTheory.T.CyclotomicFixedFieldTower.ex_sigma (H ⊓ CyclotomicLevelSubgroup₂ p 2) (hH.inter (isOpen_levelSubgroup₆ 2))
  have hm : ‖chi σ - 1‖ ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) := hσ.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hs : ‖chi σ - 1‖ < ‖(p : ℤ_[p])‖ := hm.trans_lt (by
    rw [PadicInt.norm_p, ← zpow_neg_one, zpow_lt_zpow_iff_right₀ hp1]; norm_num)
  refine ⟨σ, hσ.1, hd, fun i hi he => pow_ne_one' hs h1 hi ?_⟩
  have h3 : algebraMap ℤ_[p] (Qp p) (chi σ ^ i - 1) = 0 := by
    rw [map_sub, map_pow, ← cyclotomicCharacter_val_eq_algebraMap, ← Units.val_pow_eq_pow_val, he]; simp
  have h4 := norm_algebraMap_padicInt₆ (chi σ ^ i - 1)
  rw [h3, norm_zero] at h4
  exact sub_eq_zero.1 (norm_eq_zero.1 h4.symm)

theorem cyclotomicCharacter_conj₅ (s g : Γ p) : epsL (s⁻¹ * g * s) = epsL g := by
  rw [cyclotomicCharacter_map_mul, mul_comm, ← cyclotomicCharacter_map_mul, mul_inv_cancel_left]

theorem exists_ne_one {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) [H.Normal] (s : Γ p)
    (χ E : Γ p → (Qp p)ˣ) (hχ : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) (c k : ℤ) (hk : k ≠ 0)
    (hE : ∀ g ∈ H, Deg g 0 0 → E g = (χ g * (χ (s⁻¹ * g * s))⁻¹) ^ c * epsL g ^ k) :
    ∃ g ∈ H, E g ≠ 1 := by
  by_contra! h
  have := Subgroup.quotient_finite_of_isOpen H hH
  obtain ⟨n, n0, -, hn⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite s
  obtain ⟨σ, hσ, hd, hinf⟩ := exists_inert hH
  let v : ℕ → Γ p := fun i => (s ^ i)⁻¹ * σ * s ^ i
  have hv : ∀ i, v i ∈ H ∧ Deg (v i) 0 0 := fun i =>
    ⟨by simpa [v] using Subgroup.Normal.conj_mem ‹H.Normal› σ hσ (s ^ i)⁻¹, W.deg_conj _ hd⟩
  have hv1 : ∀ i, s⁻¹ * v i * s = v (i + 1) := fun i => by simp only [v, pow_succ]; group
  have he : ∀ i, (χ (v i) * (χ (v (i + 1)))⁻¹) ^ c * epsL σ ^ k = 1 := fun i => by
    have := hE _ (hv i).1 (hv i).2
    rw [h _ (hv i).1, hv1, cyclotomicCharacter_conj₅] at this
    exact this.symm
  have hc : χ (v n) = χ (v 0) := by
    have e1 : χ (s ^ n * v n) = χ (σ * s ^ n) := congrArg χ (by simp [v, mul_assoc])
    rw [hχ _ hn _ (hv n).1, hχ _ hσ _ hn, mul_comm (χ σ)] at e1
    simpa [v] using mul_left_cancel e1
  have hprod : (∏ i ∈ Finset.range n, χ (v i) * (χ (v (i + 1)))⁻¹) = 1 := by
    have := Finset.prod_range_div' (fun i => χ (v i)) n
    simpa only [div_eq_mul_inv, hc, mul_inv_cancel] using this
  have hall : (epsL σ ^ k) ^ n = 1 := by
    have := Finset.prod_congr (rfl : Finset.range n = Finset.range n) fun i _ => he i
    rw [Finset.prod_mul_distrib, Finset.prod_zpow, hprod, one_zpow, one_mul, Finset.prod_const,
      Finset.prod_const_one, Finset.card_range] at this
    exact this
  refine hinf (k.natAbs * n) (by simp [hk, n0.ne']) ?_
  rw [pow_mul]
  rcases Int.natAbs_eq k with e | e <;> rw [e] at hall
  · rwa [zpow_natCast] at hall
  · rwa [zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at hall

end
end ArtinAllFieldsProofs.NontrivialInertiaCharacter
