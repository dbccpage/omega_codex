import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.Main
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


theorem kill_fixes {m₀ : ℕ} (D : Dat (p := p) m₀) (𝒦₁ : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] 𝒦₁]
    {Q : Type} [Group Q] [Finite Q] (hQ : Module.finrank ℚ_[p] 𝒦₁ * Nat.card Q ≤ m₀)
    (f : 𝒦₁.fixingSubgroup →* Q) (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hL : ∀ x ∈ L, ∀ g ∈ f.ker, (g : Gal((PadicAlgCl p)/ℚ_[p])) x = x)
    (τ : Gal((PadicAlgCl p)/ℚ_[p])) (ht : τ ∈ (D.K2 𝒦₁).fixingSubgroup) {r : ℕ} (hr : p.Coprime r)
    (htL : ∀ x ∈ L, (τ ^ r) x = x) (hLt : ∀ x ∈ L, τ x ∈ L) : ∀ x ∈ L, τ x = x := by
  have hpp := hp.out
  have hdegL : ∀ x ∈ L, (minpoly ℚ_[p] x).natDegree ≤ m₀ := fun x hx =>
    (natDegree_minpoly_le_of_fixed_by_ker 𝒦₁ f (hL x hx)).trans hQ
  have hcoreL : ∀ j : ℕ, ∀ x ∈ L, x ≠ 0 → ‖(τ ^ j) x - x‖ < ‖x‖ := by
    intro j x hx hx0
    have hj : τ ^ j ∈ (D.K2 𝒦₁).fixingSubgroup := pow_mem ht j
    rw [IntermediateField.mem_fixingSubgroup_iff] at hj
    exact core D.he D.hπ D.hM D.hM0 D.hζ (τ ^ j) (hj _ (D.pi_K2 𝒦₁)) (hj _ (D.zeta_K2 𝒦₁)) hx0 (hdegL x hx)
  have hLτj : ∀ j : ℕ, ∀ x ∈ L, (τ ^ j) x ∈ L := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ', AlgEquiv.mul_apply]; exact hLt _ (ih x hx)
  set K := m₀.factorial with hK
  have hK0 : K ≠ 0 := Nat.factorial_ne_zero m₀
  have hdisc : ∀ x ∈ L, x ≠ 0 → ∃ w : ℤ, ‖x‖ ^ K = (p : ℝ) ^ w := by
    intro x hx hx0
    obtain ⟨v, hv⟩ := norm_pow_natDegree_zpow hx0
    have hm : (minpoly ℚ_[p] x).natDegree ∣ K :=
      Nat.dvd_factorial (minpoly.natDegree_pos (isIntegral x)) (hdegL x hx)
    obtain ⟨q, hq⟩ := hm
    refine ⟨-v * q, ?_⟩
    rw [hq, pow_mul, hv, ← zpow_natCast, ← zpow_mul]
  have hr0 : (r : (PadicAlgCl p)) ≠ 0 := by
    intro h
    have := norm_natCast_eq_one (p := p) hr
    rw [h, norm_zero] at this
    exact zero_ne_one this
  set A : (PadicAlgCl p) → (PadicAlgCl p) := fun x => (r : (PadicAlgCl p))⁻¹ * ∑ j ∈ Finset.range r, (τ ^ j) x with hA
  have hAmem : ∀ x ∈ L, A x ∈ L := fun x hx =>
    mul_mem (inv_mem (natCast_mem L r)) (sum_mem fun j _ => hLτj j x hx)
  have hAfix : ∀ x ∈ L, τ (A x) = A x := by
    intro x hx
    have key : ∑ j ∈ Finset.range r, (τ ^ (j + 1)) x + (τ ^ 0) x =
        ∑ j ∈ Finset.range r, (τ ^ j) x + (τ ^ r) x := by
      rw [← Finset.sum_range_succ' (fun j => (τ ^ j) x) r, Finset.sum_range_succ]
    rw [htL x hx, pow_zero, AlgEquiv.one_apply, add_right_cancel_iff] at key
    simp only [hA, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    rw [← key]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', AlgEquiv.mul_apply]
  have hAclose : ∀ x ∈ L, x ≠ 0 → ‖x - A x‖ < ‖x‖ := by
    intro x hx hx0
    have h1 : x - A x = (r : (PadicAlgCl p))⁻¹ * ∑ j ∈ Finset.range r, (x - (τ ^ j) x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
    rw [h1, norm_mul, norm_inv, norm_natCast_eq_one hr, inv_one, one_mul]
    exact norm_sum_lt _ _ (norm_pos_iff.2 hx0) fun j _ => by rw [norm_sub_rev]; exact hcoreL j x hx hx0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hcontr : ∀ n : ℕ, ∀ x ∈ L, ‖τ x - x‖ ^ K ≤ ((p : ℝ)⁻¹) ^ n * ‖x‖ ^ K := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_gal_sub_le τ x) K
    | succ n ih =>
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, sub_zero, norm_zero, zero_pow hK0, mul_zero]
      set x' := x - A x with hx'
      have hx'L : x' ∈ L := sub_mem hx (hAmem x hx)
      have hsame : τ x' - x' = τ x - x := by
        rw [hx', map_sub, hAfix x hx]; ring
      by_cases hx'0 : x' = 0
      · rw [← hsame, hx'0, map_zero, sub_zero, norm_zero, zero_pow hK0]
        positivity
      have h1 := ih x' hx'L
      rw [hsame] at h1
      have hlt : ‖x'‖ ^ K < ‖x‖ ^ K := pow_lt_pow_left₀ (hAclose x hx hx0) (norm_nonneg _) hK0
      obtain ⟨w', hw'⟩ := hdisc x' hx'L hx'0
      obtain ⟨w, hw⟩ := hdisc x hx hx0
      rw [hw', hw] at hlt
      have hww : w' ≤ w - 1 := by
        have := (zpow_lt_zpow_iff_right₀ hp1).1 hlt
        omega
      have h2 : ‖x'‖ ^ K ≤ (p : ℝ)⁻¹ * ‖x‖ ^ K := by
        rw [hw', hw]
        calc (p : ℝ) ^ w' ≤ (p : ℝ) ^ (w - 1) := zpow_le_zpow_right₀ hp1.le hww
          _ = (p : ℝ)⁻¹ * (p : ℝ) ^ w := by
            rw [zpow_sub₀ (by positivity), zpow_one, div_eq_inv_mul]
      calc ‖τ x - x‖ ^ K ≤ ((p : ℝ)⁻¹) ^ n * ‖x'‖ ^ K := h1
        _ ≤ ((p : ℝ)⁻¹) ^ n * ((p : ℝ)⁻¹ * ‖x‖ ^ K) := by gcongr
        _ = ((p : ℝ)⁻¹) ^ (n + 1) * ‖x‖ ^ K := by rw [pow_succ]; ring
  intro x hx
  by_contra hne
  have ha : 0 < ‖τ x - x‖ ^ K := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) K
  have hb : 0 < ‖x‖ ^ K := by
    rcases (pow_nonneg (norm_nonneg x) K).lt_or_eq with h | h
    · exact h
    · have := hcontr 0 x hx
      rw [← h, mul_zero] at this
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hb) (inv_lt_one_of_one_lt₀ hp1)
  have := hcontr n x hx
  have h3 : ((p : ℝ)⁻¹) ^ n * ‖x‖ ^ K < ‖τ x - x‖ ^ K := by
    rwa [lt_div_iff₀ hb] at hn
  linarith

theorem tame_kill' (𝒦₁ : PField p) (h1 : Plain 𝒦₁) (B : ℕ) :
    ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
      ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ B → ∀ f : 𝒦₁.fixingSubgroup →* Q,
        IsOpen (f.ker : Set 𝒦₁.fixingSubgroup) → ∀ s : 𝒦₁.fixingSubgroup, s.1 ∈ 𝒦₂.fixingSubgroup →
          ∃ k : ℕ, f s ^ p ^ k = 1 := by
  have hfd := h1.fd
  obtain ⟨D⟩ := dat_exists (p := p) (Module.finrank ℚ_[p] 𝒦₁ * B)
  refine ⟨D.K2 𝒦₁, D.tower_property_of_datum 𝒦₁, D.plain 𝒦₁ h1, ?_⟩
  intro Q _ _ hQB f hf s hs
  set N' : Subgroup Gal((PadicAlgCl p)/ℚ_[p]) := f.ker.map 𝒦₁.fixingSubgroup.subtype with hN'
  have hNopen : IsOpen (N' : Set Gal((PadicAlgCl p)/ℚ_[p])) := by
    rw [hN', Subgroup.coe_map]
    exact (IsOpen.isOpenMap_subtype_val (IntermediateField.fixingSubgroup_isOpen 𝒦₁)) _ hf
  have hNclosed := Subgroup.isClosed_of_isOpen N' hNopen
  set H : ClosedSubgroup Gal((PadicAlgCl p)/ℚ_[p]) := ⟨N', hNclosed⟩ with hH
  set L := IntermediateField.fixedField (H : Subgroup Gal((PadicAlgCl p)/ℚ_[p])) with hL
  have hgal : L.fixingSubgroup = N' := InfiniteGalois.fixingSubgroup_fixedField H
  have hLfix : ∀ x ∈ L, ∀ g ∈ f.ker, (g : Gal((PadicAlgCl p)/ℚ_[p])) x = x := fun x hx g hg =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx g.1 (Subgroup.mem_map_of_mem _ hg)
  set o := orderOf (f s) with ho
  have ho0 : 0 < o := orderOf_pos (f s)
  set a := o.factorization p with ha
  set r := o / p ^ a with hr
  have hpr : p.Coprime r := Nat.coprime_ordCompl hp.out ho0.ne'
  have hor : p ^ a * r = o := Nat.ordProj_mul_ordCompl_eq_self o p
  set t := s ^ p ^ a with htdef
  have ht : t.1 ∈ (D.K2 𝒦₁).fixingSubgroup := by
    rw [htdef, Subgroup.coe_pow]; exact pow_mem hs _
  have htr : t ^ r ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, htdef, map_pow, ← pow_mul, hor, ho, pow_orderOf_eq_one]
  have htL : ∀ x ∈ L, (t.1 ^ r) x = x := fun x hx => by
    have := hLfix x hx _ htr
    rwa [Subgroup.coe_pow] at this
  have hLt : ∀ x ∈ L, t.1 x ∈ L := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.1 hg
    have hk : t⁻¹ * g' * t ∈ f.ker := by
      rw [MonoidHom.mem_ker] at hg' ⊢
      rw [map_mul, map_mul, hg', mul_one, map_inv, inv_mul_cancel]
    have h2 := hLfix x hx _ hk
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      AlgEquiv.aut_inv] at h2
    have h3 := congrArg (fun z => (t : Gal((PadicAlgCl p)/ℚ_[p])) z) h2
    simp only [AlgEquiv.apply_symm_apply] at h3
    exact h3
  have hfix := kill_fixes D 𝒦₁ (Nat.mul_le_mul_left _ hQB) f L hLfix t.1 ht hpr htL hLt
  have htN : t.1 ∈ N' := by
    rw [← hgal, IntermediateField.mem_fixingSubgroup_iff]
    exact hfix
  obtain ⟨g, hg, hgt⟩ := Subgroup.mem_map.1 htN
  have hgt' : g = t := Subtype.ext hgt
  refine ⟨a, ?_⟩
  rw [← map_pow, ← htdef, ← hgt']
  exact hg

end ArtinAllFieldsProofs.TameRamificationKillingField
