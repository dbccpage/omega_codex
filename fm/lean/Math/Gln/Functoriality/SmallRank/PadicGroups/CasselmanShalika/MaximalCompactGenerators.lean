import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriBruhatDecomposition
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
theorem mon_of {m : OddUnitaryAtPlace n v} (hK : m ∈ OddUnitaryIntegralSubgroup n v) (π : Equiv.Perm (Wh.FlagIndex n)) (h1 : ∀ a, π a.rev = (π a).rev)
    (h2 : ∀ a, Wh.Sg m a (π a)) : Mon m ((ixE n).symm.permCongr π) (fun _ => 0) := by
  have en : ∀ a, ‖Wh.M m a (π a)‖ = 1 := fun a => by
    obtain ⟨i, rfl⟩ := (ixE n).surjective a
    obtain ⟨j, hj⟩ := (ixE n).surjective (π (ixE n i))
    have x : ‖Wh.M m (ixE n i) (π (ixE n i))‖ ≤ 1 := by rw [← hj, Wh.flagMatrix_apply_index]; exact mem_oddUnitaryIntegralSubgroup_iff.1 hK _ _
    have y : ‖Wh.M m⁻¹ (π (ixE n i)) (ixE n i)‖ ≤ 1 := by rw [← hj, Wh.flagMatrix_apply_index]; exact mem_oddUnitaryIntegralSubgroup_iff.1 (inv_mem hK) _ _
    have e : ‖Wh.M m (ixE n i) (π (ixE n i))‖ * ‖Wh.M m⁻¹ (π (ixE n i)) (ixE n i)‖ = 1 := by
      rw [← norm_mul, (h2 _).one, norm_one]
    refine x.antisymm ?_
    nlinarith [norm_nonneg (Wh.M m (ixE n i) (π (ixE n i))), norm_nonneg (Wh.M m⁻¹ (π (ixE n i)) (ixE n i))]
  have sg : ∀ i, (ixE n).symm.permCongr π i = (ixE n).symm (π (ixE n i)) := fun i => rfl
  refine ⟨fun i j => ?_, fun i => ?_, fun i => by simp⟩
  · rw [← Wh.flagMatrix_apply_index, sg]
    by_cases e : j = (ixE n).symm (π (ixE n i))
    · rw [if_pos e, e, Equiv.apply_symm_apply, en]; simp
    · rw [if_neg e, h2 _ _ fun z => e (by rw [← z]; simp), norm_zero]
  · rw [sg, sg, indexEquiv_swap, h1, Equiv.symm_apply_eq, indexEquiv_swap]; simp
theorem exists_pp_eq_of_le {z : ℤ} (h : -(n : ℤ) ≤ z) (h' : z ≤ n) : ∃ i : OddUnitaryIndex n, pp i = z :=
  ⟨(ixE n).symm ⟨(n - z).toNat, by omega⟩, by rw [pp_ixE_symm]; simp; omega⟩
theorem εG_a {a b : SymplecticIndex₂ n} (h : a ≠ b) : εG a b (l a) = 1 := by rw [εG_eq h, position_isotropic_eq_weight, if_pos (.inl rfl)]
theorem εG_b {a b : SymplecticIndex₂ n} (h : a ≠ b) : εG a b (l b) = -1 := by
  have e := eq_iff_borelWeight_eq.not.1 h; have := borelWeight_bounds b
  rw [εG_eq h, position_isotropic_eq_weight, if_neg (by push Not; exact ⟨fun z => e z.symm, by omega⟩)]; simp
theorem εG_τ {a b : SymplecticIndex₂ n} (h : a ≠ b) (i : OddUnitaryIndex n) : εG a b (τG h i) = -εG a b i := by
  rw [P_τG h (indexSign_swap h), εG_a h, εG_b h]; ring
theorem τG_τG {a b : SymplecticIndex₂ n} (h : a ≠ b) (i : OddUnitaryIndex n) : τG h (τG h i) = i := by
  rcases i with c | c
  · exact congrArg Sum.inl (τ_τ h c)
  · rfl
variable {Γ : Subgroup (OddUnitaryAtPlace n v)}
theorem s_mem (hA : ∀ (a b : SymplecticIndex₂ n) (h : a ≠ b) (e : b ≠ a.swap), wtB n a = wtB n b + 1 → sA h e ∈ Γ)
    (hB : ∀ a : SymplecticIndex₂ n, wtB n a = 1 → mA a 1 one_ne_zero ∈ Γ) {a b : SymplecticIndex₂ n} (r : IsSimpleAffineRoot₂ a b 0) :
    ∃ s ∈ Γ, Mon s (τG r.ne) (fun _ => 0) := by
  rcases r with ⟨-, r⟩ | ⟨-, rfl, r⟩ | ⟨h, -⟩
  · exact ⟨_, hA a b _ (nsw r) r, mon_sA _ (nsw r)⟩
  · exact ⟨_, hB a r, by simpa using monomial_monomialElement (v := v) a (u := 1) one_ne_zero (k := 0) (by simp)⟩
  · exact absurd h (by norm_num)
theorem sorted {σ : Equiv.Perm (OddUnitaryIndex n)} (h1 : ∀ i, σ (sw i) = sw (σ i))
    (H : ∀ a b, IsSimpleAffineRoot₂ a b 0 → pp (σ (l b)) < pp (σ (l a))) : σ = 1 := by
  have P : ∀ i, pp (σ (sw i)) = -pp (σ i) := fun i => by rw [h1, pp_sw]
  have o0 : pp (σ o : OddUnitaryIndex n) = 0 := by have := P o; rw [indexSwap_middle] at this; omega
  have st2 : ∀ c : SymplecticIndex₂ n, pp (l c) = 1 → 1 ≤ pp (σ (l c)) := fun c e => by
    have p := H c c.swap (.inr (.inl ⟨rfl, rfl, e⟩))
    have q := P (l c)
    rw [indexSwap_isotropic] at q
    omega
  have st : ∀ c j : OddUnitaryIndex n, pp c = pp j + 1 → pp (σ j) + 1 ≤ pp (σ c) := by
    rintro (c | c) (j | j) e
    · have := H c j (.inl ⟨rfl, e⟩)
      show pp (σ (l j)) + 1 ≤ pp (σ (l c)); omega
    · have := st2 c (by rw [show pp (l c) = _ from e]; rfl)
      show pp (σ o) + 1 ≤ pp (σ (l c)); omega
    · have x : pp (o : OddUnitaryIndex n) = pp (l j) + 1 := e
      rw [pp_o_eq_zero] at x
      have := st2 j.swap (by rw [position_isotropic_eq_weight, borelWeight_swap_eq_neg, ← position_isotropic_eq_weight]; omega)
      have q := P (l j)
      rw [indexSwap_isotropic] at q
      show pp (σ (l j)) + 1 ≤ pp (σ o); omega
    · have : pp (Sum.inr c : OddUnitaryIndex n) = pp (Sum.inr j : OddUnitaryIndex n) := rfl
      omega
  have mono : ∀ (k : ℕ) (i j : OddUnitaryIndex n), pp i = pp j + k → pp (σ j) - pp j ≤ pp (σ i) - pp i := fun k => by
    induction k with
    | zero => intro i j e; rw [eq_iff_position_eq.2 (by simpa using e : i = j |> fun _ => pp i = pp j)]
    | succ k ih =>
      intro i j e
      have := neg_le_position_and_le i; have := neg_le_position_and_le j
      obtain ⟨c, hc⟩ := exists_pp_eq_of_le (n := n) (z := pp j + 1) (by omega) (by push_cast at e; omega)
      have := ih i c (by push_cast at e; omega); have := st c j hc; omega
  obtain ⟨t, ht⟩ := exists_pp_eq_of_le (n := n) (z := n) (by omega) le_rfl
  have z : ∀ i, σ i = i := fun i => by
    have := neg_le_position_and_le i; have := neg_le_position_and_le (σ t); have := pp_sw t; have := P t
    have := mono (n - pp i).toNat t i (by omega)
    have := mono (pp i + n).toNat i (sw t) (by omega)
    exact eq_iff_position_eq.2 (by omega)
  exact Equiv.ext z
theorem mon_mem (hI : UnitaryIwahori n v ≤ Γ)
    (hA : ∀ (a b : SymplecticIndex₂ n) (h : a ≠ b) (e : b ≠ a.swap), wtB n a = wtB n b + 1 → sA h e ∈ Γ)
    (hB : ∀ a : SymplecticIndex₂ n, wtB n a = 1 → mA a 1 one_ne_zero ∈ Γ) {g : OddUnitaryAtPlace n v} {σ} (M : Mon g σ (fun _ => 0)) : g ∈ Γ := by
  generalize hk : (∑ i, (pp (σ i) - pp i) ^ 2).toNat = k
  induction k using Nat.strong_induction_on generalizing g σ with | _ k ih => ?_
  by_cases H : ∃ a b, IsSimpleAffineRoot₂ a b 0 ∧ pp (σ (l a)) ≤ pp (σ (l b))
  · obtain ⟨a, b, r, c⟩ := H
    obtain ⟨s, hs, Ms⟩ := s_mem hA hB r
    have M' : Mon (s * g) (σ * τG r.ne) (fun _ => 0) := by simpa using Ms.mul M
    have ab := r.ne
    have hP : ∀ i, pp (σ (sw i)) = -pp (σ i) := fun i => by rw [M.2.1, pp_sw]
    have l1 : ∀ i, pp (σ (τG ab i)) = pp (σ i) - (pp (σ (l a)) - pp (σ (l b))) * εG a b i :=
      P_τG ab (P := fun i => pp (σ i)) hP
    have l2 := P_τG ab (P := pp) pp_sw
    generalize hδ : pp (σ (l a)) - pp (σ (l b)) = δ at l1
    generalize hD : pp (l a) - pp (l b) = D at l2
    have δ0 : δ < 0 := lt_of_le_of_ne (by omega) fun z => ab (Sum.inl_injective (σ.injective (eq_iff_position_eq.2 (by show pp (σ (l a)) = pp (σ (l b)); omega))))
    have D0 : 0 < D := by
      rw [← hD, position_isotropic_eq_weight, position_isotropic_eq_weight]
      rcases r with ⟨-, r⟩ | ⟨-, rfl, r⟩ | ⟨h, -⟩
      · omega
      · rw [borelWeight_swap_eq_neg]; omega
      · exact absurd h (by norm_num)
    let f : OddUnitaryIndex n → ℤ := fun i => (pp (σ i) - δ * εG a b i - pp i) ^ 2 - (pp (σ i) - pp i) ^ 2
    have sf : ∀ i, f i + f (τG ab i) = 2 * (δ * D) * εG a b i ^ 2 := fun i => by
      simp only [f, εG_τ, l1, l2]; ring
    have t : ∑ i, (f i + f (τG ab i)) < 0 := by
      simp only [sf]
      have q := mul_neg_of_neg_of_pos δ0 D0
      refine (Finset.sum_lt_sum (g := fun _ => 0) (fun i _ => by nlinarith [sq_nonneg (εG a b i)])
        ⟨l a, Finset.mem_univ _, by rw [εG_a ab]; linarith⟩).trans_eq (by simp)
    rw [Finset.sum_add_distrib, Equiv.sum_comp (τG ab) f] at t
    have nn : 0 ≤ ∑ i, (pp ((σ * τG ab) i) - pp i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have lt : ∑ i, (pp ((σ * τG ab) i) - pp i) ^ 2 < ∑ i, (pp (σ i) - pp i) ^ 2 := by
      simp only [Equiv.Perm.mul_apply, l1]
      rw [← sub_neg, ← Finset.sum_sub_distrib]; linarith
    have := ih _ (by omega) M' rfl
    rw [show g = s⁻¹ * (s * g) by group]
    exact mul_mem (inv_mem hs) this
  · push Not at H
    obtain rfl := sorted M.2.1 H
    exact hI (M.bd0 (fun _ => rfl) pp)
theorem maximalCompact_generated_iwahori_reflections : MaximalCompactIwahoriGeneration v n := fun Γ hI hA hB k hk => by
  obtain ⟨p, hp, q, hq, π, h1, h2⟩ := iwahori_bruhat_decomposition₂ k
  have := mon_mem hI hA hB (mon_of (mul_mem (mul_mem (I_le hp) hk) (I_le hq)) π h1 h2)
  rw [show k = p⁻¹ * (p * k * q) * q⁻¹ by group]
  exact mul_mem (mul_mem (inv_mem (hI hp)) this) (inv_mem (hI hq))
end UnitaryLift.UnitaryCasselmanShalika₂
