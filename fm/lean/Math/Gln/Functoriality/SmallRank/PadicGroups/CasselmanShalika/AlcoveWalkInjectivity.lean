import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneData
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
namespace In
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
theorem oddUnitaryIndex_cases (i : OddUnitaryIndex n) : (∃ a, i = l a) ∨ i = o := by
  rcases i with a | u
  · exact .inl ⟨a, rfl⟩
  · exact .inr rfl
theorem base {σ : Equiv.Perm (OddUnitaryIndex n)} {d : OddUnitaryIndex n → ℤ} (h1 : ∀ i, Pg σ d (sw i) = -Pg σ d i)
    (H : ∀ a b m, IsSimpleAffineRoot₂ a b m → 0 < Pg σ d (l a) - Pg σ d (l b) + (2 * n + 1) * m) (i : OddUnitaryIndex n) : Pg σ d i = pp i := by
  generalize hP : Pg σ d = P at h1 H
  have o0 : P (o : OddUnitaryIndex n) = 0 := by have := h1 o; rw [indexSwap_middle] at this; omega
  have s : ∀ c : SymplecticIndex₂ n, P (l c.swap) = -P (l c) := fun c => h1 (l c)
  have step : ∀ i j : OddUnitaryIndex n, pp i = pp j + 1 → P j + 1 ≤ P i := by
    intro i j e
    rcases oddUnitaryIndex_cases i with ⟨a, rfl⟩ | rfl <;> rcases oddUnitaryIndex_cases j with ⟨b, rfl⟩ | rfl
    · have := H a b 0 (.inl ⟨rfl, e⟩); omega
    · rw [position_isotropic_eq_weight, pp_o_eq_zero] at e
      have := H a a.swap 0 (.inr (.inl ⟨rfl, rfl, by omega⟩))
      have := s a
      omega
    · rw [position_isotropic_eq_weight, pp_o_eq_zero] at e
      have := H b.swap b.swap.swap 0 (.inr (.inl ⟨rfl, rfl, by rw [borelWeight_swap_eq_neg]; omega⟩))
      have := s b
      rw [Sum.swap_swap] at *
      omega
    · rw [pp_o_eq_zero] at e; omega
  have mono : ∀ (k : ℕ) i j, pp i = pp j + k → P j - pp j ≤ P i - pp i := fun k => by
    induction k with
    | zero => intro i j e; rw [eq_iff_position_eq.2 (by simpa using e : pp i = pp j)]
    | succ k ih =>
      intro i j e
      have := neg_le_position_and_le i; have := neg_le_position_and_le j
      obtain ⟨c, hc⟩ := exists_pp_eq_of_le (n := n) (z := pp j + 1) (by omega) (by omega)
      have := ih i c (by push_cast at e; omega); have := step c j hc; omega
  obtain ⟨f, hf⟩ := exists_pp_eq_of_le (n := n) (z := -n) le_rfl (by omega)
  have Df : 0 ≤ P f - pp f := by
    rcases oddUnitaryIndex_cases f with ⟨c, rfl⟩ | rfl
    · have e : wtB n c = -n := hf
      have := H c c.swap 1 (.inr (.inr ⟨rfl, rfl, e⟩))
      have := s c
      rw [hf]; omega
    · rw [pp_o_eq_zero]; omega
  have a1 := h1 f
  have a2 := pp_sw f
  rw [hP] at *
  have := neg_le_position_and_le i
  have := mono (pp i + n).toNat i f (by omega)
  have := mono (n - pp i).toNat (sw f) i (by omega)
  omega
theorem iwahori_projection_monomial_injective (H : RankOneDatumShortAndAffineRoot) (un : IsOddUnramifiedInvolution v) {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
    (hs : Smooth π) {g : OddUnitaryAtPlace n v} {σ d} (M : Mon g σ d) : ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π g y) = 0 → y = 0 := by
  generalize hk : (∑ i, (Pg σ d i - pp i) ^ 2).toNat = k
  induction k using Nat.strong_induction_on generalizing g σ d with | _ k ih => ?_
  have sy : ∀ i, Pg σ d (sw i) - pp (sw i) = -(Pg σ d i - pp i) := fun i => by rw [M.sym, pp_sw]; ring
  by_cases Hh : ∃ a b m, IsSimpleAffineRoot₂ a b m ∧ Pg σ d (l a) - Pg σ d (l b) + (2 * n + 1) * m ≤ 0
  · obtain ⟨a, b, m, r, le⟩ := Hh
    generalize hδ : Pg σ d (l a) - Pg σ d (l b) + (2 * n + 1) * m = δ at le
    have := neg_le_position_and_le (σ (l a)); have := neg_le_position_and_le (σ (l b))
    have lt : δ < 0 := le.lt_of_ne fun z => by
      have e : pp (σ (l a)) - pp (σ (l b)) = (2 * n + 1) * (d (l a) - d (l b) + -m) := by
        simp only [Pg] at hδ; linarith
      have : d (l a) - d (l b) + -m = 0 := by
        by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      have e2 : pp (σ (l a)) = pp (σ (l b)) := by rw [this] at e; omega
      exact r.ne (Sum.inl_injective (σ.injective (eq_iff_position_eq.2 e2)))
    obtain ⟨R, -, Mi, Bx⟩ := dat H un r r.ne
    have M' := Mi.mul M
    have e : ∀ i, Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) i = Pg σ d i - δ * εG a b i := fun i => by
      have := P_τG r.ne M.sym i
      simp only [Pg, Equiv.Perm.mul_apply] at this hδ ⊢; rw [← hδ]; linear_combination this
    have pos : 0 < Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) (l a) -
        Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) (l b) + (2 * n + 1) * m := by
      rw [e, e, εG_a r.ne, εG_b r.ne]; linarith
    have K := SimpleAffineRootData.K r
    generalize hKK : wtB n a - wtB n b + (2 * n + 1) * m = K' at K
    intro y hy ev
    refine ih _ ?_ M' rfl y hy (R.inj hs I_cpt (ej_mem_fx _ _ _) ?_)
    · rw [← hk, Int.toNat_lt_toNat, ← sub_neg, ← Finset.sum_sub_distrib]
      · let f := fun i => (Pg σ d i - δ * εG a b i - pp i) ^ 2 - (Pg σ d i - pp i) ^ 2
        have s : ∀ i, f i + f (τG r.ne i) = 2 * δ * K' * εG a b i ^ 2 := fun i => by
          have := P_τG r.ne (P := fun i => Pg σ d i - pp i) sy i
          have q : Pg σ d (l a) - pp (l a) - (Pg σ d (l b) - pp (l b)) = δ - K' := by
            simp only [position_isotropic_eq_weight]; linarith
          simp only [q] at this
          simp only [f, εG_τ, show Pg σ d (τG r.ne i) = _ from eq_add_of_sub_eq this]; ring
        have dk : δ * K' < 0 := mul_neg_of_neg_of_pos lt K
        have t : ∑ i, (f i + f (τG r.ne i)) < 0 := by
          simp only [s]
          refine (Finset.sum_lt_sum (g := fun _ => 0)
            (fun i _ => by nlinarith [mul_nonneg (neg_pos.2 dk).le (sq_nonneg (εG a b i))])
            ⟨l a, Finset.mem_univ _, by rw [εG_a r.ne]; linarith⟩).trans_eq (by simp)
        rw [Finset.sum_add_distrib, Equiv.sum_comp (τG r.ne) f] at t
        simp only [e]; linarith
      · refine Finset.sum_pos' (fun i _ => sq_nonneg _) (by_contra fun z => ?_)
        push Not at z
        have z : ∀ i, Pg σ d i = pp i := fun i => by
          nlinarith [z i (Finset.mem_univ i), sq_nonneg (Pg σ d i - pp i)]
        rw [z, z, position_isotropic_eq_weight, position_isotropic_eq_weight] at hδ; linarith
    · have fix : ∀ x ∈ R.X, π x (π (R.s⁻¹ * g) y) = π (R.s⁻¹ * g) y := fun x hx => by
        rw [← pi_mul, show x * (R.s⁻¹ * g) = (R.s⁻¹ * g) * ((R.s⁻¹ * g)⁻¹ * x * (R.s⁻¹ * g)) by group, pi_mul,
          hy _ (M'.bd (Bx _ M'.sym pos x hx))]
      rw [R.step hs I_cpt _ fix, ← pi_mul, mul_inv_cancel_left]; exact ev
  · push Not at Hh
    have hb := base M.sym Hh
    have z : ∀ i, d i = 0 ∧ σ i = i := fun i => by
      have := neg_le_position_and_le i; have := neg_le_position_and_le (σ i)
      have e : pp (σ i) - (2 * n + 1) * d i = pp i := hb i
      have : d i = 0 := by by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      exact ⟨this, eq_iff_position_eq.2 (by simpa [this] using e)⟩
    obtain rfl : σ = 1 := Equiv.ext fun i => (z i).2
    obtain rfl : d = fun _ => 0 := funext fun i => (z i).1
    intro y hy ev
    rwa [hy _ (show g ∈ UnitaryIwahori n v from M.bd0 (fun _ => rfl) pp), ej_eq_self_of_mem_fx _ _ hy] at ev
end In
theorem inj : StInj := fun H F _ _ v _ _ n V _ _ π hs un μ y hy e => In.iwahori_projection_monomial_injective H un hs (Fr.mon_t μ) y hy e
end UnitaryLift.UnitaryCasselmanShalika₂
