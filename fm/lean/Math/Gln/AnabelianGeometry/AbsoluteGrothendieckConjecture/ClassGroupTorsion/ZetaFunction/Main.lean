import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.NormSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.NormKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.ZetaNumerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.PadicBound

namespace AbsoluteGrothendieck.ClassGroupPTorsion

theorem pRankBoundOfDivisorCount_of_newtonEulerProduct (hN : NewtonEulerProductLogDeriv) (hC : ClassesStatement) : PRankBoundOfDivisorCount := by
  intro p _ X σ P0 Pr q g ρ D hq h0 hdg hPr hfix hc hD hI
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hQ : ∀ r : ℕ, 1 ≤ r → 2 ≤ q ^ r := fun r hr => Nat.one_lt_pow (by omega) hq
  have h0' : ∀ r : ℕ, (σ ^ r) P0 = P0 := fun r => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h0 r
  have hfix' : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, 1 ≤ m → {x : X | ((σ ^ r) ^ m) x = x}.Finite := fun r hr m hm => by
    rw [← pow_mul]; exact hfix _ (Nat.mul_pos hr hm)
  have hcnt := fun r hr => mul_ncard_effective_eq_sum hN (σ ^ r) (PadicAlgCl p) (hfix' r hr)
  have hcls := fun r hr => hC X (σ ^ r) P0 Pr (q ^ r) g (hQ r hr) (h0' r) hdg (hcnt r hr).1 (hc r hr)
  obtain ⟨s, hs, he⟩ := exists_eq_prod_one_sub_pow_card_le (K := PadicAlgCl p) q hq g (fun r n => ((Eff (σ ^ r) n).ncard : PadicAlgCl p))
    (fun m => ({x : X | (σ ^ m) x = x}.ncard : PadicAlgCl p)) (fun r => (Nat.card (InvariantDegreeZeroClasses (σ ^ r) Pr) : PadicAlgCl p))
    (fun r hr => ⟨(hcnt r hr).2.1, fun n => by simpa only [pow_mul] using (hcnt r hr).2.2 n⟩)
    fun r hr n hn => by
      have := congrArg (Int.cast : ℤ → PadicAlgCl p) ((hcls r hr).2 n hn).1
      push_cast at this
      exact this
  have hj : ∀ j : ℕ, 1 ≤ p ^ j := fun j => Nat.one_le_pow _ _ hp
  refine (le_card_of_pow_dvd_prod_one_sub_pow p s ρ (fun j => Nat.card (InvariantDegreeZeroClasses (σ ^ p ^ j) Pr)) (fun j => ?_) (fun j => ?_)
    fun j => he _ (hj j)).trans hs
  · induction j with
    | zero => simp
    | succ j ih =>
      have hPr' := equivMapDomain_pow_mem hPr (p ^ j)
      have h1 := invariantClassNorm_surjective hN hC p hp (σ ^ p ^ j) P0 Pr _ g (hQ _ (hj j)) (h0' _) hdg hPr' (hfix' _ (hj j))
        (hc _ (hj j))
      have h2 := pow_dvd_card_ker_invariantClassNorm p hp (σ ^ p ^ j) Pr hdg hPr' ρ D (fun i => ⟨invariant_perm_pow (hD i).1 _, (hD i).2⟩) hI
      rw [pow_succ p j, pow_mul σ, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (invariantClassNorm _ Pr hPr' p).ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ h1).toEquiv, Nat.mul_succ, pow_add]
      exact mul_dvd_mul ih h2
  · have := (hcls _ (hj j)).1
    exact Nat.card_pos.ne'

end AbsoluteGrothendieck.ClassGroupPTorsion
