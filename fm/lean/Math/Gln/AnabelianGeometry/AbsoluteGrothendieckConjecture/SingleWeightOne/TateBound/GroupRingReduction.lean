import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingBound

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def reduceCoeffModPow (h ν N : ℕ) :
    AddMonoidAlgebra ℤ_[p] (LatticeModPrimePow p h ν) →+* AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν) :=
  AddMonoidAlgebra.mapRingHom (LatticeModPrimePow p h ν) (PadicInt.toZModPow N)

def exponentBoxLt (h K : ℕ) : Finset (Fin h →₀ ℕ) :=
  (Finset.univ : Finset (Fin h → Fin K)).image
    (fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))

theorem exponentBoxLt_mem {h K : ℕ} {L : Fin h →₀ ℕ} : L ∈ exponentBoxLt h K ↔ ∀ i, L i < K := by
  constructor
  · intro hL i
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hL
    exact (g i).2
  · intro hL
    refine Finset.mem_image.mpr ⟨fun i => ⟨L i, hL i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp [Finsupp.equivFunOnFinite]

def reducedAugMonomial (h ν N : ℕ) (L : Fin h →₀ ℕ) : AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν) :=
  reduceCoeffModPow h ν N (∏ i, basisElementSubOne p ν i ^ L i)

theorem reducedAugMonomial_add {h ν N : ℕ} (L L' : Fin h →₀ ℕ) :
    reducedAugMonomial (p := p) h ν N (L + L') = reducedAugMonomial h ν N L * reducedAugMonomial h ν N L' := by
  unfold reducedAugMonomial
  rw [← map_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, pow_add]

theorem reducedAugMonomial_zero {h ν N : ℕ} : reducedAugMonomial (p := p) h ν N 0 = 1 := by
  unfold reducedAugMonomial
  simp

theorem projToFiniteQuotientFun_p_pow_zero {N s : ℕ} (hs : N ≤ s) : ((p : ZMod (p ^ N))) ^ s = 0 := by
  have h1 : ((p : ZMod (p ^ N))) ^ N = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [← Nat.sub_add_cancel hs, pow_add, h1, mul_zero]

theorem reducedAugMonomial_big {h ν N : ℕ} (L : Fin h →₀ ℕ) (hL : ∃ i, p ^ ν * N ≤ L i) :
    reducedAugMonomial (p := p) h ν N L = 0 := by
  obtain ⟨i, hi⟩ := hL
  obtain ⟨y, hy⟩ := exists_prod_basisElementSubOne_pow_eq_prime_pow_mul (p := p) (ν := ν) L
  unfold reducedAugMonomial
  rw [hy, map_mul, map_pow, map_natCast]
  have hs : N ≤ ∑ j, L j / p ^ ν := by
    have h1 : N ≤ L i / p ^ ν := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _)]
      rw [mul_comm]; exact hi
    exact h1.trans (Finset.single_le_sum (f := fun j => L j / p ^ ν) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have : ((p : AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν))) ^ (∑ j, L j / p ^ ν) = 0 := by
    rw [← Nat.cast_pow]
    have e : ((p ^ (∑ j, L j / p ^ ν) : ℕ) : ZMod (p ^ N)) = 0 := by
      rw [Nat.cast_pow]; exact projToFiniteQuotientFun_p_pow_zero hs
    rw [← map_natCast (algebraMap (ZMod (p ^ N)) (AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν))),
      e, map_zero]
  rw [this, zero_mul]

def seriesToGroupAlgebraModPow (h ν N : ℕ) (f : padicIntMvPowerSeries p h) : AddMonoidAlgebra (ZMod (p ^ N)) (LatticeModPrimePow p h ν) :=
  ∑ L ∈ exponentBoxLt h (p ^ ν * N), (PadicInt.toZModPow N (coeff L f)) • reducedAugMonomial h ν N L

theorem seriesToGroupAlgebraModPow_congr {h ν N : ℕ} {f g : padicIntMvPowerSeries p h}
    (hfg : ∀ L ∈ exponentBoxLt h (p ^ ν * N),
      PadicInt.toZModPow N (coeff L f) = PadicInt.toZModPow N (coeff L g)) :
    seriesToGroupAlgebraModPow (p := p) h ν N f = seriesToGroupAlgebraModPow h ν N g := by
  unfold seriesToGroupAlgebraModPow
  exact Finset.sum_congr rfl fun L hL => by rw [hfg L hL]

theorem seriesToGroupAlgebraModPow_add {h ν N : ℕ} (f g : padicIntMvPowerSeries p h) :
    seriesToGroupAlgebraModPow (p := p) h ν N (f + g) = seriesToGroupAlgebraModPow h ν N f + seriesToGroupAlgebraModPow h ν N g := by
  unfold seriesToGroupAlgebraModPow
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun L _ => by rw [map_add, map_add, add_smul]

theorem seriesToGroupAlgebraModPow_one {h ν N : ℕ} (hN : 1 ≤ N) : seriesToGroupAlgebraModPow (p := p) h ν N 1 = 1 := by
  classical
  unfold seriesToGroupAlgebraModPow
  have h0 : (0 : Fin h →₀ ℕ) ∈ exponentBoxLt h (p ^ ν * N) :=
    exponentBoxLt_mem.mpr fun i => by
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      exact Nat.mul_pos (pow_pos hp.out.pos _) hN
  rw [Finset.sum_eq_single 0 (fun L _ hL => by rw [coeff_one, if_neg hL, map_zero, zero_smul])
    (fun h' => absurd h0 h'), coeff_one, if_pos rfl, map_one, one_smul, reducedAugMonomial_zero]

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
