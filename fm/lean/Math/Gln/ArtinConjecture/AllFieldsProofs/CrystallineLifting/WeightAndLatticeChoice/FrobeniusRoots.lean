import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.WeightAndLatticeChoice.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusElementsDegree
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.ExteriorPowerPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Conjugation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves

noncomputable section
namespace ArtinAllFieldsProofs.WeightLatticeChoice
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath Polynomial
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem frobeniusMatrix_restrict_pow {H H' : Subgroup (PadicHodge.Γ p)} (le : H' ≤ H) {ρ : PadicHodge.LRep p n} {f : ℕ}
    {A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (m : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ (f * m) (A ^ m) := by
  obtain ⟨W, hW, e⟩ := h
  refine ⟨W, fun g hg => hW g (le hg), ?_⟩
  induction m with
  | zero => rw [Nat.mul_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), mul_one]; simp
  | succ m ih =>
    have c : ∀ (k : ℕ) (a : PadicHodge.Qp p), (⇑(PadicHodge.coeffTensorMap (PadicHodge.Qp p) (PadicHodge.φB (p := p))))^[k] (algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p) a) =
        algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p) a := fun k a => Function.iterate_fixed (AlgHom.commutes _ a) k
    let Φ : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p := ((PadicHodge.coeffTensorMap (PadicHodge.Qp p) (PadicHodge.φB (p := p))).toRingHom : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) ^ f
    have hΦ : (⇑Φ : EichlerShimuraIwahori.BQ p → EichlerShimuraIwahori.BQ p) = (⇑(PadicHodge.coeffTensorMap (PadicHodge.Qp p) (PadicHodge.φB (p := p))))^[f] := by
      rw [RingHom.coe_pow]; rfl
    rw [Nat.mul_succ, Nat.add_comm (f * m), Function.iterate_add, ← Matrix.map_map, ih, ← hΦ, Matrix.map_mul,
      hΦ, e, Matrix.map_map, pow_succ', Matrix.map_mul, ← mul_assoc]
    congr 1
    funext i j
    exact c f _

theorem charpoly_pow {A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {r : Fin n → PadicHodge.Qp p}
    (h : A.charpoly = ∏ j, (X - C (r j))) (m : ℕ) (inj : Function.Injective fun j => r j ^ m) :
    (A ^ m).charpoly = ∏ j, (X - C (r j ^ m)) := by
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (Matrix.charpoly_monic _) ?_ ?_)
  · refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C inj).set_pairwise _) fun j _ => ?_
    refine dvd_iff_isRoot.2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 (spectrum.pow_mem_pow A m ?_))
    refine Matrix.mem_spectrum_iff_isRoot_charpoly.2 ?_
    rw [h, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · rw [natDegree_prod _ _ fun j _ => X_sub_C_ne_zero _, Matrix.charpoly_natDegree_eq_dim,
      Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
    simp

theorem crys_eps {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) :
    PadicHodge.Crys H (SemistableCompatibility.ch1 (PadicHodge.epsL (p := p))) :=
  ((PadicHodge.local_admissibility_laws p).twist 1 H 1 (SemistableCompatibility.ch1 PadicHodge.epsL) 1 fun g _ => by
    ext i j; fin_cases i; fin_cases j; simp [PadicHodge.dgL]).1 ((PadicHodge.local_admissibility_laws p).triv 1 H hH).1

theorem frobeniusMatrix_character_pow {H : Subgroup (PadicHodge.Γ p)} {f : ℕ} {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {c : PadicHodge.Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 χ) f (Matrix.scalar (Fin 1) c)) :
    ∀ k : ℕ, EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (χ ^ k)) f (Matrix.scalar (Fin 1) (c ^ k))
  | 0 => by rw [pow_zero, pow_zero]; exact PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_one H f
  | k + 1 => by rw [pow_succ, pow_succ]; exact PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_mul (EichlerShimuraIwahori.laws_holds p) H f _ _ _ _ (frobeniusMatrix_character_pow h k) h

theorem crys_pow {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ}
    (h : PadicHodge.Crys H (SemistableCompatibility.ch1 χ)) : ∀ k : ℕ, PadicHodge.Crys H (SemistableCompatibility.ch1 (χ ^ k))
  | 0 => by
    rw [pow_zero]
    have e : SemistableCompatibility.ch1 (1 : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) = 1 := by
      funext g; ext i j; fin_cases i; fin_cases j; simp [PadicHodge.dgL]
    rw [e]; exact ((PadicHodge.local_admissibility_laws p).triv 1 H hH).1
  | k + 1 => by rw [pow_succ]; exact PeriodModule.PeriodDataCongruence.crys_mul H _ _ (crys_pow hH h k) h

theorem frobeniusMatrix_cyclotomic_zpow (a : ℤ) :
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (SemistableCompatibility.ch1 (PadicHodge.epsL (p := p) ^ a)) 2 (Matrix.scalar (Fin 1) ((p : PadicHodge.Qp p) ^ (-2 * a))) := by
  have h := PeriodModule.cycFAll p (H0 p) 2
  obtain ⟨k, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast]
    convert frobeniusMatrix_character_pow h k using 2
    rw [← zpow_natCast ((p : PadicHodge.Qp p) ^ 2)⁻¹ k, ← zpow_natCast (p : PadicHodge.Qp p) 2, ← zpow_neg, ← zpow_mul]; rfl
  · rw [zpow_neg, zpow_natCast]
    convert PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_inv (EichlerShimuraIwahori.laws_holds p) (H0 p) 2 isOpen_H0 residueDegree_baseGroup_two _ _ (crys_pow isOpen_H0 (crys_eps isOpen_H0) k)
      (frobeniusMatrix_character_pow h k) using 2
    rw [← zpow_natCast ((p : PadicHodge.Qp p) ^ 2)⁻¹ k, ← zpow_natCast (p : PadicHodge.Qp p) 2, ← zpow_neg, inv_zpow', neg_neg, ← zpow_mul]
    congr 1
    push_cast
    ring

theorem frobeniusMatrix_unramified {u : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {z : PadicHodge.Qp p} (h : IsUnr u z) :
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (SemistableCompatibility.ch1 u) 2 (Matrix.scalar (Fin 1) z) := by
  obtain ⟨w, hw⟩ := Blk.deg_surjective (p := p) 2
  have hd : HasDeg (Blk.gal w) 2 := (Blk.exists_weil_iff _ 2).1 ⟨w, rfl, by simpa using hw⟩
  have hm : Blk.gal w ∈ H0 p := gal_mem_of_even (m := 1) (by simpa using hw)
  have := (EichlerShimuraIwahori.laws_holds p).unr 1 (H0 p) (SemistableCompatibility.ch1 u) 2 _ residueDegree_baseGroup_two h.rep
    (fun g hg h0 => by ext i j; fin_cases i; fin_cases j; simp [PadicHodge.dgL, h.inert g hg h0]) hm ((deg_iff _ _).2 hd)
  convert this using 1
  ext i j; fin_cases i; fin_cases j; simp [PadicHodge.dgL, h.frob _ hm ((deg_iff _ _).2 hd)]

def rt (h : Fin (n + 1) → ℤ) (w : ℕ) (j : Fin (n + 1)) : PadicHodge.Qp p :=
  (p : PadicHodge.Qp p) ^ (-2 * h j - if j = Fin.last n then (w : ℤ) else 0) * (1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1)

def ps (h : Fin (n + 1) → ℤ) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (w : ℕ)
    (j : Fin (n + 1)) (g : PadicHodge.Γ p) : (PadicHodge.Qp p)ˣ :=
  PadicHodge.epsL g ^ h j * u j g * (if j = Fin.last n then χ g ^ w else 1)

theorem frobeniusMatrix_eq_scalar_root (h : Fin (n + 1) → ℤ) {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ}
    (hχ : IsChi χ) (j : Fin (n + 1)) (hu : IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ) :
    EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (SemistableCompatibility.ch1 (ps h χ u w j)) 2 (Matrix.scalar (Fin 1) (rt h w j)) := by
  have h1 := PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_mul (EichlerShimuraIwahori.laws_holds p) (H0 p) 2 _ _ _ _ (frobeniusMatrix_cyclotomic_zpow (h j)) (frobeniusMatrix_unramified hu)
  have p0 : (p : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  by_cases hj : j = Fin.last n
  · have e : ps h χ u w j = PadicHodge.epsL ^ h j * u j * χ ^ w := by funext g; simp [ps, hj]
    rw [e]
    convert PeriodModule.PeriodDataCongruence.frobeniusMatrix_character_mul (EichlerShimuraIwahori.laws_holds p) (H0 p) 2 _ _ _ _ h1 (frobeniusMatrix_character_pow hχ.root w) using 2
    rw [rt, if_pos hj, zpow_sub₀ p0, zpow_natCast, inv_pow, div_eq_mul_inv]; ring
  · have e : ps h χ u w j = PadicHodge.epsL ^ h j * u j := by funext g; simp [ps, hj]
    rw [e]
    simpa [rt, hj] using h1

theorem frobeniusRoot_unique (h : Fin (n + 1) → ℤ) {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {u : Fin (n + 1) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ}
    (hχ : IsChi χ) (j : Fin (n + 1)) (hu : IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))) {w : ℕ}
    {r : PadicHodge.Qp p} (hr : EichlerShimuraIwahori.HasFrobeniusMatrix (H0 p) (SemistableCompatibility.ch1 (ps h χ u w j)) 2 (Matrix.scalar (Fin 1) r)) : r = rt h w j := by
  obtain ⟨X, hX⟩ := (EichlerShimuraIwahori.laws_holds p).uniq _ _ _ _ _ _ isOpen_H0 residueDegree_baseGroup_two (frobeniusMatrix_eq_scalar_root h hχ j hu w) hr
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p) => M 0 0) hX
  simp [Matrix.mul_apply, mul_comm] at this
  rcases this with e | e
  · exact e
  · have d := X.isUnit.map (Matrix.detMonoidHom)
    simp [e] at d

theorem norm_frobeniusRoot_pow (h : Fin (n + 1) → ℤ) (w : ℕ) (j : Fin (n + 1)) (m : ℕ) :
    ‖(rt h w j : PadicHodge.Qp p) ^ m‖ = (p : ℝ) ^ ((m : ℤ) * (2 * h j + if j = Fin.last n then (w : ℤ) else 0)) := by
  have hp : ‖(p : PadicHodge.Qp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have hz : ‖1 + (p : PadicHodge.Qp p)‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact norm_p_lt.1.ne'), norm_one,
      max_eq_left norm_p_lt.1.le]
  rw [rt, norm_pow, norm_mul, norm_zpow, norm_pow, hz, one_pow, mul_one, hp, inv_zpow', ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem one_add_prime_pow_two_pow_injective {m : ℕ} (hm : 0 < m) {i j : ℕ}
    (h : ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (i + 1)) ^ m = ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j + 1)) ^ m) : i = j := by
  rw [← pow_mul, ← pow_mul] at h
  have h' : (1 + p) ^ (2 ^ (i + 1) * m) = (1 + p) ^ (2 ^ (j + 1) * m) := by exact_mod_cast h
  have := Nat.pow_right_injective (by have := (Fact.out : p.Prime).two_le; omega) h'
  have := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hm this)
  omega

theorem rt_pow_injective (h : Fin (n + 1) → ℤ) (w : ℕ) {m : ℕ} (hm : 0 < m) :
    Function.Injective fun j => (rt h w j : PadicHodge.Qp p) ^ m := by
  intro i j e
  have en := congrArg (fun x => ‖x‖) e
  simp only [norm_frobeniusRoot_pow] at en
  have hp := (Fact.out : p.Prime)
  have ee : (m : ℤ) * (2 * h i + if i = Fin.last n then (w : ℤ) else 0) =
      (m : ℤ) * (2 * h j + if j = Fin.last n then (w : ℤ) else 0) :=
    zpow_right_injective₀ (by exact_mod_cast hp.pos) (by exact_mod_cast hp.one_lt.ne') en
  have ee' := mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) ee
  simp only [rt, mul_pow] at e
  rw [show -2 * h i - (if i = Fin.last n then (w : ℤ) else 0) = -2 * h j - if j = Fin.last n then (w : ℤ) else 0 by
    linarith] at e
  exact Fin.ext (one_add_prime_pow_two_pow_injective hm (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))) e))

end ArtinAllFieldsProofs.WeightLatticeChoice
