import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Cells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.ProductLowerBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isPrimitiveRoot_prime_pow (e : ℕ) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ e) := by
  have hpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ e) ℂ_[p])
    (Polynomial.degree_cyclotomic_pos (p ^ e) ℂ_[p] hpos).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff_charZero hpos).1 hz⟩

theorem X_pow_sub_one_eq_prod_range {ζ : ℂ_[p]} {q : ℕ} (hq : 0 < q) (h : IsPrimitiveRoot ζ q) :
    (X : ℂ_[p][X]) ^ q - 1 = ∏ a ∈ Finset.range q, (X - C (ζ ^ a)) := by
  classical
  rw [X_pow_sub_one_eq_prod hq h]
  have hinj : Set.InjOn (fun a : ℕ => ζ ^ a) (Finset.range q) := fun i hi j hj hij =>
    h.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hsub : (Finset.range q).image (fun a : ℕ => ζ ^ a) ⊆ nthRootsFinset q (1 : ℂ_[p]) := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_nthRootsFinset hq, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have heq : (Finset.range q).image (fun a : ℕ => ζ ^ a) = nthRootsFinset q (1 : ℂ_[p]) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [h.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← heq, Finset.prod_image hinj]

theorem one_add_X_pow_sub_one_eq_prod_primitiveRoot {ζ : ℂ_[p]} {q : ℕ} (hq : 0 < q) (h : IsPrimitiveRoot ζ q) :
    (1 + X : ℂ_[p][X]) ^ q - 1 = ∏ a ∈ Finset.range q, (X - C (ζ ^ a - 1)) := by
  have h1 := congrArg (Polynomial.aeval (1 + X : ℂ_[p][X])) (X_pow_sub_one_eq_prod_range p hq h)
  simp only [map_sub, map_pow, aeval_X, map_one, map_prod, aeval_C, algebraMap_eq] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [C_sub, C_1, C_pow]; ring

theorem norm_primitiveRoot_pow_sub_one_le {e : ℕ} {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ (p ^ e)) {ρ : ℝ} (hρ : ρ ≤ rho p e)
    {a : ℕ} (ha : a < p ^ e) : ‖ζ ^ a - 1‖ ≤ P p ρ := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp [(P_pos p _).le]
  rw [(AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rho_main (p := p)) e ζ h a hpos ha, P, neg_div]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_
  have : ρ ≤ rho p (e - padicValNat p a) := hρ.trans (rho_anti p (Nat.sub_le _ _))
  unfold rho at this
  linarith

theorem appr_mod_pow_of_le {e e' : ℕ} (he : e ≤ e') (x : ℤ_[p]) : ap p e' x % p ^ e = ap p e x := by
  have : NeZero (p ^ e') := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ap
  rw [← PadicInt.cast_toZModPow e e' he x, ZMod.cast_eq_val, ZMod.val_natCast]

theorem sum_choose_smul_X_pow (a N : ℕ) (ha : a < N) :
    ∑ k ∈ Finset.range N, ((a.choose k : ℕ) : ℂ_[p]) • (X : ℂ_[p][X]) ^ k = (1 + X) ^ a := by
  ext j
  rw [finsetSum_coeff, coeff_one_add_X_pow]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem levelBinomialFunction_eq_sum_modByMonic {e e' : ℕ} (he : e ≤ e') (om : ℂ_[p][X]) (hm : om.Monic)
    (hom : om = (1 + X) ^ (p ^ e) - 1) (hdeg : om.natDegree = p ^ e) (k : ℕ) (x : ℤ_[p]) :
    levelBinomialFunction p e k x = ∑ k' ∈ Finset.range (p ^ e'), (X ^ k' %ₘ om).coeff k * levelBinomialFunction p e' k' x := by
  set a' := ap p e' x
  have ha' : a' < p ^ e' := ap_lt p e' x
  have hsum : ∑ k' ∈ Finset.range (p ^ e'), (X ^ k' %ₘ om).coeff k * levelBinomialFunction p e' k' x =
      ((1 + X) ^ a' %ₘ om).coeff k := by
    rw [← sum_choose_smul_X_pow p a' _ ha', ← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]
    rfl
  rw [hsum]
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  have hmod : (1 + X : ℂ_[p][X]) ^ a' %ₘ om = (1 + X) ^ (ap p e x) := by
    have hdvd : om ∣ (1 + X : ℂ_[p][X]) ^ a' - (1 + X) ^ (ap p e x) := by
      have hsplit : a' = ap p e x + p ^ e * (a' / p ^ e) := by
        rw [← appr_mod_pow_of_le p he x]; exact (Nat.mod_add_div a' (p ^ e)).symm
      rw [hsplit, pow_add, pow_mul, ← mul_sub_one, hom]
      exact Dvd.dvd.mul_left (by simpa using sub_dvd_pow_sub_pow ((1 + X : ℂ_[p][X]) ^ p ^ e) 1 (a' / p ^ e)) _
    have h0 : ((1 + X : ℂ_[p][X]) ^ a' - (1 + X) ^ (ap p e x)) %ₘ om = 0 :=
      (modByMonic_eq_zero_iff_dvd hm).2 hdvd
    rw [sub_modByMonic, sub_eq_zero] at h0
    rw [h0, modByMonic_eq_self_iff hm, degree_eq_natDegree hm.ne_zero, hdeg]
    have hm1 : ((1 + X : ℂ_[p][X]) ^ ap p e x).Monic := by
      rw [add_comm, ← C_1]; exact (monic_X_add_C 1).pow _
    have hnd : ((1 + X : ℂ_[p][X]) ^ ap p e x).natDegree = ap p e x := by
      rw [add_comm, ← C_1, natDegree_pow, natDegree_X_add_C, mul_one]
    rw [degree_eq_natDegree hm1.ne_zero, hnd]; exact_mod_cast ap_lt p e x
  rw [hmod, coeff_one_add_X_pow]
  rfl

theorem nonneg_of_BB {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {e : ℕ} {ρ c : ℝ}
    (h : BB p μ e ρ c) : 0 ≤ c := by
  have := h (fun _ => 0) (fun _ => pow_pos (Fact.out : p.Prime).pos _)
    (LocallyConstant.const _ 1) (fun x => by simp [tens, levelBinomialFunction])
  exact le_trans (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => (P_pos p _).le)) this

theorem cyclotomic_reduction_holds : WeightedMassBoundLevelMono p := by
  intro ι _ μ e e' ρ c he hee' hρ hρe hB
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow p e
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  set om : ℂ_[p][X] := ∏ a ∈ Finset.range (p ^ e), (X - C (ζ ^ a - 1)) with hom
  have hm : om.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have hdeg : om.natDegree = p ^ e := by
    rw [hom, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hWB : IsWeightedBounded p ρ (P p (om.natDegree * ρ)) om := by
    rw [hdeg, hom, Finset.prod_range (fun a => (X - C (ζ ^ a - 1)))]
    exact weightedBoundProd_holds p ρ (p ^ e) (fun i => ζ ^ (i : ℕ) - 1) fun i => norm_primitiveRoot_pow_sub_one_le p hζ hρe i.isLt
  have hbet' : ∀ K : ι → ℕ, (∀ l, K l < p ^ e') →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (levelBinomialFunction p e') K x :=
    tens_real p (levelBinomialFunction p e') (del p e') (fun i j => ((j.choose i : ℕ) : ℂ_[p])) (p ^ e') (p ^ e')
      (fun i _ x => (binomial_basis_holds p).1 e' i x) (fun K hK => del_real p e' K hK)
  refine tensorPower_changeOfBasis_bound p ι μ (levelBinomialFunction p e) (levelBinomialFunction p e') (fun k k' => (X ^ k' %ₘ om).coeff k)
    (fun k => P p (k * ρ)) (fun k => P p (k * ρ)) (p ^ e) (p ^ e') c
    (fun i _ x => levelBinomialFunction_eq_sum_modByMonic p hee' om hm (one_add_X_pow_sub_one_eq_prod_primitiveRoot p hq hζ).symm hdeg i x) ?_
    (fun _ => (P_pos p _).le) hbet' (fun _ => (P_pos p _).le) (nonneg_of_BB p hB) hB
  intro i _ j _
  exact weightedBoundDivByMonic_holds p ρ om hm hWB j i

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
