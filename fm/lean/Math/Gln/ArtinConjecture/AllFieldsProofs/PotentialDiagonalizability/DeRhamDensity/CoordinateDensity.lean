import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamDensity.InvariantLimits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BdRPlusDensity
open Ideal PadicHodge PadicHodge.G ArtinAllFieldsProofs.AuxiliaryFieldChoice
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem xi_pow_dvd {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hD : T.DeRhamRingEmbedding p A) (κ : ℕ) (r : AinfWithCoefficients p A)
    (h : xiD p A ^ κ ∣ coeffAinfToBdRPlus p A r) : iR p A (xi p) ^ κ ∣ r := by
  induction κ generalizing r with
  | zero => simp
  | succ κ ih =>
    obtain ⟨r', rfl⟩ := hD.int r (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero κ)) h)
    have h2 : xiD p A ^ κ ∣ coeffAinfToBdRPlus p A r' := by
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ?_⟩
      have e1 : (coeffAinfToBdRPlus p A r' - xiD p A ^ κ * t) * xiD p A = 0 := by
        have : coeffAinfToBdRPlus p A (iR p A (xi p) * r') = xiD p A * coeffAinfToBdRPlus p A r' := by rw [map_mul]; rfl
        rw [this] at ht
        linear_combination ht
      exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hD.nzd).2 _ e1)
    obtain ⟨t, ht⟩ := ih r' h2
    exact ⟨t, by rw [ht, pow_succ]; ring⟩

theorem exists_smooth_fixed_approx {M : IntermediateField ℚ_[p] (Qp p)} (hE : ExInt M) {u U V : BdRPlus p} (hUV : U * V = 1) (hu : xiBdRPlus p = u * U)
    (hσu : ∀ s ∈ M.fixingSubgroup, σDp s u = u) (hcl : ∀ K N : ℕ, ∃ a ∈ M, IsNearZeroDeRham K N (u - fD p a))
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) (y : BdRPlusWithCoefficients p A)
    (hy : ∀ s ∈ M.fixingSubgroup, gD A s y = y) (κ m : ℕ) :
    ∃ y' : BdRPlusWithCoefficients p A, Smooth (fun g => gD A g) y' ∧ (∀ s ∈ M.fixingSubgroup, gD A s y' = y') ∧
      IsSmallInDeRham p A κ m (y - y') := by
  classical
  have hD : T.DeRhamRingEmbedding p A := drs A hA
  obtain ⟨I, e, c, hc⟩ := (coord A hA).ex
  obtain ⟨c0, r, d, er⟩ := hD.bdd κ y
  have hinv : ∀ s ∈ M.fixingSubgroup, ∀ i, ∃ t : Ainf p, σA s (c r i) - c r i = xi p ^ κ * t := by
    intro s hs i
    obtain ⟨v, hv⟩ : xi p ∣ σA s (xi p) := (xi_dvd _).2 (by rw [θ_σA, θ_xi, map_zero])
    have hgx : gD A s (xiD p A) = xiD p A * coeffAinfToBdRPlus p A (iR p A v) := by
      rw [xiD, gD_rD_eq_rD_galois, Mor.morphism_map_ainf]
      change coeffAinfToBdRPlus p A (iR p A (σA s (xi p))) = _
      rw [hv, map_mul, map_mul]
    have e1 := congrArg (gD A s) er
    simp only [map_mul, map_pow, map_natCast, map_add, hy s hs, hgx, gD_rD_eq_rD_galois] at e1
    have h1 : xiD p A ^ κ ∣ coeffAinfToBdRPlus p A ((mσ A s).R r - r) :=
      ⟨d - coeffAinfToBdRPlus p A (iR p A v) ^ κ * gD A s d, by rw [map_sub]; linear_combination er - e1⟩
    obtain ⟨r2, hr2⟩ := xi_pow_dvd hD κ _ h1
    have h2 : c ((mσ A s).R r - r) i = c (iR p A (xi p) ^ κ * r2) i := by rw [hr2]
    rw [map_sub, Pi.sub_apply, hc.mor (mσ A s) rfl, ← map_pow, hc.lin] at h2
    exact ⟨c r2 i, h2⟩
  obtain ⟨N0, cK, hcore⟩ := core hE hUV hu hσu hcl κ (m + c0) κ le_rfl
  have hinv' : ∀ i, ∀ s ∈ M.fixingSubgroup, IsNearZeroDeRham κ N0 (σDp s (aD p (c r i)) - aD p (c r i)) := by
    intro i s hs
    obtain ⟨t, ht⟩ := hinv s hs i
    rw [galois_ainfToBdRPlus, ← map_sub, ht, map_mul, map_pow]
    exact IsNearZeroDeRham.near_xi_pow_mul _
  choose b hbM hb hbd using fun i => hcore (aD p (c r i)) (Bd.bounded_of_ainf _) (hinv' i)
  choose rr dd hrd using hb
  have hfin := hc.null r (m + c0 + κ)
  set Fs := hfin.toFinset with hFs
  set Sfd := ∑ i ∈ Fs, coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (fD p (b i)) with hSfd
  set Sr := ∑ i ∈ Fs, aR p A (e i) * iR p A (rr i) with hSr
  set Sd := ∑ i ∈ Fs, coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (dd i) with hSd
  set rF := ∑ i ∈ Fs, iR p A (c r i) * aR p A (e i) with hrF
  have hbi : ∀ i, jD p A (fD p (b i)) = coeffAinfToBdRPlus p A (iR p A (c r i)) -
      (p : BdRPlusWithCoefficients p A) ^ (m + c0) * coeffAinfToBdRPlus p A (iR p A (rr i)) - xiD p A ^ κ * jD p A (dd i) := by
    intro i
    have := congrArg (jD p A) (hrd i)
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, jD_aD_eq_rD_iR] at this
    rw [xiD]
    linear_combination -this
  have hsplit : Sfd = coeffAinfToBdRPlus p A rF - (p : BdRPlusWithCoefficients p A) ^ (m + c0) * coeffAinfToBdRPlus p A Sr - xiD p A ^ κ * Sd := by
    simp only [hSfd, hSr, hSd, hrF, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbi i]; ring
  have hmem : r - rF ∈ (J0 p).map (iR p A) ^ (m + c0 + κ) := by
    rw [hc.mem]
    intro j
    have h1 : c rF j = if j ∈ Fs then c r j else 0 := by
      simp only [hrF, map_sum, Finset.sum_apply, hc.lin, hc.base, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
    rw [map_sub, Pi.sub_apply, h1]
    split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]
      by_contra h2
      exact hj (hfin.mem_toFinset.2 h2)
  rw [← Ideal.map_pow] at hmem
  have hmem2 := Ideal.map_mono (f := iR p A) ((ai (p := p)).pow (m + c0) κ) hmem
  rw [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] at hmem2
  obtain ⟨r1, r2, hr12⟩ := hmem2
  have hrD : coeffAinfToBdRPlus p A r = coeffAinfToBdRPlus p A rF + coeffAinfToBdRPlus p A r1 * (p : BdRPlusWithCoefficients p A) ^ (m + c0) + coeffAinfToBdRPlus p A r2 * xiD p A ^ κ := by
    have := congrArg (coeffAinfToBdRPlus p A) hr12
    simp only [map_add, map_mul, map_pow, map_natCast, map_sub] at this
    rw [xiD]
    linear_combination -this
  have hPu : IsUnit ((p : BdRPlusWithCoefficients p A) ^ c0) := hD.p_unit.pow c0
  set Pinv : BdRPlusWithCoefficients p A := ↑hPu.unit⁻¹ with hPinv
  have hP : (p : BdRPlusWithCoefficients p A) ^ c0 * Pinv = 1 := by rw [hPinv, IsUnit.mul_val_inv]
  have hgP : ∀ g, gD A g Pinv = Pinv := fun g => by
    refine hPu.mul_left_cancel ?_
    have := congrArg (gD A g) hP
    rw [map_mul, map_pow, map_natCast, map_one] at this
    rw [this, hP]
  have hterm : ∀ g : Γ p, ∀ i, gD A g (coeffAinfToBdRPlus p A (aR p A (e i))) = coeffAinfToBdRPlus p A (aR p A (e i)) := fun g i => by
    rw [gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
  refine ⟨Pinv * Sfd, ?_, ?_, ?_⟩
  · have hsm : Smooth (fun g => gD A g) Sfd := by
      refine Finset.sum_induction _ (Smooth (fun g => gD A g)) (fun a b ha hb => Smooth_add ha hb)
        ⟨⊤, isOpen_univ, fun g _ => map_zero _⟩ fun i _ => ?_
      obtain ⟨H, hH, hHb⟩ := open_stab (b i)
      exact ⟨H, hH, fun g hg => by
        show gD A g (coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (fD p (b i))) = _
        rw [map_mul, hterm, jσ, galois_algClosureToBdRPlus, hHb g hg]⟩
    obtain ⟨H, hH, hHf⟩ := hsm
    exact ⟨H, hH, fun g hg => by
      show gD A g (Pinv * Sfd) = _
      rw [map_mul, hgP]
      exact congrArg _ (hHf g hg)⟩
  · intro s hs
    rw [map_mul, hgP, hSfd, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hterm, jσ, galois_algClosureToBdRPlus, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs _ (hbM i)]
  · refine ⟨r1 + Sr, Pinv * (coeffAinfToBdRPlus p A r2 + d + Sd), hPu.mul_left_cancel ?_⟩
    rw [map_add]
    linear_combination er + hrD - hsplit - (Sfd + xiD p A ^ κ * (coeffAinfToBdRPlus p A r2 + d + Sd)) * hP
