import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFieldsProofs.NearbySlopes
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath Polynomial
open ArtinSoluble.L.Blk (weil gal weilToGalois deg)
variable {p : ℕ} [Fact p.Prime]

theorem root_fixed_iff_even (C : Const p) (w : Blk.Weil p) : gal w (C.B.j C.B.root) = C.B.j C.B.root ↔ Even (deg w) :=
  (BaseAux.quad (c := -C.B.d₀) (r := C.B.j C.B.root) C.B.odd (by simp [← map_pow, C.B.root_sq]) (by simpa using C.B.inert) _).trans
    (Blk.WeilDegreesDigits.even_iff w)

theorem even_hasDeg (C : Const p) {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ 𝒦.fixingSubgroup) {n : ℕ}
    (hd : HasDeg s n) : Even n := by
  obtain ⟨w, rfl, hw⟩ := (Blk.exists_weil_iff s n).2 hd
  have := (root_fixed_iff_even C w).1 ((IntermediateField.mem_fixingSubgroup_iff 𝒦 _).1 hs _
    (h (IntermediateField.mem_adjoin_simple_self _ _)))
  rw [hw] at this
  exact Int.even_coe_nat n |>.1 this

theorem resDeg_even (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h : UnramifiedQuadraticBase C ≤ 𝒦) :
    2 * (resDeg 𝒦 / 2) = resDeg 𝒦 ∧ 1 ≤ resDeg 𝒦 / 2 := by
  obtain ⟨Φ, pos, -⟩ := Blk.exists_isFrob 𝒦
  obtain ⟨h0, s, hs, hd⟩ : resDeg 𝒦 ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} :=
    Nat.sInf_mem ⟨(deg Φ.1).toNat, by omega, gal Φ.1, Φ.2, (Blk.exists_weil_iff _ _).1 ⟨Φ.1, rfl, by omega⟩⟩
  obtain ⟨t, ht⟩ := even_hasDeg C h hs hd
  omega

theorem resDeg_two (C : Const p) {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ 𝒦.fixingSubgroup) (hd : HasDeg s 2) :
    resDeg 𝒦 = 2 := by
  have hm : (2 : ℕ) ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} := ⟨two_pos, s, hs, hd⟩
  obtain ⟨h0, t, ht, hdt⟩ : resDeg 𝒦 ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} := Nat.sInf_mem ⟨2, hm⟩
  have : resDeg 𝒦 ≤ 2 := Nat.sInf_le hm
  obtain ⟨k, hk⟩ := even_hasDeg C h ht hdt
  omega

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

theorem exists_field (C : Const p) (M : ℕ) (hM : 0 < M) (hco : M.Coprime p) :
    ∃ (E' : PField p) (π : PadicAlgCl p), FiniteDimensional ℚ_[p] E' ∧ UnramifiedQuadraticBase C ≤ E' ∧ resDeg E' = resDeg (UnramifiedQuadraticBase C) ∧
      π ∈ E' ∧ ‖π‖ ^ M = (p : ℝ)⁻¹ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨w, hw⟩ := Blk.deg_surjective (p := p) 2
  have hdeg : HasDeg (gal w) 2 := (Blk.exists_weil_iff _ _).1 ⟨w, rfl, by simpa using hw⟩
  have hroot : gal w (C.B.j C.B.root) = C.B.j C.B.root := (root_fixed_iff_even C w).2 (by rw [hw]; exact even_two)
  obtain ⟨π₀, hπ₀⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hM
  have hne : π₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne', eq_comm, Nat.cast_eq_zero] at hπ₀
    omega
  have hq : 0 < p ^ 2 - 1 := by
    have : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp
    omega
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (gal w π₀ / π₀) hq
  have hL : η ^ ((p ^ 2 - 1) * M) = 1 := by
    rw [pow_mul, hη, div_pow, ← map_pow, hπ₀, map_natCast, div_self]
    exact Nat.cast_ne_zero.2 (by omega)
  have hc : p.Coprime ((p ^ 2 - 1) * M) := by
    refine Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => ?_) hco.symm
    have h1 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at this
    exact hp.ne' (Nat.dvd_one.1 this)
  have hdig : η ∈ Blk.digits p := ⟨Nat.totient ((p ^ 2 - 1) * M), Nat.totient_pos.2 (Nat.mul_pos hq hM), by
    rw [pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hc) hL, pow_one]⟩
  have he : gal w (η ^ p ^ 2) = η := by
    rw [map_pow]
    exact (Blk.WeilDegreesDigits.hasDeg_iff _ _).1 hdeg η hdig
  set x := η ^ p ^ 2 * π₀ with hx
  have hfix : gal w x = x := by
    rw [hx, map_mul, he, ← div_mul_cancel₀ (gal w π₀) hne, ← hη, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have fd1 : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have fd2 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have fix (y : PadicAlgCl p) (hy : gal w y = y) : gal w ∈ (IntermediateField.adjoin ℚ_[p] {y}).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem a ha => rwa [Set.mem_singleton_iff.1 ha]
    | algebraMap a => exact (gal w).commutes a
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  have f0 : gal w ∈ (UnramifiedQuadraticBase C).fixingSubgroup := fix _ hroot
  refine ⟨UnramifiedQuadraticBase C ⊔ IntermediateField.adjoin ℚ_[p] {x}, x, inferInstance, le_sup_left, ?_,
    le_sup_right (a := UnramifiedQuadraticBase C) (IntermediateField.mem_adjoin_simple_self _ _), ?_⟩
  · rw [resDeg_two C le_sup_left (s := gal w) ?_ hdeg, resDeg_two C le_rfl f0 hdeg]
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨f0, fix _ hfix⟩
  · have hn : ‖η‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hq hM).ne').1 ?_
      rw [← norm_pow, hL, norm_one]
    rw [hx, norm_mul, norm_pow, hn, one_pow, one_mul, ← norm_pow, hπ₀, norm_p]

theorem exists_roots {n : ℕ} (P : (PadicAlgCl p)[X]) (hm : P.Monic) (hd : P.natDegree = n) :
    ∃ β : Fin n → PadicAlgCl p, ∏ i, (X - C (β i)) = P := by
  have hs := IsAlgClosed.splits P
  have hc : P.roots.toList.length = n := by rw [Multiset.length_toList, ← hd, hs.natDegree_eq_card_roots]
  refine ⟨fun i => P.roots.toList.get (i.cast hc.symm), ?_⟩
  conv_rhs => rw [hs.eq_prod_roots_of_monic hm, ← P.roots.coe_toList, Multiset.map_coe, Multiset.prod_coe,
    ← List.ofFn_get P.roots.toList, List.map_ofFn, List.prod_ofFn]
  exact Fintype.prod_equiv (finCongr hc.symm) _ _ fun i => rfl

theorem norm_powerSum {n : ℕ} (γ : Fin (n + 1) → PadicAlgCl p) (ε : PadicAlgCl p) (hε : ‖ε‖ < 1)
    (h : ∏ i, (X - C (γ i)) = X ^ (n + 1) - X ^ n - C ε) (m : ℕ) (hm : 0 < m) :
    (∀ i, ‖γ i‖ ≤ 1) ∧ ‖∑ i, γ i ^ m‖ = 1 := by
  have hb (i) : ‖γ i‖ ≤ 1 := by
    by_contra! hlt
    have e : γ i ^ (n + 1) = γ i ^ n + ε := by
      have := congrArg (Polynomial.eval (γ i)) h
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at this
      simp only [eval_sub, eval_pow, eval_X, eval_C] at this
      linear_combination -this
    have h1 : ‖γ i‖ ^ n < ‖γ i‖ ^ (n + 1) := pow_lt_pow_right₀ hlt n.lt_succ_self
    have h2 := IsUltrametricDist.norm_add_le_max (γ i ^ n) ε
    rw [← e, norm_pow, norm_pow] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · have : 1 < ‖γ i‖ ^ (n + 1) := one_lt_pow₀ hlt n.succ_ne_zero
      linarith
  refine ⟨hb, ?_⟩
  let v := NormedField.valuation (K := PadicAlgCl p)
  let O := v.valuationSubring
  have mem (x : PadicAlgCl p) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    simp [O, v, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  let g (i) : O := ⟨γ i, (mem _).2 (hb i)⟩
  let e : O := ⟨ε, (mem _).2 hε.le⟩
  have res (x : O) : IsLocalRing.residue O x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hu
      refine lt_of_le_of_ne ((mem _).1 x.2) fun h1 => hu ?_
      have hx : (x : PadicAlgCl p) ≠ 0 := fun h0 => by simp [h0] at h1
      exact IsUnit.of_mul_eq_one (⟨(x : PadicAlgCl p)⁻¹, (mem _).2 (by simp [h1])⟩ : O) (Subtype.ext (mul_inv_cancel₀ hx))
    · rintro hlt ⟨u, rfl⟩
      have h1 : ((u : O) : PadicAlgCl p) * ((u⁻¹ : Oˣ) : O) = 1 := by
        rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt ((mem _).1 (Subtype.prop _))).ne h2
  have hO : ∏ i, (X - C (g i)) = X ^ (n + 1) - X ^ n - C e := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    simpa [Polynomial.map_prod, g, e] using h
  have hk := congrArg (Polynomial.map (IsLocalRing.residue O)) hO
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    (res e).2 hε, map_zero, sub_zero] at hk
  have hr : Finset.univ.val.map (fun i => IsLocalRing.residue O (g i)) =
      n • ({0} : Multiset (IsLocalRing.ResidueField O)) + {1} := by
    have h2 := congrArg Polynomial.roots hk
    have hh : Finset.univ.val.map (fun i => X - C (IsLocalRing.residue O (g i))) =
        (Finset.univ.val.map fun i => IsLocalRing.residue O (g i)).map (fun a => X - C a) := by rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, hh, roots_multiset_prod_X_sub_C,
      show (X ^ (n + 1) - X ^ n : (IsLocalRing.ResidueField O)[X]) = X ^ n * (X - C 1) by rw [map_one]; ring,
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)), roots_X_pow, roots_X_sub_C] at h2
    exact h2
  have hs : ∑ i, IsLocalRing.residue O (g i) ^ m = 1 := by
    have := congrArg (fun s => (s.map (· ^ m)).sum) hr
    simp only [Multiset.map_map, Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul,
      Multiset.map_singleton, Multiset.sum_singleton, zero_pow hm.ne', nsmul_zero, one_pow, zero_add] at this
    exact this
  have hsum : (((∑ i, g i ^ m : O)) : PadicAlgCl p) = ∑ i, γ i ^ m := by simp [g]
  refine le_antisymm ?_ (not_lt.1 fun hlt => one_ne_zero (α := IsLocalRing.ResidueField O) ?_)
  · rw [← hsum]; exact (mem _).1 (Subtype.prop _)
  · rw [← hsum, ← res, map_sum] at hlt
    simp only [map_pow, hs] at hlt
    exact hlt

theorem dominant {n : ℕ} (β : Fin (n + 1) → PadicAlgCl p) (A B : PadicAlgCl p) (hA : A ≠ 0)
    (hAB : ‖B‖ < ‖A‖ ^ (n + 1)) (h : ∏ i, (X - C (β i)) = X ^ (n + 1) - C A * X ^ n - C B) (m : ℕ) (hm : 0 < m) :
    ∃ i₀, ‖β i₀‖ = ‖A‖ ∧ ‖∑ i, β i ^ m‖ = ‖β i₀ ^ m‖ := by
  have hg : ∏ i, (X - C (β i / A)) = X ^ (n + 1) - X ^ n - C (B / A ^ (n + 1)) := by
    refine Polynomial.funext fun x => ?_
    have := congrArg (Polynomial.eval (A * x)) h
    simp only [eval_prod, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at this ⊢
    rw [show ∏ i, (x - β i / A) = ∏ i, (A * x - β i) / A from Finset.prod_congr rfl fun i _ => by field_simp,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, this]
    field_simp
    ring
  have hA' : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hε : ‖B / A ^ (n + 1)‖ < 1 := by
    rw [norm_div, norm_pow, div_lt_one (pow_pos hA' _)]; exact hAB
  obtain ⟨hb, hs⟩ := norm_powerSum _ _ hε hg m hm
  obtain ⟨i₀, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖β i / A‖) ⟨0, Finset.mem_univ _⟩
  have h1 : ‖β i₀ / A‖ = 1 := by
    refine le_antisymm (hb i₀) ?_
    have h2 : ‖∑ i, (β i / A) ^ m‖ ≤ ‖β i₀ / A‖ ^ m :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi' => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hi i hi') m
    rw [hs] at h2
    exact (one_le_pow_iff_of_nonneg (norm_nonneg _) hm.ne').1 h2
  rw [norm_div, div_eq_one_iff_eq hA'.ne'] at h1
  refine ⟨i₀, h1, ?_⟩
  simp only [div_pow, ← Finset.sum_div, norm_div, norm_pow, div_eq_one_iff_eq (pow_ne_zero m hA'.ne')] at hs
  rw [hs, norm_pow, h1]

theorem h_zero (C : Const p) : C.h 0 = C.κ * C.b := by simp [Const.h]

theorem sum_h (C : Const p) : ∑ i, C.h i = 0 := by
  have e : ∑ i, C.h i = ∑ i, -C.h i := Fintype.sum_equiv Fin.revPerm _ _ fun i => by
    have := i.isLt
    simp only [Const.h, Fin.revPerm_apply, Fin.val_rev]
    rw [← mul_neg]
    congr 1
    simp only [Const.N] at this ⊢
    omega
  rw [Finset.sum_neg_distrib] at e
  omega

theorem hsum_one (C : Const p) (w : ℕ) : Hsum C w 1 = w + 2 * (C.κ * C.b) := by
  rw [Hsum, if_neg one_ne_zero, show ({l | l.val < 1} : Finset (Fin C.N)) = {0} from
    Finset.ext fun l => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.lt_one_iff, Fin.ext_iff, Fin.val_zero], Finset.sum_singleton, h_zero]

theorem hsum_N (C : Const p) (w : ℕ) : Hsum C w C.N = w := by
  rw [Hsum, if_neg (by simp [Const.N]), Finset.filter_true_of_mem fun l _ => l.isLt, sum_h, mul_zero, add_zero]

theorem main (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦) (c : ℝ) (hc : c < 1) :
    ∃ (E' : PField p) (a β : Fin C.N → PadicAlgCl p), FiniteDimensional ℚ_[p] E' ∧ UnramifiedQuadraticBase C ≤ E' ∧
    resDeg E' = resDeg (UnramifiedQuadraticBase C) ∧ (∀ i, a i ∈ E' ∧ ‖a i‖ ≤ 1) ∧ ‖a (Fin.last _)‖ = 1 ∧ (∀ i ≠ Fin.last _, ‖a i‖ < 1) ∧
    ∏ i, (X - Polynomial.C (β i)) = FrobeniusPolyOfCoeffs C w a ∧ ∃ i₀, c < rsize C 𝒦 w (β i₀ ^ (resDeg 𝒦 / 2)) ∧
      ‖∑ i, β i ^ (resDeg 𝒦 / 2)‖ = ‖β i₀ ^ (resDeg 𝒦 / 2)‖ := by
  classical
  obtain ⟨hf, hm⟩ := resDeg_even C 𝒦 h𝒦
  generalize hmdef : resDeg 𝒦 / 2 = m at hf hm ⊢
  have hp1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := one_pos.trans hp1
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (x := ((p : ℝ)⁻¹) ^ m) (by positivity) (max_lt hc zero_lt_one)
  have hM : M₀ ≤ p * M₀ + 1 := by
    have := Nat.le_mul_of_pos_left M₀ (Fact.out : p.Prime).pos
    omega
  obtain ⟨E', π, fd, le, hres, hπ, hπn⟩ := exists_field C (p * M₀ + 1) (Nat.succ_pos _) (by simp)
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hr1 : ‖π‖ < 1 := by
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero (p * M₀)), hπn]; exact hpinv
  have hr0 : (p : ℝ)⁻¹ ≤ ‖π‖ := hπn ▸ pow_le_of_le_one (norm_nonneg _) hr1.le (Nat.succ_ne_zero _)
  have hcπ : c < ‖π‖ ^ m := by
    refine lt_of_le_of_lt (le_max_left c 0) (lt_of_pow_lt_pow_left₀ (p * M₀ + 1) (by positivity) ?_)
    rw [pow_right_comm, hπn]
    exact (pow_le_pow_of_le_one (le_max_right c 0) (max_lt hc zero_lt_one).le hM).trans_lt hM₀
  have hN : C.N = 2 * C.b + 1 := rfl
  have hb2 := C.two_le
  have h0l : (0 : Fin C.N) ≠ Fin.last _ := by simp [Fin.ext_iff]; omega
  let a : Fin C.N → PadicAlgCl p := fun i => if i = 0 then π else if i = Fin.last _ then 1 else 0
  have a0 : a 0 = π := if_pos rfl
  have al : a (Fin.last _) = 1 := (if_neg h0l.symm).trans (if_pos rfl)
  have aother (i) (i0 : i ≠ 0) (il : i ≠ Fin.last _) : a i = 0 := (if_neg i0).trans (if_neg il)
  have eA : FrobeniusPolyOfCoeffs C w a = X ^ (2 * C.b + 1) - Polynomial.C (π * (p : PadicAlgCl p) ^ (-Hsum C w 1)) * X ^ (2 * C.b)
      - Polynomial.C ((p : PadicAlgCl p) ^ (-(w : ℤ))) := by
    rw [FrobeniusPolyOfCoeffs, Finset.sum_eq_add 0 (Fin.last _) h0l (fun i _ hi => by simp [aother i hi.1 hi.2]) (by simp) (by simp)]
    simp only [a0, al, one_mul, Fin.val_zero, Fin.val_last, zero_add, Nat.sub_self, pow_zero, mul_one]
    rw [show Hsum C w (2 * C.b + 1) = w from hsum_N C w]
    simp only [hN, Nat.add_sub_cancel]
    ring
  generalize hA : π * (p : PadicAlgCl p) ^ (-Hsum C w 1) = A at eA
  generalize hB : (p : PadicAlgCl p) ^ (-(w : ℤ)) = B at eA
  have nA : ‖A‖ = ‖π‖ * (p : ℝ) ^ Hsum C w 1 := by rw [← hA, norm_mul, norm_zpow, norm_p, inv_zpow', neg_neg]
  have nB : ‖B‖ = (p : ℝ) ^ (w : ℤ) := by rw [← hB, norm_zpow, norm_p, inv_zpow', neg_neg]
  have hA0 : A ≠ 0 := norm_pos_iff.1 (nA ▸ mul_pos ((inv_pos.2 hp0).trans_le hr0) (zpow_pos hp0 _))
  have hκ : (2 : ℤ) ≤ C.κ * C.b := by
    have : 2 ≤ C.κ * C.b := hb2.trans (Nat.le_mul_of_pos_left _ C.κ_pos)
    exact_mod_cast this
  have hAB : ‖B‖ < ‖A‖ ^ (2 * C.b + 1) := by
    calc ‖B‖ = (p : ℝ) ^ (w : ℤ) := nB
      _ < (p : ℝ) ^ ((Hsum C w 1 - 1) * ((2 * C.b + 1 : ℕ) : ℤ)) := by
          refine zpow_lt_zpow_right₀ hp1 ?_
          rw [hsum_one]
          push_cast
          nlinarith [Int.natCast_nonneg w, Int.natCast_nonneg C.b]
      _ = ((p : ℝ)⁻¹ * (p : ℝ) ^ Hsum C w 1) ^ (2 * C.b + 1) := by
          rw [zpow_mul, zpow_natCast, zpow_sub_one₀ hp0.ne', mul_comm]
      _ ≤ ‖A‖ ^ (2 * C.b + 1) := by rw [nA]; gcongr
  have hmon : (FrobeniusPolyOfCoeffs C w a).Monic ∧ (FrobeniusPolyOfCoeffs C w a).natDegree = C.N := by
    rw [eA, sub_sub]
    have hd : (Polynomial.C A * X ^ (2 * C.b) + Polynomial.C B).degree < ((2 * C.b + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) (degree_C_le.trans_lt ?_))
      · exact Nat.cast_lt.2 (Nat.lt_succ_self _)
      · exact_mod_cast Nat.succ_pos _
    refine ⟨monic_X_pow_sub hd, natDegree_eq_of_degree_eq_some ?_⟩
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  obtain ⟨β, hβ⟩ := exists_roots _ hmon.1 hmon.2
  obtain ⟨i₀, hi, hsum⟩ := dominant β A B hA0 hAB (hβ.trans eA) m hm
  refine ⟨E', a, β, fd, le, hres, fun i => ?_, by simp [al], fun i hi => ?_, hβ, i₀, ?_, hsum⟩
  · by_cases i0 : i = 0
    · subst i0; exact ⟨a0 ▸ hπ, a0 ▸ hr1.le⟩
    · by_cases il : i = Fin.last _
      · subst il; exact ⟨al ▸ one_mem _, by simp [al]⟩
      · simp [aother i i0 il]
  · by_cases i0 : i = 0
    · subst i0; exact a0 ▸ hr1
    · simp [aother i i0 hi]
  · refine hcπ.trans_le ?_
    rw [rsize, norm_pow, hi, nA, mul_pow, le_div_iff₀ (zpow_pos hp0 _), ← zpow_natCast ((p : ℝ) ^ Hsum C w 1), ← zpow_mul]
    refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp1.le ?_) (by positivity)
    rw [← hf, hsum_one, h_zero]
    push_cast
    have : 2 * ((w : ℤ) / 2) ≤ w := by omega
    nlinarith [Int.natCast_nonneg m]

end ArtinAllFieldsProofs.NearbySlopes
