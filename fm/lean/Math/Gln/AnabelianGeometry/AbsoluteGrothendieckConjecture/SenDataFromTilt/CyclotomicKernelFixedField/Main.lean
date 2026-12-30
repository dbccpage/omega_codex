import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.FixedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CyclotomicKernelFixedField.SharpMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_mul_sub_mul_le_max {a b a' b' : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := by
  have ha' : ‖a - a'‖ ≤ max ‖a - a'‖ ‖b - b'‖ := le_max_left _ _
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (le_max_right _ _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans ha'

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TP : PreTiltData p Cb)

theorem smul_teichmuller_lift_eq {c : ℂ_[p]} (hc : c ∈ teichmullerSetCp p) {w : Cb} (hw : w = 0 ∨ w ∈ primeToPRootsOfUnity p)
    (hsw : ‖TP.sharp w - c‖ ≤ (p : ℝ)⁻¹) (σ : baseGaloisGroup p) : σ • w = w := by
  rcases hw with rfl | ⟨N, hN, hpN, hwN⟩
  · exact smul_zero σ
  have hw1 : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ N = 1 := by rw [← norm_pow, hwN, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h1
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  have hσN : (σ • w) ^ N = 1 := by rw [← smul_pow', hwN, smul_one]
  have hcf : σ • c = c := completedMaxUnramified_fix σ c (teichmuller_mem_completedMaxUnramified hc)
  have hsh : ‖TP.sharp (σ • w) - TP.sharp w‖ ≤ (p : ℝ)⁻¹ := by
    have e : TP.sharp (σ • w) - TP.sharp w = σ • (TP.sharp w - c) + (c - TP.sharp w) := by
      have h1 : TP.sharp (σ • w) = σ • TP.sharp w := TP.sharp_equiv σ w
      have h2 : σ • (TP.sharp w - c) = σ • TP.sharp w - σ • c := smul_sub σ _ _
      rw [h1, h2, hcf]; ring
    rw [e]
    have h3 : ‖σ • (TP.sharp w - c)‖ = ‖TP.sharp w - c‖ := sub_isom _ σ _
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [h3]; exact hsw
    · rw [norm_sub_rev]; exact hsw
  have hcl := norm_sub_le_inv_of_norm_sharp_sub_sharp_le TP (by rw [TP.isom, hw1]) hw1.le hsh
  have hu : (σ • w * w⁻¹) ^ N = 1 := by rw [mul_pow, inv_pow, hσN, hwN, inv_one, one_mul]
  have hu1 : ‖σ • w * w⁻¹ - 1‖ < 1 := by
    have e : σ • w * w⁻¹ - 1 = (σ • w - w) * w⁻¹ := by field_simp
    rw [e, norm_mul, norm_inv, hw1, inv_one, mul_one]
    exact lt_of_le_of_lt hcl (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have := eq_one_of_pow_eq_one_of_norm_sub_one_lt (σ • w * w⁻¹) N hN hpN hu hu1
  exact (mul_inv_eq_one₀ hw0).1 this

theorem smul_eps_of_mem_cyclotomicCharKer (σ : baseGaloisGroup p) (hσ : σ ∈ cyclotomicCharKer p) (m : ℕ) : σ • TP.eps m = TP.eps m := by
  have h1 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
    rw [MonoidHom.mem_ker.1 hσ]; simp
  rw [TP.eps_act σ m 1 h1, pow_one]

theorem exists_fixed_norm_sub_sharp_le_inv (y : ℂ_[p]) (hy : isFixedBySubgroup p (cyclotomicCharKer p) y) (hy1 : ‖y‖ ≤ 1) :
    ∃ z ∈ Subfield.closure (Set.range TP.eps ∪ primeToPRootsOfUnity p), isFixedBySubgroup p (cyclotomicCharKer p) z ∧
      ‖z‖ ≤ 1 ∧ ‖y - TP.sharp z‖ ≤ (p : ℝ)⁻¹ := by
  have hpi : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  obtain ⟨m, hm, c, hcT, hc⟩ := exists_teichmuller_cyclotomic_approx_mod_prime (fun m => TP.sharp (TP.eps m))
    (fun m hm => isPrimitiveRoot_sharp_eps TP m hm) y hy hy1
  have hroot : ∀ i, c i = 0 ∨ ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ c i ^ N = 1 := fun i => by
    by_cases h0 : c i = 0
    · exact Or.inl h0
    · exact Or.inr (teichmullerSetCp_root (hcT i) h0)
  choose w hw hw1 hsw using fun i => exists_norm_sharp_sub_teichmuller_le TP (c i) (hroot i)
  set e := TP.eps m - 1 with he
  have heps1 : ‖TP.eps m‖ = 1 := preTiltData_norm_eps TP m
  have he1 : ‖e‖ ≤ 1 := by
    refine (ultrametric_norm_sub_le_max _ _).trans (max_le heps1.le ?_)
    rw [norm_one]
  set ζ := TP.sharp (TP.eps m) with hζ
  have hζ1 : ‖ζ‖ = 1 := by rw [hζ, TP.sharp_norm, heps1]
  have hζe : ‖ζ - 1‖ ≤ 1 := (ultrametric_norm_sub_le_max _ _).trans (max_le hζ1.le (by simp))
  have hse : ‖TP.sharp e - (ζ - 1)‖ ≤ (p : ℝ)⁻¹ := by
    have h := TP.sharp_add e 1 he1 (by rw [norm_one])
    rw [he, sub_add_cancel, map_one] at h
    have e2 : TP.sharp (TP.eps m - 1) - (ζ - 1) = -(ζ - TP.sharp (TP.eps m - 1) - 1) := by
      rw [hζ]; ring
    rw [e2, norm_neg]; exact h
  have hse1 : ‖TP.sharp e‖ ≤ 1 := by rw [TP.sharp_norm]; exact he1
  set n := Nat.totient (p ^ m)
  refine ⟨∑ i ∈ Finset.range n, w i * e ^ i, ?_, ?_, ?_, ?_⟩
  · refine sum_mem fun i _ => mul_mem ?_ (pow_mem (sub_mem ?_ (one_mem _)) i)
    · rcases hw i with h | h
      · rw [h]; exact zero_mem _
      · exact Subfield.subset_closure (Or.inr h)
    · exact Subfield.subset_closure (Or.inl ⟨m, rfl⟩)
  · intro σ hσ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul', smul_pow', he, smul_sub, smul_one, smul_eps_of_mem_cyclotomicCharKer TP σ hσ m,
      smul_teichmuller_lift_eq TP (hcT i) (hw i) (hsw i) σ]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hw1 i) (by positivity) (pow_le_one₀ (norm_nonneg _) he1)
  · have hs := norm_sharp_sum_range_sub_sum_le TP n (fun i => w i * e ^ i) (fun i => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hw1 i) (by positivity) (pow_le_one₀ (norm_nonneg _) he1))
    have hmid : ‖∑ i ∈ Finset.range n, c i * (ζ - 1) ^ i -
        ∑ i ∈ Finset.range n, TP.sharp (w i * e ^ i)‖ ≤ (p : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      rw [map_mul, map_pow]
      have hwi : ‖TP.sharp (w i)‖ ≤ 1 := by rw [TP.sharp_norm]; exact hw1 i
      refine (norm_mul_sub_mul_le_max (teichmullerSetCp_norm (hcT i)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hse1)).trans
        (max_le ?_ ?_)
      · rw [norm_sub_rev]; exact hsw i
      · rw [norm_sub_rev]
        exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.norm_pow_sub_pow_le_of_norm_le_one hse1 hζe i).trans hse
    have e3 : y - TP.sharp (∑ i ∈ Finset.range n, w i * e ^ i) =
        (y - ∑ i ∈ Finset.range n, c i * (ζ - 1) ^ i) +
        ((∑ i ∈ Finset.range n, c i * (ζ - 1) ^ i -
          ∑ i ∈ Finset.range n, TP.sharp (w i * e ^ i)) -
        (TP.sharp (∑ i ∈ Finset.range n, w i * e ^ i) -
          ∑ i ∈ Finset.range n, TP.sharp (w i * e ^ i))) := by ring
    rw [e3]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc ?_)
    exact (ultrametric_norm_sub_le_max _ _).trans (max_le hmid hs)

theorem hasSharpApproxModP_cyclotomicCharKer : hasSharpApproxModP TP (cyclotomicCharKer p) := fun y hy hy1 => by
  obtain ⟨z, -, hz, hz1, h⟩ := exists_fixed_norm_sub_sharp_le_inv TP y hy hy1
  exact ⟨z, hz, hz1, h⟩

theorem exists_closure_approx_mod_p (x : Cb) (hx : isFixedBySubgroup p (cyclotomicCharKer p) x) (hx1 : ‖x‖ ≤ 1) :
    ∃ z ∈ Subfield.closure (Set.range TP.eps ∪ primeToPRootsOfUnity p), ‖x - z‖ ≤ (p : ℝ)⁻¹ := by
  have hy : isFixedBySubgroup p (cyclotomicCharKer p) (TP.sharp x) := fun σ hσ =>
    (TP.sharp_equiv σ x).symm.trans (congrArg TP.sharp (hx σ hσ))
  obtain ⟨z, hzF, -, hz1, h⟩ := exists_fixed_norm_sub_sharp_le_inv TP (TP.sharp x) hy (by rw [TP.sharp_norm]; exact hx1)
  exact ⟨z, hzF, norm_sub_le_inv_of_norm_sharp_sub_sharp_le TP hx1 hz1 h⟩

theorem exists_mem_closure_eps_norm_sub_lt_of_fixed (x : Cb) (hx : isFixedBySubgroup p (cyclotomicCharKer p) x) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ Subfield.closure (Set.range TP.eps ∪ primeToPRootsOfUnity p), ‖x - y‖ < ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set F := Subfield.closure (Set.range TP.eps ∪ primeToPRootsOfUnity p)
  set t := TP.eps 0 - 1 with ht
  have htF : t ∈ F := sub_mem (Subfield.subset_closure (Or.inl ⟨0, rfl⟩)) (one_mem _)
  have htn : ‖t‖ = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := TP.norm_eps_sub_one
  have ht0 : 0 < ‖t‖ := by rw [htn]; positivity
  have ht1 : ‖t‖ < 1 := by
    rw [htn]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.2 (div_pos (by linarith) (by linarith)))
  have htfix : isFixedBySubgroup p (cyclotomicCharKer p) t := fun σ hσ => by
    rw [ht, smul_sub, smul_one, smul_eps_of_mem_cyclotomicCharKer TP σ hσ 0]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖x‖ + 1)) ht1
  set x' := x * t ^ N with hx'
  have hx'1 : ‖x'‖ ≤ 1 := by
    rw [hx', norm_mul, norm_pow]
    have h2 : ‖x‖ * ‖t‖ ^ N ≤ ‖x‖ * (‖x‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hN.le (norm_nonneg _)
    refine h2.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have hx'fix : isFixedBySubgroup p (cyclotomicCharKer p) x' := fun σ hσ => by
    rw [hx', smul_mul', smul_pow', hx σ hσ, htfix σ hσ]
  have htN : 0 < ‖t‖ ^ N := pow_pos ht0 N
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hε htN) (inv_lt_one_of_one_lt₀ hp1)
  set xn := (iterateFrobeniusEquiv Cb p n).symm x' with hxn
  have hxnp : xn ^ (p ^ n) = x' := by
    have := (iterateFrobeniusEquiv Cb p n).apply_symm_apply x'
    rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
  have hxn1 : ‖xn‖ ≤ 1 := by
    have h1 : ‖xn‖ ^ (p ^ n) ≤ 1 := by rw [← norm_pow, hxnp]; exact hx'1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos n).ne').1 h1
  obtain ⟨z, hzF, hz⟩ := exists_closure_approx_mod_p TP xn (isFixedBySubgroup_iterateFrobeniusEquiv_symm n x' hx'fix) hxn1
  refine ⟨z ^ (p ^ n) / t ^ N, div_mem (pow_mem hzF _) (pow_mem htF N), ?_⟩
  have htN0 : t ^ N ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 ht0)
  have e : x - z ^ (p ^ n) / t ^ N = (xn - z) ^ (p ^ n) / t ^ N := by
    rw [sub_pow_char_pow, hxnp, hx', sub_div, mul_div_cancel_right₀ _ htN0]
  rw [e, norm_div, norm_pow, norm_pow, div_lt_iff₀ htN]
  have hpn : (n : ℕ) ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  calc ‖xn - z‖ ^ (p ^ n) ≤ ((p : ℝ)⁻¹) ^ (p ^ n) := pow_le_pow_left₀ (norm_nonneg _) hz _
    _ ≤ ((p : ℝ)⁻¹) ^ n := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hpn
    _ < ε * ‖t‖ ^ N := hn

end Tilt

def toPreTiltData {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
    [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) : PreTiltData p Cb where
  isom := TD.isom
  orbit_cont := TD.orbit_cont
  sharp := TD.sharp
  sharp_norm := TD.sharp_norm
  sharp_add := TD.sharp_add
  sharp_equiv := TD.sharp_equiv
  sharp_lift := TD.sharp_lift
  eps := TD.eps
  eps_pow := TD.eps_pow
  eps_sharp := TD.eps_sharp
  eps_act := TD.eps_act
  norm_eps_sub_one := TD.norm_eps_sub_one

theorem kerChi_fixed_mem_closure_eps_field (_hp3 : 3 ≤ p) {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) : tiltFixedFieldEqClosure p TD :=
  fun x hx ε hε => exists_mem_closure_eps_norm_sub_lt_of_fixed (toPreTiltData TD) x hx ε hε

end

end AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂
