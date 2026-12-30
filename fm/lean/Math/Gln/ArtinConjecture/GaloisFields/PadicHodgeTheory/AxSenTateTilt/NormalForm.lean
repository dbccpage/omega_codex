import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AxSenTateTilt.ApproximationModP
set_option autoImplicit false
open PadicHodge ArtinSoluble.L.Blk.Tilt ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.AxSenTateTilt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem root_add_pow₇ (j s : ℕ) (x : Fl p) : rt (j + s) x ^ p ^ s = rt j x := by
  conv_lhs => rw [← tiltRoot_apply_pow j (rt (j + s) x ^ p ^ s)]
  rw [← pow_mul, ← pow_add, add_comm s j, tiltRoot_pow₂]

theorem norm_p_pow_le_tiltNorm_pi {z : Fl p} (hz : IsZeta z) : ‖(p : ℂ_[p])‖ ^ p ^ 2 ≤ nF (piT z) := by
  obtain ⟨ζ, e, pr⟩ := exists_isPrimitiveRoot_eq_untilt_root hz 2
  have pr' : IsPrimitiveRoot ζ (p ^ (1 + 1)) := pr
  have u := unif_root pr'
  have hw : ‖(p : ℂ_[p])‖ ≤ nF (rt 2 z - 1) := by
    by_contra hlt
    have h := (coeff0_iff' (rt 2 z) 1).1 (not_le.1 hlt).le
    have h' : ‖1 - ζ‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_sub_rev, ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.coe_one, e, ← norm_p_padicComplex₅]
      simpa using h
    have l0 : 0 < ‖1 - ζ‖ := norm_pos_iff.2 u.ne
    have t1 : 1 < (p ^ (1 + 1)).totient := by
      rw [Nat.totient_prime_pow_succ hp.out]
      have := hp.out.two_le
      have : 1 ≤ p - 1 := by omega
      calc 1 < p := by omega
        _ ≤ p ^ 1 * (p - 1) := by rw [pow_one]; exact Nat.le_mul_of_pos_right _ this
    have := pow_lt_self_of_lt_one₀ l0 u.lt t1
    rw [norm_pi pr'] at this
    exact absurd h' (not_le.2 this)
  have e2 : piT z = (rt 2 z - 1) ^ p ^ 2 := by rw [sub_pow_char_pow, tiltRoot_pow₂, one_pow]; rfl
  rw [e2, tiltNorm_pow₃]
  exact pow_le_pow_left₀ (norm_nonneg _) hw _

theorem pi_ne {z : Fl p} (hz : IsZeta z) : piT z ≠ 0 := fun h => by
  have := norm_p_pow_le_tiltNorm_pi hz
  rw [h, tiltNorm_zero] at this
  exact absurd this (not_le.2 (pow_pos norm_p_padicComplex_pos _))

theorem pi_fix {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) : σF g (piT z) = piT z := by
  simp [piT, map_sub, σF_z hz hg]

theorem pi_dvd_of {z : Fl p} (hz : IsZeta z) {d : Fl p} (h : nF d ≤ ‖(p : ℂ_[p])‖ ^ p ^ 2) : piT z ∣ d :=
  (tilt_dvd_iff_nF_le _ _).2 (h.trans (norm_p_pow_le_tiltNorm_pi hz))

theorem normal {z : Fl p} (k : ℕ) (Q : Polynomial ℤ) : ∃ m : ℕ → ℕ,
    piT z ∣ Polynomial.aeval (rt k z) Q - ∑ e ∈ Finset.range (p ^ k), (m e : Fl p) * rt k z ^ e := by
  set q : Polynomial ℤ := Polynomial.X ^ (p ^ k) - Polynomial.C 1
  have hk : p ^ k ≠ 0 := (pow_pos hp.out.pos k).ne'
  have qm : q.Monic := Polynomial.monic_X_pow_sub_C 1 hk
  have qd : q.natDegree = p ^ k := Polynomial.natDegree_X_pow_sub_C
  have q1 : q ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at qd; exact hk qd.symm
  have bd := Polynomial.natDegree_modByMonic_lt Q qm q1
  rw [qd] at bd
  refine ⟨fun e => ((Q %ₘ q).coeff e : ZMod p).val, ?_⟩
  have hq : Polynomial.aeval (rt k z) q = piT z := by simp [q, tiltRoot_pow₂, piT]
  have e1 : Polynomial.aeval (rt k z) Q =
      Polynomial.aeval (rt k z) (Q %ₘ q) + piT z * Polynomial.aeval (rt k z) (Q /ₘ q) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q q]
    rw [map_add, map_mul, hq]
  rw [e1, Polynomial.aeval_eq_sum_range' bd]
  have e2 : ∀ e, (Q %ₘ q).coeff e • rt k z ^ e = ((((Q %ₘ q).coeff e : ZMod p).val : ℕ) : Fl p) * rt k z ^ e := by
    intro e; rw [zsmul_eq_mul, ZMod.natCast_val, ZMod.cast_intCast (dvd_refl p)]
  simp only [e2]
  exact ⟨Polynomial.aeval (rt k z) (Q /ₘ q), by ring⟩

theorem InV_zero (z : Fl p) : InV z 0 := ⟨fun _ => 0, fun N => by simp⟩

theorem InV_natCast₂ (z : Fl p) (m : ℕ) : InV z (m : Fl p) := ⟨fun n => if n = 0 then m else 0, fun N => by
  cases N with
  | zero => simp
  | succ N => rw [Finset.sum_range_succ']; simp⟩

theorem InV_add {z x y : Fl p} (hx : InV z x) (hy : InV z y) : InV z (x + y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  refine ⟨fun n => c n + d n, fun N => ?_⟩
  have := dvd_add (hc N) (hd N)
  convert this using 1
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]; ring

theorem InV_pi_mul {z x : Fl p} (hx : InV z x) : InV z (piT z * x) := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun n => if n = 0 then 0 else c (n - 1), fun N => ?_⟩
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
    rw [pow_succ', show piT z * x - ∑ i ∈ Finset.range N, (c i : Fl p) * piT z ^ (i + 1) =
        piT z * (x - ∑ i ∈ Finset.range N, (c i : Fl p) * piT z ^ i) by
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring]
    exact mul_dvd_mul_left _ (hc N)

def IsFractionalZetaSum (z y : Fl p) : Prop := ∃ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → Fl p),
  (∀ je ∈ S, IsExp (p := p) je ∧ InV z (v je)) ∧ y = ∑ je ∈ S, zr z je.1 ^ je.2 * v je

theorem isFractionalZetaSum_zero (z : Fl p) : IsFractionalZetaSum z 0 := ⟨∅, fun _ => 0, by simp, by simp⟩

theorem isFractionalZetaSum_add {z x y : Fl p} (hx : IsFractionalZetaSum z x) (hy : IsFractionalZetaSum z y) : IsFractionalZetaSum z (x + y) := by
  obtain ⟨S, v, hv, rfl⟩ := hx
  obtain ⟨T, w, hw, rfl⟩ := hy
  refine ⟨S ∪ T, fun je => (if je ∈ S then v je else 0) + (if je ∈ T then w je else 0), fun je hje => ?_, ?_⟩
  · rcases Finset.mem_union.1 hje with h | h
    · refine ⟨(hv je h).1, InV_add (by rw [if_pos h]; exact (hv je h).2) ?_⟩
      split_ifs with h'
      exacts [(hw je h').2, InV_zero z]
    · refine ⟨(hw je h).1, InV_add ?_ (by rw [if_pos h]; exact (hw je h).2)⟩
      split_ifs with h'
      exacts [(hv je h').2, InV_zero z]
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

theorem isFractionalZetaSum_pi_mul {z y : Fl p} (hy : IsFractionalZetaSum z y) : IsFractionalZetaSum z (piT z * y) := by
  obtain ⟨S, v, hv, rfl⟩ := hy
  refine ⟨S, fun je => piT z * v je, fun je h => ⟨(hv je h).1, InV_pi_mul (hv je h).2⟩, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem isFractionalZetaSum_sum {z : Fl p} {ι : Type} (s : Finset ι) (f : ι → Fl p) (h : ∀ i ∈ s, IsFractionalZetaSum z (f i)) :
    IsFractionalZetaSum z (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsFractionalZetaSum z) (fun _ _ => isFractionalZetaSum_add) (isFractionalZetaSum_zero z) h

theorem isFractionalZetaSum_single {z : Fl p} (m : ℕ) {je : ℕ × ℕ} (hje : IsExp (p := p) je) :
    IsFractionalZetaSum z (zr z je.1 ^ je.2 * (m : Fl p)) :=
  ⟨{je}, fun _ => m, fun _ _ => ⟨by simp_all, InV_natCast₂ z m⟩, by simp⟩

theorem isFractionalZetaSum_root_pow_mul {z : Fl p} (K e m : ℕ) (e1 : 1 ≤ e) (eK : e < p ^ K) : IsFractionalZetaSum z (rt K z ^ e * (m : Fl p)) := by
  obtain ⟨s, e', hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : e ≠ 0) p hp.out.one_lt.ne'
  have e0 : 0 < e' := Nat.pos_of_ne_zero (by rintro rfl; simp at e1)
  have hs : s < K := by
    by_contra h
    have h1 : p ^ K ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos (not_lt.1 h)
    have h2 : p ^ s ≤ p ^ s * e' := Nat.le_mul_of_pos_right _ e0
    omega
  obtain ⟨j, rfl⟩ : ∃ j, K = j + s := ⟨K - s, by omega⟩
  have ex : IsExp (p := p) (j, e') := by
    refine ⟨by omega, e0, ?_, hd⟩
    rw [pow_add, mul_comm (p ^ j)] at eK
    exact Nat.lt_of_mul_lt_mul_left eK
  have := isFractionalZetaSum_single (z := z) m ex
  have ez : zr z j = rt (j + s) z ^ p ^ s := by rw [root_add_pow₇, rt_eq_iterateFrobeniusEquiv_symm]; rfl
  simp only at this
  rwa [ez, ← pow_mul] at this

theorem approx1 {z : Fl p} (hz : IsZeta z) {y : Fl p} (hy : ∀ g : Γ p, chi g = 1 → σF g y = y) :
    ∃ (K : ℕ) (m : ℕ → ℕ), piT z ∣ y - ∑ e ∈ Finset.range (p ^ K), (m e : Fl p) * rt K z ^ e := by
  have hX : ∀ g : Γ p, chi g = 1 → σF g (rt 2 y) = rt 2 y := fun g hg => by rw [← rt_galois_comm, hy g hg]
  obtain ⟨k, Q, hQ⟩ := approxA hz hX
  obtain ⟨m, hm⟩ := normal (z := z) k (Q ^ p ^ 2)
  refine ⟨k, m, ?_⟩
  have h1 : piT z ∣ y - Polynomial.aeval (rt k z) (Q ^ p ^ 2) := by
    apply pi_dvd_of hz
    have e : y - Polynomial.aeval (rt k z) (Q ^ p ^ 2) = (rt 2 y - Polynomial.aeval (rt k z) Q) ^ p ^ 2 := by
      rw [sub_pow_char_pow, tiltRoot_pow₂, map_pow]
    rw [e, tiltNorm_pow₃]
    exact pow_le_pow_left₀ (tiltNorm_nonneg₄ _) hQ _
  have := dvd_add h1 hm
  rwa [sub_add_sub_cancel] at this

end
end ArtinGaloisProofs.AxSenTateTilt
