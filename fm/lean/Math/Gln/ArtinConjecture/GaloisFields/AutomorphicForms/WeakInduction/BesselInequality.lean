import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.NormSquare
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence

section near
variable {F : Type} [Field F] [NumberField F]

def Lin (S : Set (Dat F)) : Prop := (0 : Dat F) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℂ, x + t • y ∈ S

def infDistSq (S : Set (Dat F)) (b : Dat F) : ℝ := sInf ((fun u => nq (b - u)) '' S)

theorem infDistSq_le {S : Set (Dat F)} {b u : Dat F} (hS : ∀ x ∈ S, HasFiniteNorm x) (hb : HasFiniteNorm b) (hu : u ∈ S) :
    infDistSq S b ≤ nq (b - u) :=
  csInf_le ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact nq_nonneg₂ (fin_sub hb (hS x hx))⟩ ⟨u, hu, rfl⟩

theorem exists_normSq_lt_infDistSq_add {S : Set (Dat F)} (b : Dat F) (h0 : (0 : Dat F) ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ S, nq (b - u) < infDistSq S b + ε := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image (fun u => nq (b - u)) ⟨0, h0⟩) (lt_add_of_pos_right (infDistSq S b) hε)
  exact ⟨u, hu, h⟩

theorem infDistSq_nonneg {S : Set (Dat F)} {b : Dat F} (hS : ∀ x ∈ S, HasFiniteNorm x) (hb : HasFiniteNorm b) (h0 : (0 : Dat F) ∈ S) :
    0 ≤ infDistSq S b :=
  le_csInf ⟨_, ⟨0, h0, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact nq_nonneg₂ (fin_sub hb (hS x hx)))

theorem nq_smul_eq_norm_sq_mul {w : Dat F} (t : ℂ) (hw : HasFiniteNorm w) : nq (t • w) = ‖t‖ ^ 2 * nq w := by
  unfold nq
  rw [datumInner_smul_left _ hw (fin_smul _ hw), dataInner_smul_right _ hw hw, ip_self_eq_nq hw, ← mul_assoc, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem near_orth {S : Set (Dat F)} (hL : Lin S) (hS : ∀ x ∈ S, HasFiniteNorm x) {b u w : Dat F} (hb : HasFiniteNorm b)
    (hu : u ∈ S) (hw : w ∈ S) {ε N : ℝ} (hN : 0 < N) (hwN : nq w ≤ N) (hε : nq (b - u) ≤ infDistSq S b + ε) :
    ‖ip (b - u) w‖ ^ 2 ≤ ε * N := by
  set y := b - u with hy
  have hyf : HasFiniteNorm y := fin_sub hb (hS u hu)
  have hwf := hS w hw
  set c := ip y w with hc
  set t : ℂ := c / N with ht
  have hmem : u + t • w ∈ S := hL.2 u hu w hw t
  have h1 := infDistSq_le hS hb hmem
  have e : b - (u + t • w) = y - t • w := by rw [hy]; abel
  rw [e, nq_sub_expand hyf (fin_smul _ hwf), dataInner_smul_right _ hyf hwf, nq_smul_eq_norm_sq_mul _ hwf] at h1
  have hre : (star t * c).re = ‖c‖ ^ 2 / N := by
    rw [ht, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ c),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hnt : ‖t‖ ^ 2 = ‖c‖ ^ 2 / N ^ 2 := by
    rw [ht, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le, div_pow]
  rw [hre, hnt] at h1
  have hA : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
  have h2 : ‖c‖ ^ 2 / N ^ 2 * nq w ≤ ‖c‖ ^ 2 / N := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN]
    have : ‖c‖ ^ 2 * nq w * N ≤ ‖c‖ ^ 2 * N * N := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwN hN.le) hA
    nlinarith
  have h3 : ‖c‖ ^ 2 / N ≤ ε := by linarith
  rwa [div_le_iff₀ hN] at h3

theorem bessel {r : ℕ → Dat F} {w : Dat F} {M : ℝ} (hM : 0 < M) (hr : ∀ i, HasFiniteNorm (r i)) (hw : HasFiniteNorm w)
    (horth : ∀ i j, i ≠ j → ip (r i) (r j) = 0) (hnorm : ∀ i, nq (r i) ≤ M) (s : Finset ℕ) :
    ∑ i ∈ s, ‖ip w (r i)‖ ^ 2 ≤ M * nq w := by
  set c : ℕ → ℂ := fun i => ip w (r i) with hc
  set t : ℕ → ℂ := fun i => c i / M with ht
  set x : Dat F := ∑ i ∈ s, t i • r i with hx
  have hxi : ∀ i ∈ s, HasFiniteNorm (t i • r i) := fun i _ => fin_smul _ (hr i)
  have hxf : HasFiniteNorm x := fin_sum s _ hxi
  have h0 := nq_nonneg₂ (fin_sub hw hxf)
  rw [nq_sub_expand hw hxf] at h0
  have e1 : ip w x = ∑ i ∈ s, star (t i) * c i := by
    rw [hx, dataInner_sum_right s _ w hxi hw]
    exact Finset.sum_congr rfl fun i _ => dataInner_smul_right _ hw (hr i)
  have e1' : (ip w x).re = (∑ i ∈ s, ‖c i‖ ^ 2) / M := by
    rw [e1, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht]; simp only
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (c i)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have e2 : ip x x = ∑ i ∈ s, t i * star (t i) * ip (r i) (r i) := by
    rw [hx, dataInner_sum_left s _ _ hxi hxf]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dataInner_sum_right s _ _ hxi (hxi i hi), Finset.sum_eq_single i]
    · rw [datumInner_smul_left _ (hr i) (fin_smul _ (hr i)), dataInner_smul_right _ (hr i) (hr i)]; ring
    · intro j _ hji
      rw [datumInner_smul_left _ (hr i) (fin_smul _ (hr j)), dataInner_smul_right _ (hr i) (hr j), horth i j (Ne.symm hji)]; ring
    · intro h; exact absurd hi h
  have e2' : nq x ≤ (∑ i ∈ s, ‖c i‖ ^ 2) / M := by
    unfold nq; rw [e2, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ip_self_eq_nq (hr i), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hti : ‖t i‖ ^ 2 = ‖c i‖ ^ 2 / M ^ 2 := by
      rw [ht]; simp only; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_pow]
    have : ((↑(‖t i‖ ^ 2) : ℂ) * (↑(nq (r i)) : ℂ)).re = ‖t i‖ ^ 2 * nq (r i) := by norm_cast
    push_cast at this ⊢
    rw [this, hti]
    have hn := hnorm i
    have hn0 := nq_nonneg₂ (hr i)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hM]
    have hA : 0 ≤ ‖c i‖ ^ 2 := sq_nonneg _
    have : ‖c i‖ ^ 2 * nq (r i) * M ≤ ‖c i‖ ^ 2 * M * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hM.le) hA
    nlinarith
  rw [e1'] at h0
  have h4 : (∑ i ∈ s, ‖c i‖ ^ 2) / M ≤ nq w := by linarith
  rwa [div_le_iff₀ hM, mul_comm] at h4

theorem bessel_tend {r : ℕ → Dat F} {w : Dat F} {M : ℝ} (hM : 0 < M) (hr : ∀ i, HasFiniteNorm (r i)) (hw : HasFiniteNorm w)
    (horth : ∀ i j, i ≠ j → ip (r i) (r j) = 0) (hnorm : ∀ i, nq (r i) ≤ M) :
    Tendsto (fun i => ip (r i) w) atTop (𝓝 0) := by
  have hs : Summable fun i => ‖ip w (r i)‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (bessel hM hr hw horth hnorm)
  have h1 : Tendsto (fun i => ‖ip w (r i)‖ ^ 2) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have h2 : Tendsto (fun i => ‖ip w (r i)‖) atTop (𝓝 0) := by
    have := h1.sqrt; simp only [Real.sqrt_zero] at this
    exact this.congr fun i => Real.sqrt_sq (norm_nonneg _)
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun i => ?_)
  rw [datumInner_conj_symm (hr i) hw, norm_star]

end near
end ArtinGaloisProofs.e_core
