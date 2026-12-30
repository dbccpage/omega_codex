import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeneratorPowerNorms
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B3c_of (h1 : B1) (h2 : B2) (g0 : G0) : B3c := by
  intro l _ B _ O sh k ϖ q R _ D te θ t X u hB ht hX hu
  have H1 := h1 l B O sh k ϖ q R D te θ hB
  have H2 := h2 l B O sh k ϖ q R D te θ t X hB ht hX
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  have hθX : θ X = 0 := by
    have e := congrArg θ hX
    rw [map_mul, map_sub, hB.2.1, (hB.1 t).2, ht, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left hϖc
  have hXm : ∀ (m : ℕ) (a b : R), X ^ m * a = X ^ m * b → a = b := by
    intro m a b h
    have h0 : X ^ m * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    have := norm_pow_mul_of_norm_mul_eq X (fun y => (H2.1 y).1) m (a - b)
    rw [h0, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  obtain ⟨⟨E⟩, -, hG, -, -⟩ := g0 l
  obtain ⟨ξ, hξ0, hξs, hξ1, hξp⟩ := exists_compatible_prime_pow_roots_of_unity l E
  obtain ⟨e0, he0, -⟩ := hT.sys ξ hξs
  have hsharpEqOne : sh e0 = 1 := by rw [he0 0 e0 (by simp), hξ0]
  have he0O : e0 ∈ O := by rw [hT.mem, hsharpEqOne, norm_one]
  have overlapIso_one_tmul : e0 ≠ 1 := by
    intro h; apply hξ1
    rw [← he0 1 1 (by rw [h]; simp), map_one]
  let e0O : O := ⟨e0, he0O⟩
  have hθT : θ (te e0O : R) = 1 := (hB.1 e0O).2.trans hsharpEqOne
  have hTA : ((te e0O : D.A) : R) - 1 ∈ D.A := sub_mem (te e0O).2 (one_mem _)
  have hT1 : ((te e0O : D.A) : R) - 1 ≠ 0 := by
    intro h
    have h' : te e0O = 1 := Subtype.ext (by rw [sub_eq_zero] at h; simpa using h)
    have h2' := (hB.1 e0O).1
    rw [h', map_one] at h2'
    exact overlapIso_one_tmul (congrArg Subtype.val h2'.symm)
  have hbd : ∃ i, ¬ X ^ (i + 1) ∣ ((te e0O : D.A) : R) - 1 := by
    by_contra hall
    push Not at hall
    have hpos : 0 < ‖((te e0O : D.A) : R) - 1‖ := norm_pos_iff.mpr hT1
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hpos D.uf.1.2.1
    obtain ⟨b, hbA, hb⟩ := H2.2 i _ hTA ((pow_dvd_pow X (Nat.le_succ i)).trans (hall i))
    have hle : ‖((te e0O : D.A) : R) - 1‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i := by
      rw [hb, mul_pow, mul_assoc, ← map_pow, (D.nr _).1 (ϖ ^ i), norm_pow_mul_of_norm_mul_eq X (fun y => (H2.1 y).1)]
      have hn : ‖((ϖ ^ i : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ i := by push_cast; rw [norm_pow]
      rw [hn]
      exact mul_le_of_le_one_right (by positivity) (bmaxPeriodRing_norm_coe_le_one D ⟨b, hbA⟩)
    linarith
  let m := Nat.find hbd
  have hmspec : ¬ X ^ (m + 1) ∣ ((te e0O : D.A) : R) - 1 := Nat.find_spec hbd
  have hXT : X ∣ ((te e0O : D.A) : R) - 1 := ((H2.1 _).2.1).mp (by rw [map_sub, hθT, map_one, sub_self])
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso; apply hmspec; rw [h0, zero_add, pow_one]; exact hXT
    · exact hpos
  have hmdvd : X ^ m ∣ ((te e0O : D.A) : R) - 1 := by
    have := Nat.find_min hbd (Nat.sub_lt hm0 one_pos)
    have e : Nat.find hbd - 1 + 1 = Nat.find hbd := Nat.sub_add_cancel hm0
    rw [e] at this
    exact not_not.mp this
  obtain ⟨b', hb'⟩ := hmdvd
  have hβ : θ b' ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := ((H2.1 b').2.1).mp h
    exact hmspec ⟨c, by rw [hb', hc, pow_succ, mul_assoc]⟩
  refine ⟨m, hm0, θ b', hβ, fun σ hσ => ?_⟩
  obtain ⟨⟨g, hg⟩, hθac⟩ := H1.2.2 σ hσ
  obtain ⟨K, hK⟩ : ∃ K, m < l ^ K := ⟨m, Nat.lt_pow_self (Fact.out : l.Prime).one_lt⟩
  have hmain : ∀ M, K ≤ M → ‖θ (u σ) ^ m * σ (θ b') - chi σ * θ b'‖ ≤
      ‖(l : ℂ_[l])‖ ^ (M - K) + ((l : ℝ) ^ M)⁻¹ * ‖θ b'‖ := by
    intro M hKM
    obtain ⟨n, hn⟩ := exists_nat_norm_sub_le_inv_prime_pow l ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l]) M
    have hσξ : σ (ξ M) = ξ M ^ n := (hG σ hσ.1).2 M n (ξ M) (hξp M) hn
    have hbij : Function.Bijective fun a : B => a ^ (l ^ M) := by
      have := hT.perf.iterate M
      rwa [pow_iterate] at this
    obtain ⟨eM, heM⟩ := hbij.2 e0
    simp only at heM
    have heMsh : sh eM = ξ M := he0 M eM heM
    have hLpos : 0 < l ^ M := pow_pos (Fact.out : l.Prime).pos M
    have hξn : ‖ξ M‖ = 1 := by
      have := congrArg norm (hξp M)
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hLpos.ne').mp this
    have hξne : ξ M ≠ 0 := by intro h; rw [h, norm_zero] at hξn; exact zero_ne_one hξn
    have heMO : eM ∈ O := by rw [hT.mem, heMsh, hξn]
    have heMne : eM ≠ 0 := by intro h; rw [h, map_zero] at heMsh; exact hξne heMsh.symm
    let eMO : O := ⟨eM, heMO⟩
    have hη'sh : sh ((g eMO : B) / eM ^ n) = 1 := by
      rw [map_div₀, (hg eMO).1, map_pow]
      change σ (sh eM) / sh eM ^ n = 1
      rw [heMsh, hσξ, div_self (pow_ne_zero _ hξne)]
    have hη'O : (g eMO : B) / eM ^ n ∈ O := by rw [hT.mem, hη'sh, norm_one]
    let ηO : O := ⟨_, hη'O⟩
    have heqPrimePowPow : e0O = eMO ^ (l ^ M) := Subtype.ext (by simp [eMO, e0O, heM])
    have hge : g e0O = ηO ^ (l ^ M) * e0O ^ n := by
      apply Subtype.ext
      rw [heqPrimePowPow, map_pow]
      push_cast
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ heMne))]
      ring
    have hθP : θ (te ηO : R) = 1 := (hB.1 ηO).2.trans hη'sh
    have hteg : ((te (g e0O) : D.A) : R) = ((te ηO : D.A) : R) ^ (l ^ M) * ((te e0O : D.A) : R) ^ n := by
      rw [hge, map_mul, map_pow, map_pow]; simp
    have hPA : ((te ηO : D.A) : R) - 1 ∈ D.A := sub_mem (te ηO).2 (one_mem _)
    obtain ⟨w, hw⟩ := ((H2.1 (((te ηO : D.A) : R) - 1)).2.1).mp (by rw [map_sub, hθP, map_one, sub_self])
    have hmL : m ≤ l ^ M := (le_of_lt hK).trans (Nat.pow_le_pow_right (Fact.out : l.Prime).pos hKM)
    obtain ⟨Hh, hH⟩ := exists_one_add_pow_sub_one_eq_sum_choose_add (((te ηO : D.A) : R) - 1) (l ^ M) m hmL
    have hdiv : ∀ j ∈ Finset.Ico 1 (m + 1), l ^ (M - K) ∣ Nat.choose (l ^ M) j := fun j hj => by
      have hj := Finset.mem_Ico.mp hj
      exact primePow_sub_dvd_choose_primePow (Fact.out : l.Prime) (by omega) (by omega) (by omega)
    set a' : R := ∑ j ∈ Finset.Ico 1 (m + 1), ((Nat.choose (l ^ M) j / l ^ (M - K) : ℕ) : R) *
      (((te ηO : D.A) : R) - 1) ^ j with ha'def
    have hmid : (∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (l ^ M) j : R) * (((te ηO : D.A) : R) - 1) ^ j) =
        (l : R) ^ (M - K) * a' := by
      rw [ha'def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc]
      congr 1
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (hdiv j hj)]
    have ha'A : a' ∈ D.A :=
      Subring.sum_mem _ fun j _ => Subring.mul_mem _ (natCast_mem _ _) (Subring.pow_mem _ hPA _)
    have hac := congrArg (D.ac σ) hb'
    rw [map_sub, map_one, (hg e0O).2, hteg, map_mul, map_pow, hu σ hσ] at hac
    have hgs := geom_sum_mul ((te e0O : D.A) : R) n
    set Q : R := u σ ^ m * D.ac σ b' - ((te ηO : D.A) : R) ^ (l ^ M) * b' *
      ∑ i ∈ Finset.range n, ((te e0O : D.A) : R) ^ i with hQdef
    have hQ : X ^ m * Q = ((te ηO : D.A) : R) ^ (l ^ M) - 1 := by
      rw [hQdef]
      linear_combination -hac + ((te ηO : D.A) : R) ^ (l ^ M) * (∑ i ∈ Finset.range n, ((te e0O : D.A) : R) ^ i) * hb'
        - ((te ηO : D.A) : R) ^ (l ^ M) * hgs
    have hsimp : (1 + (((te ηO : D.A) : R) - 1)) = ((te ηO : D.A) : R) := by ring
    rw [hsimp, hmid, hw] at hH
    have hY : (l : R) ^ (M - K) * a' = X ^ m * (Q - X * w ^ (m + 1) * Hh) := by
      linear_combination -hH - hQ
    have hl0 : (l : k.1) ≠ 0 := by
      intro h
      have h' : ((l : k.1) : ℂ_[l]) = 0 := by rw [h]; rfl
      push_cast at h'
      exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h')
    have hla : (l : R) ^ (M - K) = D.al ((l : k.1) ^ (M - K)) := by simp
    have hXa : X ^ m ∣ a' := ⟨D.al (((l : k.1) ^ (M - K))⁻¹) * (Q - X * w ^ (m + 1) * Hh), by
      calc a' = D.al (((l : k.1) ^ (M - K))⁻¹) * ((l : R) ^ (M - K) * a') := by
              rw [hla, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hl0), map_one, one_mul]
        _ = _ := by rw [hY]; ring⟩
    obtain ⟨bb, hbbA, hbb⟩ := H2.2 m a' ha'A hXa
    have hQe : Q - X * w ^ (m + 1) * Hh = (l : R) ^ (M - K) * (D.al ϖ ^ m * bb) := by
      apply hXm m
      rw [← hY, hbb]; ring
    have hθQ := congrArg θ hQe
    rw [hQdef] at hθQ
    simp only [map_sub, map_mul, map_pow, map_sum, map_natCast, hθX, hθP, hθT, hB.2.1, (hθac b').1, zero_mul,
      sub_zero, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hθQ
    have hsplit : θ (u σ) ^ m * σ (θ b') - chi σ * θ b' =
        (l : ℂ_[l]) ^ (M - K) * ((ϖ : ℂ_[l]) ^ m * θ bb) + ((n : ℂ_[l]) - chi σ) * θ b' := by
      linear_combination hθQ
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_pow, norm_mul, norm_pow]
      have h1' : ‖(ϖ : ℂ_[l])‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) D.uf.1.2.1.le
      have h2' : ‖θ bb‖ ≤ 1 := (hB.2.2 bb).trans (bmaxPeriodRing_norm_coe_le_one D ⟨bb, hbbA⟩)
      calc ‖(l : ℂ_[l])‖ ^ (M - K) * (‖(ϖ : ℂ_[l])‖ ^ m * ‖θ bb‖) ≤ ‖(l : ℂ_[l])‖ ^ (M - K) * (1 * 1) := by gcongr
        _ = _ := by ring
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hn) (norm_nonneg _)
  by_contra hne
  have hd : 0 < ‖θ (u σ) ^ m * σ (θ b') - chi σ * θ b'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hρ := norm_natCast_prime_padicComplex_lt_one l
  have hρ0 : 0 ≤ ‖(l : ℂ_[l])‖ := norm_nonneg _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hd (by positivity : (0:ℝ) < 1 + ‖θ b'‖)) hρ
  have hb := hmain (K + N) (Nat.le_add_right K N)
  rw [Nat.add_sub_cancel_left] at hb
  have he : ((l : ℝ) ^ (K + N))⁻¹ ≤ ‖(l : ℂ_[l])‖ ^ N := by
    rw [padicComplex_norm_prime_eq_inv₂, ← inv_pow, pow_add]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)))
  have : ‖θ (u σ) ^ m * σ (θ b') - chi σ * θ b'‖ ≤ ‖(l : ℂ_[l])‖ ^ N * (1 + ‖θ b'‖) := by
    calc _ ≤ _ := hb
      _ ≤ ‖(l : ℂ_[l])‖ ^ N + ‖(l : ℂ_[l])‖ ^ N * ‖θ b'‖ := by gcongr
      _ = _ := by ring
  rw [lt_div_iff₀ (by positivity)] at hN
  linarith
end PadicSections.G.HilbertFormsHodgeTate
