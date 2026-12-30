import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.Asymptotics
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeReduction

theorem rec_bound (R S : ℝ) (hR : 0 ≤ R) (hRS : R < S) (hS : 1 ≤ S) (l : Multiset ℂ) (hl : ∀ z ∈ l, ‖z‖ ≤ R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (a : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ j < Multiset.card l, ‖a j‖ ≤ M) →
      (∀ t, ∑ j ∈ Finset.range (Multiset.card l + 1),
        (l.map fun z => Polynomial.X - Polynomial.C z).prod.coeff j * a (t + j) = 0) →
      ∀ t, ‖a t‖ ≤ L * S ^ t * M := by
  induction l using Multiset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, fun a M hM _ h t => ?_⟩
    have := h t
    simp at this
    rw [this]; simp only [norm_zero]; positivity
  | cons z l ih =>
    obtain ⟨L', hL', ih⟩ := ih fun w hw => hl w (Multiset.mem_cons_of_mem hw)
    have hz : ‖z‖ ≤ R := hl z (Multiset.mem_cons_self _ _)
    have hd : 0 < S - R := sub_pos.2 hRS
    refine ⟨max 1 (L' * (1 + R) / (S - R)), le_max_left _ _, fun a M hM ha h t => ?_⟩
    set L := max 1 (L' * (1 + R) / (S - R)) with hL
    set P := (l.map fun w => Polynomial.X - Polynomial.C w).prod with hP
    have hdeg : P.natDegree = Multiset.card l := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card l
    have hb : ∀ t, ‖a (t + 1) - z * a t‖ ≤ L' * S ^ t * ((1 + R) * M) := by
      refine ih (fun t => a (t + 1) - z * a t) ((1 + R) * M) (by positivity) (fun j hj => ?_) (fun t => ?_)
      · calc ‖a (j + 1) - z * a j‖ ≤ ‖a (j + 1)‖ + ‖z * a j‖ := norm_sub_le _ _
          _ ≤ M + R * M := by
              rw [norm_mul]
              gcongr
              · exact ha _ (by simpa using hj)
              · exact ha _ (by rw [Multiset.card_cons]; omega)
          _ = (1 + R) * M := by ring
      · have h0 := h t
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, ← hP] at h0
        have htop : P.coeff (Multiset.card l + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [sub_mul, Polynomial.coeff_sub, Finset.sum_sub_distrib, Polynomial.coeff_C_mul] at h0
        have e1 : ∑ j ∈ Finset.range (Multiset.card l + 1 + 1), (Polynomial.X * P).coeff j * a (t + j) =
            ∑ j ∈ Finset.range (Multiset.card l + 1), (Polynomial.X * P).coeff (j + 1) * a (t + (j + 1)) +
              (Polynomial.X * P).coeff 0 * a (t + 0) := Finset.sum_range_succ' _ _
        have e2 : ∑ j ∈ Finset.range (Multiset.card l + 1 + 1), z * P.coeff j * a (t + j) =
            ∑ j ∈ Finset.range (Multiset.card l + 1), z * P.coeff j * a (t + j) +
              z * P.coeff (Multiset.card l + 1) * a (t + (Multiset.card l + 1)) := Finset.sum_range_succ _ _
        rw [e1, e2] at h0
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, zero_mul, add_zero, htop, mul_zero] at h0
        rw [← h0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_assoc t j 1]
        ring
    induction t with
    | zero =>
      calc ‖a 0‖ ≤ 1 * 1 * M := by rw [one_mul, one_mul]; exact ha 0 (by rw [Multiset.card_cons]; omega)
        _ ≤ L * S ^ 0 * M := by rw [pow_zero]; gcongr; exact le_max_left _ _
    | succ t iht =>
      have hLL : L' * (1 + R) ≤ L * (S - R) := by
        rw [← div_le_iff₀ hd]; exact le_max_right _ _
      calc ‖a (t + 1)‖ = ‖(a (t + 1) - z * a t) + z * a t‖ := by rw [sub_add_cancel]
        _ ≤ L' * S ^ t * ((1 + R) * M) + R * (L * S ^ t * M) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
            gcongr
            exact hb t
        _ = (L' * (1 + R) + R * L) * (S ^ t * M) := by ring
        _ ≤ (L * S) * (S ^ t * M) := by gcongr; linarith
        _ = L * S ^ (t + 1) * M := by ring

variable {κ : Type} {m : ℕ}

def gap (ν : Fin (m + 1) → ℤ) (i : Fin m) : ℤ := ν i.castSucc - ν i.succ
def dir (i : Fin m) (l : Fin (m + 1)) : ℤ := if l.val ≤ i.val then 1 else 0

theorem gap_add (ν : Fin (m + 1) → ℤ) (i j : Fin m) (s : ℤ) :
    gap (fun l => ν l + s * dir i l) j = gap ν j + if j = i then s else 0 := by
  have h := Fin.val_castSucc j
  have h' := Fin.val_succ j
  unfold gap dir
  simp only [h, h', Fin.ext_iff]
  split_ifs <;> omega

theorem centre (f : (Fin (m + 1) → ℤ) → κ → ℂ) (B : ℝ) (ζ : ℂ) (hB : 1 ≤ B) (h1 : B⁻¹ ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ B)
    (hc : ∀ ν k, f (fun l => ν l + 1) k = ζ * f ν k) (z : ℤ) :
    ∀ (ν : Fin (m + 1) → ℤ) (k : κ), ‖f (fun l => ν l + z) k‖ ≤ B ^ z.natAbs * ‖f ν k‖ := by
  have hB0 : 0 < B := by linarith
  have hup : ∀ ν k, ‖f (fun l => ν l + 1) k‖ ≤ B * ‖f ν k‖ := fun ν k => by
    rw [hc, norm_mul]; gcongr
  have hdn : ∀ ν k, ‖f ν k‖ ≤ B * ‖f (fun l => ν l + 1) k‖ := fun ν k => by
    rw [hc, norm_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    calc (1 : ℝ) = B * B⁻¹ := (mul_inv_cancel₀ hB0.ne').symm
      _ ≤ B * ‖ζ‖ := by gcongr
  induction z using Int.induction_on with
  | zero => intro ν k; simp
  | succ p ih =>
    intro ν k
    have e : ((p : ℤ) + 1).natAbs = (p : ℤ).natAbs + 1 := by omega
    rw [e, pow_succ', mul_assoc]
    have := hup (fun l => ν l + (p : ℤ)) k
    simp only [add_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_left (ih ν k) hB0.le)
  | pred p ih =>
    intro ν k
    have e : (-(p : ℤ) - 1).natAbs = (-(p : ℤ)).natAbs + 1 := by omega
    rw [e, pow_succ', mul_assoc]
    have := hdn (fun l => ν l + (-(p : ℤ) - 1)) k
    simp only [add_assoc, sub_add_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (ih ν k) hB0.le)

theorem box (ν : Fin (m + 1) → ℤ) (N : ℕ) (h0 : ν (Fin.last m) = 0) (hg : ∀ i, |gap ν i| ≤ N) :
    ∑ l, (ν l).natAbs ≤ (m + 1) * (m * N) := by
  have h : ∀ l : Fin (m + 1), (ν l).natAbs ≤ (m - l.val) * N := by
    intro l
    induction l using Fin.reverseInduction with
    | last => simp [h0]
    | cast i ih =>
      have h1 := abs_le.1 (hg i)
      unfold gap at h1
      have e : m - i.val = (m - (i.val + 1)) + 1 := by omega
      rw [Fin.val_castSucc, e, add_mul, one_mul]
      rw [Fin.val_succ] at ih
      omega
  refine (Finset.sum_le_sum fun l _ => (h l).trans (Nat.mul_le_mul_right N (Nat.sub_le m l.val))).trans ?_
  simp

theorem rate (f : (Fin (m + 1) → ℤ) → κ → ℂ) (B C A : ℝ) (ζ : ℂ) (c : ℕ) (D : Fin m → ℕ) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hC : 0 ≤ C) (hsupp : ∀ ν k, f ν k ≠ 0 → ∀ i, -(c : ℤ) ≤ gap ν i)
    (hbd : ∀ ν k, ‖f ν k‖ ≤ C * A ^ ∑ l, (ν l).natAbs)
    (h1 : B⁻¹ ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ B) (hc : ∀ ν k, f (fun l => ν l + 1) k = ζ * f ν k)
    (hrec : ∀ i : Fin m, ∃ L : ℝ, 0 ≤ L ∧ ∀ ν k M, 0 ≤ M → (c : ℤ) ≤ gap ν i →
      (∀ s : ℕ, s < D i → ‖f (fun l => ν l + s * dir i l) k‖ ≤ M) →
      ∀ t : ℕ, ‖f (fun l => ν l + t * dir i l) k‖ ≤ L * B ^ t * M) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ν k, ‖f ν k‖ ≤ C' * (B ^ 3) ^ ∑ l, (ν l).natAbs := by
  have hB0 : 0 < B := by linarith
  have key : ∀ T : Finset (Fin m), ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ν k, ν (Fin.last m) = 0 →
      (∀ i, i ∉ T → gap ν i < c + D i) → ‖f ν k‖ ≤ C₁ * B ^ ∑ i, (gap ν i).toNat := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨C * A ^ ((m + 1) * (m * (c + ∑ i, D i))), by positivity, fun ν k h0 hlt => ?_⟩
      by_cases hf : f ν k = 0
      · rw [hf, norm_zero]; positivity
      · refine (hbd ν k).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (box ν _ h0 fun i => ?_)) hC).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)))
        have := hsupp ν k hf i
        have := hlt i (Finset.notMem_empty i)
        have := Finset.single_le_sum (f := D) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [abs_le]
        constructor <;> omega
    | insert i T hiT ih =>
      obtain ⟨C₁, hC₁, ih⟩ := ih
      obtain ⟨L, hL, hrec⟩ := hrec i
      refine ⟨max C₁ (L * C₁ * B ^ D i), hC₁.trans (le_max_left _ _), fun ν k h0 hlt => ?_⟩
      by_cases hi : gap ν i < c + D i
      · refine (ih ν k h0 fun j hj => ?_).trans (by gcongr; exact le_max_left _ _)
        by_cases hji : j = i
        · subst hji; exact hi
        · exact hlt j (by simp [hji, hj])
      · obtain ⟨t, ht⟩ : ∃ t : ℕ, gap ν i = c + t := ⟨(gap ν i - c).toNat, by omega⟩
        set ν₀ : Fin (m + 1) → ℤ := fun l => ν l + (-(t : ℤ)) * dir i l with hν₀
        set E := ∑ j ∈ Finset.univ.erase i, (gap ν j).toNat with hE
        have hgap : ∀ (s : ℕ) (j : Fin m), gap (fun l => ν₀ l + s * dir i l) j =
            gap ν j + if j = i then (s : ℤ) - t else 0 := by
          intro s j
          rw [gap_add, hν₀, gap_add]
          split_ifs <;> omega
        have hsum : ∀ (g : Fin m → ℕ), ∑ j, g j = g i + ∑ j ∈ Finset.univ.erase i, g j := fun g =>
          (Finset.add_sum_erase _ g (Finset.mem_univ i)).symm
        have hs : ∀ s : ℕ, s < D i → ‖f (fun l => ν₀ l + s * dir i l) k‖ ≤ C₁ * B ^ (c + D i + E) := by
          intro s hs
          refine (ih _ k ?_ fun j hj => ?_).trans ?_
          · have : dir i (Fin.last m) = 0 := by simp [dir]
            simp [hν₀, this, h0]
          · rw [hgap]
            by_cases hji : j = i
            · subst hji; simp; omega
            · simp [hji]; exact hlt j (by simp [hji, hj])
          · refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB ?_) hC₁
            rw [hsum]
            refine Nat.add_le_add (by rw [hgap, if_pos rfl]; omega) (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
            simp [hgap, Finset.ne_of_mem_erase hj]
        have h := hrec ν₀ k _ (by positivity) (by rw [hν₀, gap_add, if_pos rfl]; omega) hs t
        have e : (fun l => ν₀ l + (t : ℤ) * dir i l) = ν := by funext l; simp [hν₀]
        rw [e] at h
        refine h.trans ?_
        have e2 : ∑ j, (gap ν j).toNat = c + t + E := by rw [hsum, ← hE]; congr 1; omega
        rw [e2]
        calc L * B ^ t * (C₁ * B ^ (c + D i + E)) = (L * C₁ * B ^ D i) * B ^ (c + t + E) := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
  obtain ⟨C₁, hC₁, key⟩ := key Finset.univ
  refine ⟨C₁, hC₁, fun ν k => ?_⟩
  set z := ν (Fin.last m) with hz
  have h := centre f B ζ hB h1 h2 hc z (fun l => ν l - z) k
  simp only [sub_add_cancel] at h
  have hk := key (fun l => ν l - z) k (by simp [hz]) (fun i hi => absurd (Finset.mem_univ i) hi)
  refine h.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans ?_)
  rw [mul_left_comm, ← pow_add, ← pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB ?_) hC₁
  have hg : ∑ i, (gap (fun l => ν l - z) i).toNat ≤ ∑ i : Fin m, ((ν i.castSucc).natAbs + (ν i.succ).natAbs) :=
    Finset.sum_le_sum fun i _ => by simp only [gap]; omega
  rw [Finset.sum_add_distrib] at hg
  have hc1 := Fin.sum_univ_castSucc fun l => (ν l).natAbs
  have hc2 := Fin.sum_univ_succ fun l => (ν l).natAbs
  rw [← hz] at hc1
  omega

end ArtinGaloisProofs.WhittakerGaugeReduction

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

theorem whittakerGaugeBoxReductionClaim_holds : ArtinGalois.EllipticWhittakerLocal.WhittakerGaugeBoxReductionClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.WhittakerGaugeBoxReductionClaim ArtinGalois.EllipticWhittakerLocal.WhittakerGaugeBoxReduction
  intro x D n W hG hR hC
  obtain ⟨c₀, C, A, hA, hG⟩ := hG
  obtain ⟨c₁, hR⟩ := hR
  obtain ⟨ζ, hζ1, hζ2, hζ⟩ := hC
  have hq : (1 : ℝ) < x.q := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have hC0 : ∀ (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n), ‖LocalCorrespondence.ev W (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val)‖ ≤
      (max C 0) * A ^ ∑ i, (μ i).natAbs := fun μ k => (hG () μ k).2.trans (by gcongr; exact le_max_left _ _)
  rcases n with _ | m
  · refine ⟨c₀, max C 0, fun μ k => ⟨(hG () μ k).1, (hC0 μ k).trans (le_of_eq (by simp))⟩⟩
  set B : ℝ := (x.q : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) with hBdef
  have hB : 1 ≤ B := Real.one_le_rpow hq.le (by positivity)
  let f : (Fin (m + 1) → ℤ) → RamanujanSelberg.KO x.v (m + 1) → ℂ :=
    fun ν k => LocalCorrespondence.ev W (diagonal (fun l => (D.ϖ ^ ν l).val) * k.1.val)
  have hi : ∀ i : Fin m, i.castSucc.val + 1 < m + 1 := fun i => by simp
  choose Q hQm hQr hQ using fun i : Fin m => hR i.castSucc (hi i)
  obtain ⟨C', hC', hmain⟩ := ArtinGaloisProofs.WhittakerGaugeReduction.rate f B (max C 0) A ζ (max c₀ c₁) (fun i => (Q i).natDegree) hB hA
    (le_max_right _ _)
    (fun ν k h i => by
      have := (hG () ν k).1 h i.castSucc i.succ (by simp)
      simp only [ArtinGaloisProofs.WhittakerGaugeReduction.gap]
      omega)
    hC0
    (by rw [hBdef, ← Real.rpow_neg (by positivity), ← neg_div]; exact hζ1) hζ2 hζ
    (fun i => by
      have hcard : Multiset.card (Q i).roots = (Q i).natDegree :=
        ((IsAlgClosed.splits (Q i)).natDegree_eq_card_roots).symm
      have hprod : ((Q i).roots.map fun z => Polynomial.X - Polynomial.C z).prod = Q i :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hQm i) hcard
      obtain ⟨L, hL, hb⟩ := ArtinGaloisProofs.WhittakerGaugeReduction.rec_bound ((x.q : ℝ) ^ ((((i.castSucc).val : ℝ) + 1) / 2)) B (by positivity)
        (by
          refine Real.rpow_lt_rpow_of_exponent_lt hq ?_
          have : (i.val : ℝ) < m := by exact_mod_cast i.isLt
          simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          linarith) hB (Q i).roots (hQr i)
      refine ⟨L, zero_le_one.trans hL, fun ν k M hM hg hs t => ?_⟩
      refine hb (fun s : ℕ => f (fun l => ν l + (s : ℤ) * ArtinGaloisProofs.WhittakerGaugeReduction.dir i l) k) M hM
        (fun j hj => hs j (hcard ▸ hj)) (fun t => ?_) t
      rw [hprod, hcard]
      have := hQ i (fun l => ν l + (t : ℤ) * ArtinGaloisProofs.WhittakerGaugeReduction.dir i l) k (fun h => by
        have e : (⟨i.castSucc.val + 1, h⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
        have h3 := ArtinGaloisProofs.WhittakerGaugeReduction.gap_add ν i i (t : ℤ)
        rw [if_pos rfl] at h3
        simp only [ArtinGaloisProofs.WhittakerGaugeReduction.gap] at h3 hg
        rw [e]
        omega)
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      have e : (fun l : Fin (m + 1) => ν l + ((t + j : ℕ) : ℤ) * ArtinGaloisProofs.WhittakerGaugeReduction.dir i l) =
          fun l => ν l + (t : ℤ) * ArtinGaloisProofs.WhittakerGaugeReduction.dir i l + (j : ℤ) * (if l.val ≤ i.castSucc.val then 1 else 0) := by
        funext l; simp [ArtinGaloisProofs.WhittakerGaugeReduction.dir]; split_ifs <;> ring
      simp only [f]
      rw [show (fun l : Fin (m + 1) => (D.ϖ ^ (ν l + ((t + j : ℕ) : ℤ) * ArtinGaloisProofs.WhittakerGaugeReduction.dir i l)).val) = _ from
        congrArg (fun (g : Fin (m + 1) → ℤ) l => (D.ϖ ^ g l).val) e])
  refine ⟨c₀, C', fun μ k => ⟨(hG () μ k).1, (hmain μ k).trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC'
  calc B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
    _ = (x.q : ℝ) ^ (2 * (m + 1)) := by
      rw [hBdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1; push_cast; ring

end ArtinGalois.EllipticWhittakerLocal
