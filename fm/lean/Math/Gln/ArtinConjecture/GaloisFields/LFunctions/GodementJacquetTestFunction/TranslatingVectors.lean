import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.FirstRowMatrix
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

def TT (D : Ms x) (n : ℕ) (j : ℕ) (d : ℤ) : Finset (Fin n → x.K) :=
  Fintype.piFinset fun l => if l.val = 0 then {0} else (LocalHarmonicAnalysis.Four.RR' x.v j).image fun ρ => (D.ϖ : x.K) ^ d * ρ

theorem tG_cover_of_mem_Xk (D : Ms x) {n : ℕ} (h : 0 < n) (m : ℕ) (d : ℤ) (hm1 : 1 ≤ m) (j : ℕ) (g : x.G n)
    (hg : g ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m + j)) :
    ∃ ν ∈ TT D n j d, ∃ g' ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m), g = tG D h j ν * g' := by
  obtain ⟨hr, hr0, hr1⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1.le h
  set i0 : Fin n := ⟨0, h⟩
  obtain ⟨hgB, hgd⟩ := hg
  obtain ⟨b1, b2, b3, b4, b5⟩ := box_entry_bounds D m d hm1 hgB
  obtain ⟨c, hcb, hc0, hcid⟩ := box_dec D m d hm1 g hgB i0 rfl
  have hϖ0 : (D.ϖ : x.K) ≠ 0 := Units.ne_zero _
  have hch : ∀ l : Fin n, ∃ ρ ∈ LocalHarmonicAnalysis.Four.RR' x.v j,
      ‖(if l.val = 0 then 0 else c l * ((D.ϖ : x.K) ^ d)⁻¹) - ρ‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ j := by
    intro l
    refine (LocalHarmonicAnalysis.Four.R_spec x.v j).2.2.2 _ ?_
    split_ifs with hl
    · simp
    · rw [norm_mul, norm_inv, norm_zpow]
      have := hcb l hl
      rw [mul_inv_le_iff₀ (zpow_pos hr0 _), one_mul]
      exact this
  choose ρ hρ hρ' using hch
  set ν : Fin n → x.K := fun l => if l.val = 0 then 0 else (D.ϖ : x.K) ^ d * ρ l with hνdef
  have hνT : ν ∈ TT D n j d := by
    refine Fintype.mem_piFinset.2 fun l => ?_
    by_cases hl : l.val = 0
    · simp [ν, hl]
    · simp only [ν, hl, if_false]
      exact Finset.mem_image_of_mem _ (hρ l)
  have hcν : ∀ l : Fin n, l.val ≠ 0 → ‖c l - ν l‖ ≤ r ^ (d + j) := fun l hl => by
    have e : c l - ν l = (D.ϖ : x.K) ^ d * (c l * ((D.ϖ : x.K) ^ d)⁻¹ - ρ l) := by
      simp only [ν, hl, if_false]; field_simp
    have := hρ' l
    rw [if_neg hl, ← hr, ← zpow_natCast] at this
    rw [e, norm_mul, norm_zpow, zpow_add₀ hr0.ne']
    exact mul_le_mul_of_nonneg_left this (zpow_pos hr0 _).le
  set w : x.K := ((D.ϖ : x.K) ^ j)⁻¹ with hw
  have hwn : ‖w‖ = r ^ (-(j : ℤ)) := by rw [hw, norm_inv, norm_pow, _root_.zpow_neg, zpow_natCast]
  set q' : Fin n → x.K := fun l => if l.val = 0 then w else -(ν l) * w with hq'
  have hinv : firstRowMatrix₂ n (tq D n j ν) * firstRowMatrix₂ n q' = 1 := by
    refine Matrix.ext fun i s => ?_
    rw [firstRowMatrix_mul_apply]
    by_cases hi : i.val = 0
    · rw [if_pos hi, sum_split i0 rfl]
      have e2 : (∑ l : Fin n, if l.val = 0 then (0 : x.K) else tq D n j ν l * firstRowMatrix₂ n q' l s) =
          if s.val = 0 then 0 else ν s := by
        rw [Finset.sum_eq_single s]
        · by_cases hs : s.val = 0
          · simp [hs]
          · simp [hs, tq, firstRowMatrix₂]
        · intro l _ hls
          by_cases hl : l.val = 0
          · simp [hl]
          · simp [hl, firstRowMatrix₂, one_apply_ne hls]
        · simp
      rw [e2]
      have hi0 : i = i0 := Fin.ext hi
      by_cases hs : s.val = 0
      · have : s = i0 := Fin.ext hs
        subst this; rw [hi0]
        simp [tq, firstRowMatrix₂, q', hw, i0]
      · rw [if_neg hs, one_apply_ne (fun e => hs (by rw [← e]; exact hi))]
        simp only [tq, firstRowMatrix₂, q', of_apply, i0, if_true, if_neg hs]
        rw [hw]; field_simp; ring
    · rw [if_neg hi]; simp [firstRowMatrix₂, hi]
  have hdq : (firstRowMatrix₂ n q').det = w := by rw [det_firstRowMatrix i0 rfl]; simp [q', i0]
  have hdq0 : (firstRowMatrix₂ n q' * g.val).det ≠ 0 := by
    rw [det_mul, hdq]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hϖ0)) ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  set g' : x.G n := GeneralLinearGroup.mkOfDetNeZero (firstRowMatrix₂ n q' * g.val) hdq0
  have hrow : ∀ s, g'.val i0 s = w * ((if s.val = 0 then c i0 else 0) +
      ∑ l, (if l.val = 0 then 0 else (c l - ν l) * g.val l s)) := by
    intro s
    show (firstRowMatrix₂ n q' * g.val) i0 s = _
    rw [firstRowMatrix_mul_apply, if_pos rfl, sum_split i0 rfl, hcid s]
    have e3 : (∑ l, if l.val = 0 then (0 : x.K) else (c l - ν l) * g.val l s) =
        (∑ l, if l.val = 0 then (0 : x.K) else c l * g.val l s) -
          ∑ l, if l.val = 0 then (0 : x.K) else ν l * g.val l s := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => ?_; split_ifs <;> ring
    have e4 : (∑ l, if l.val = 0 then (0 : x.K) else q' l * g.val l s) =
        -w * ∑ l, if l.val = 0 then (0 : x.K) else ν l * g.val l s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · ring
      · simp only [q', hl, if_false]; ring
    rw [e3, e4]
    simp only [q', i0, if_true]
    ring
  refine ⟨ν, hνT, g', ⟨fun i s => ⟨fun hi hs => ?_, fun hi hs => ?_, fun hi => ?_⟩, ?_⟩, ?_⟩
  · have hi0 : i = i0 := Fin.ext hi
    subst hi0
    rw [hrow, if_pos hs, norm_mul, hwn]
    have hin : ‖c i0 + ∑ l, (if l.val = 0 then (0 : x.K) else (c l - ν l) * g.val l s)‖ ≤ r ^ (d - m + j) := by
      refine nonarchimedean_norm_add_le _ _ _ (by rw [hc0, hgd]) (nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun l => ?_)
      split_ifs with hl
      · simp; exact (zpow_pos hr0 _).le
      · rw [norm_mul]
        calc ‖c l - ν l‖ * ‖g.val l s‖ ≤ r ^ (d + j) * r ^ (m : ℤ) :=
              mul_le_mul (hcν l hl) (b2 l s hl (fun e => hl (by rw [e]; exact hs))) (norm_nonneg _)
                (zpow_pos hr0 _).le
          _ ≤ r ^ (d - m + j) := by rw [← zpow_add₀ hr0.ne']; exact mono _ _ (by omega)
    calc r ^ (-(j : ℤ)) * ‖c i0 + ∑ l, (if l.val = 0 then (0 : x.K) else (c l - ν l) * g.val l s)‖
        ≤ r ^ (-(j : ℤ)) * r ^ (d - m + j) := mul_le_mul_of_nonneg_left hin (zpow_pos hr0 _).le
      _ = r ^ (d - m) := by rw [← zpow_add₀ hr0.ne']; congr 1; ring
  · have hi0 : i = i0 := Fin.ext hi
    subst hi0
    rw [hrow, if_neg hs, zero_add, norm_mul, hwn]
    have hin : ‖∑ l, (if l.val = 0 then (0 : x.K) else (c l - ν l) * g.val l s)‖ ≤ r ^ (d + j) := by
      refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun l => ?_
      split_ifs with hl
      · simp; exact (zpow_pos hr0 _).le
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (b1 l s hl)).trans (hcν l hl)
    calc r ^ (-(j : ℤ)) * ‖∑ l, (if l.val = 0 then (0 : x.K) else (c l - ν l) * g.val l s)‖
        ≤ r ^ (-(j : ℤ)) * r ^ (d + j) := mul_le_mul_of_nonneg_left hin (zpow_pos hr0 _).le
      _ = r ^ d := by rw [← zpow_add₀ hr0.ne']; congr 1; ring
  · show ‖(firstRowMatrix₂ n q' * g.val) i s - (1 : Matrix (Fin n) (Fin n) x.K) i s‖ ≤ _
    rw [firstRowMatrix_mul_apply, if_neg hi]; exact (hgB i s).2.2 hi
  · show ‖(firstRowMatrix₂ n q' * g.val).det‖ = _
    rw [det_mul, hdq, norm_mul, hwn, hgd, ← zpow_add₀ hr0.ne']; congr 1; ring
  · ext : 1
    rw [Units.val_mul]
    show g.val = firstRowMatrix₂ n (tq D n j ν) * (firstRowMatrix₂ n q' * g.val)
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]


theorem sum_at {n : ℕ} (i : Fin n) (f : Fin n → x.K) : ∑ l, f l = f i + ∑ l, (if l = i then 0 else f l) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
  exact Finset.sum_congr rfl fun l hl => by rw [if_neg (Finset.mem_erase.1 hl).1]

theorem TT_mem (D : Ms x) {n : ℕ} (j : ℕ) (d : ℤ) {ν : Fin n → x.K} (hν : ν ∈ TT D n j d) (l : Fin n) :
    (l.val = 0 → ν l = 0) ∧ (l.val ≠ 0 → ∃ ρ ∈ LocalHarmonicAnalysis.Four.RR' x.v j, ν l = (D.ϖ : x.K) ^ d * ρ) := by
  have := Fintype.mem_piFinset.1 hν l
  refine ⟨fun hl => by simpa [hl] using this, fun hl => ?_⟩
  rw [if_neg hl, Finset.mem_image] at this
  obtain ⟨ρ, hρ, e⟩ := this
  exact ⟨ρ, hρ, e.symm⟩

theorem tG_inj_of_mem_TT (D : Ms x) {n : ℕ} (h2 : 2 ≤ n) (m : ℕ) (d : ℤ) (hm1 : 1 ≤ m) (j : ℕ) {ν ν' : Fin n → x.K}
    (hν : ν ∈ TT D n j d) (hν' : ν' ∈ TT D n j d) {g1 g2 : x.G n}
    (hg1 : g1 ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m))
    (hg2 : g2 ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m))
    (he : tG D (by omega) j ν * g1 = tG D (by omega) j ν' * g2) : ν = ν' := by
  obtain ⟨hr, hr0, hr1⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have h : 0 < n := by omega
  set i0 : Fin n := ⟨0, h⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := box_entry_bounds D m d hm1 hg1.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := box_entry_bounds D m d hm1 hg2.1
  have hent : ∀ i s, (tG D h j ν * g1).val i s = (tG D h j ν' * g2).val i s := fun i s => by rw [he]
  have hrows : ∀ l s : Fin n, l.val ≠ 0 → g1.val l s = g2.val l s := fun l s hl => by
    have := hent l s; rwa [tG_mul_val_apply, tG_mul_val_apply, if_neg hl, if_neg hl] at this
  set δ : Fin n → x.K := fun l => ν l - ν' l
  have hsum : ∀ s : Fin n, s.val ≠ 0 →
      ‖∑ l, (if l.val = 0 then (0 : x.K) else δ l * g1.val l s)‖ ≤ r ^ (d + j) := by
    intro s hs
    have e := hent i0 s
    rw [tG_mul_val_apply, tG_mul_val_apply, if_pos rfl, if_pos rfl] at e
    have e2 : (∑ l, (if l.val = 0 then (0 : x.K) else δ l * g1.val l s)) =
        (D.ϖ : x.K) ^ j * (g2.val i0 s - g1.val i0 s) := by
      have e3 : (∑ l, if l.val = 0 then (0 : x.K) else ν' l * g2.val l s) =
          ∑ l, if l.val = 0 then (0 : x.K) else ν' l * g1.val l s :=
        Finset.sum_congr rfl fun l _ => by split_ifs with hl; rfl; rw [hrows l s hl]
      rw [e3] at e
      have e4 : (∑ l, (if l.val = 0 then (0 : x.K) else δ l * g1.val l s)) =
          (∑ l, if l.val = 0 then (0 : x.K) else ν l * g1.val l s) -
            ∑ l, if l.val = 0 then (0 : x.K) else ν' l * g1.val l s := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => ?_; split_ifs <;> simp [δ]; ring
      rw [e4]; linear_combination e
    rw [e2, norm_mul, norm_pow, zpow_add₀ hr0.ne', zpow_natCast, mul_comm (r ^ d)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le _)
    have e5 : g2.val i0 s - g1.val i0 s = g2.val i0 s + (-g1.val i0 s) := by ring
    rw [e5]; exact nonarchimedean_norm_add_le _ _ _ (c5 _ _ rfl hs) (by rw [norm_neg]; exact a5 _ _ rfl hs)
  have hS : (Finset.univ.filter fun l : Fin n => l.val ≠ 0).Nonempty := ⟨⟨1, by omega⟩, by simp⟩
  obtain ⟨ls, hls, hmax⟩ := Finset.exists_max_image _ (fun l => ‖δ l‖) hS
  have hls0 : ls.val ≠ 0 := (Finset.mem_filter.1 hls).2
  have hδ : ∀ l : Fin n, l.val ≠ 0 → ‖δ l‖ ≤ r ^ (d + j) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨l0, hl0, hl0'⟩ := hcon
    have he0 : r ^ (d + j) < ‖δ ls‖ := hl0'.trans_le (hmax l0 (by simp [hl0]))
    have epos : 0 < ‖δ ls‖ := (zpow_pos hr0 _).trans he0
    have hsplit := sum_at ls (fun l => if l.val = 0 then (0 : x.K) else δ l * g1.val l ls)
    simp only [if_neg hls0] at hsplit
    have hrest : ‖∑ l, (if l = ls then (0 : x.K) else if l.val = 0 then 0 else δ l * g1.val l ls)‖ ≤
        ‖δ ls‖ * r ^ (m : ℤ) := by
      refine nonarchimedean_norm_sum_le _ _ (mul_nonneg (norm_nonneg _) (zpow_pos hr0 _).le) fun l => ?_
      split_ifs with h1 h3
      · simp; positivity
      · simp; positivity
      · rw [norm_mul]
        exact mul_le_mul (hmax l (by simp [h3])) (a2 l ls h3 h1) (norm_nonneg _) (norm_nonneg _)
    have hrm : r ^ (m : ℤ) < 1 := zpow_lt_one₀ hr0 hr1 (by omega)
    have hlt : ‖∑ l, (if l = ls then (0 : x.K) else if l.val = 0 then 0 else δ l * g1.val l ls)‖ <
        ‖δ ls * g1.val ls ls‖ := by
      rw [norm_mul, a3 ls hls0, mul_one]
      exact hrest.trans_lt (mul_lt_of_lt_one_right epos hrm)
    have := hsum ls hls0
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_mul,
      a3 ls hls0, mul_one] at this
    linarith
  funext l
  by_cases hl : l.val = 0
  · rw [(TT_mem D j d hν l).1 hl, (TT_mem D j d hν' l).1 hl]
  · obtain ⟨ρ, hρ, e1⟩ := (TT_mem D j d hν l).2 hl
    obtain ⟨ρ', hρ', e2⟩ := (TT_mem D j d hν' l).2 hl
    have hd := hδ l hl
    simp only [δ, e1, e2, ← mul_sub, norm_mul, norm_zpow] at hd
    rw [zpow_add₀ hr0.ne'] at hd
    have hd' : ‖ρ - ρ'‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ j := by
      rw [← hr, ← zpow_natCast]; exact le_of_mul_le_mul_left hd (zpow_pos hr0 _)
    rw [e1, e2, (LocalHarmonicAnalysis.Four.R_spec x.v j).2.2.1 ρ hρ ρ' hρ' hd']

theorem TT_card (D : Ms x) {n : ℕ} (h : 0 < n) (j : ℕ) (d : ℤ) :
    ((TT D n j d).card : ℝ) = SymplecticTransfer.qv x.v ^ (j * (n - 1)) := by
  rw [TT, Fintype.card_piFinset]
  have hinj : Function.Injective fun ρ : x.K => (D.ϖ : x.K) ^ d * ρ :=
    fun a b e => mul_left_cancel₀ (zpow_ne_zero _ (Units.ne_zero _)) e
  have e : ∀ l : Fin n, ((if l.val = 0 then ({0} : Finset x.K) else (LocalHarmonicAnalysis.Four.RR' x.v j).image
      fun ρ => (D.ϖ : x.K) ^ d * ρ).card : ℝ) = if l.val = 0 then 1 else SymplecticTransfer.qv x.v ^ j := by
    intro l
    split_ifs
    · simp
    · rw [Finset.card_image_of_injective _ hinj, (LocalHarmonicAnalysis.Four.R_spec x.v j).1]
  push_cast
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    ← pow_mul]
  congr 1
  have : (Finset.univ.filter fun l : Fin n => ¬ l.val = 0) = Finset.univ.erase ⟨0, h⟩ := by
    ext l; simp [Fin.ext_iff]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

end ArtinGaloisProofs.GodementJacquetBox
