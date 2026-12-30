import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Part01

noncomputable section

namespace PadicSections
namespace G
namespace DigitBoxFinalEstimate

open Finset Filter KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.OverwriteAveraging PadicSections.G.PrescribedArcLengths PadicSections.G.WordCopyCriterion PadicSections.G.ProportionAveraging

variable {K : Type} [Field K]

theorem et_eq (X : Src K) (l : ℕ) :
    ((((qq X : ℝ) ^ l) ^ X.t)⁻¹) / (((3 * qq X) ^ (l * (X.J - 1)) : ℕ) : ℝ) = et X l := by
  unfold et
  push_cast
  rw [div_eq_mul_inv, ← mul_inv]
  congr 1
  ring

theorem final_alg (Kq a : ℝ) (hK : 0 < Kq) (N : ℕ) : (Kq - a) ^ N / Kq ^ N = (1 - a / Kq) ^ N := by
  rw [← div_pow]; congr 1; field_simp

theorem disjoint_of_position (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (hpos : PositionsAdmissible X wep.length blk.length i.factorial ta) (j : Fin X.J) (o l N : ℕ)
    (hoB : o + N * l ≤ blk.length) (hRoff : PadicSections.G.CopyPositionConditions.RhoOff (K := K)) :
    ∀ y ∈ ReadPlaces X i.factorial ta o l N (Nat.factorial_pos i) j,
      y.val ∉ PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) := by
  intro y hy hP
  obtain ⟨⟨c, ⟨x, ⟨j', hj'⟩⟩⟩, _, rfl⟩ := mem_image.1 hy
  have hR := hRoff X wep.length blk.length i.factorial ta (Nat.factorial_pos i) hpos j o l N hoB c x j' hj'
  simp only [PrescribedPlaces, mem_filter] at hP
  obtain ⟨a, ha, hya⟩ := exists_arc_of_prescribedValue_isSome _ (Nat.factorial_pos i) _ _ hP.2
  rw [Nat.mod_eq_of_lt (Fin.is_lt _)] at hya
  simp only [arcsOf, List.mem_append, List.mem_map, List.mem_singleton, List.mem_finRange, true_and] at ha
  rcases ha with ⟨j'', rfl⟩ | rfl
  · simp only [List.length_map] at hya; exact hR.1 j'' hya
  · exact hR.2 hya

def P2 (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (R : Finset (Fin i.factorial)) : Finset ℕ :=
  PrescribedPlaces i.factorial (arcsOf X wep blk i.factorial ta) ∪ R.image Fin.val

def g2 (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (R : Finset (Fin i.factorial)) (σ : {a // a ∈ R} → ↥(backgroundLetters (qq X))) : ℕ → Fin 3 → ℕ :=
  gS i.factorial R σ (fun y => (pv i.factorial (arcsOf X wep blk i.factorial ta) y).getD 0)

theorem ev2j (p : ℕ) (X : Src K) (hS : SrcAx p X) (hq : 2 < qq X) (hI : Ind X) (hF : Four (K := K))
    (hOff : PadicSections.G.CopyPositionConditions.CopiesEndInBlock (K := K)) (hInj : PadicSections.G.CopyPositionConditions.RhoInj (K := K))
    (hRoff : PadicSections.G.CopyPositionConditions.RhoOff (K := K))
    (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 f2 : List (Fin 3 → ℕ))
    (j : Fin X.J) (hw : ∀ l ∈ wj j, ∀ idx, l idx < qq X)
    (hbgj : ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (prj j' l)) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ ta : ℕ, PositionsAdmissible X wep.length (blkOf X wj f1 f2 N).length i.factorial ta →
      frac (q := qq X) (i := i) (fun h => ¬ ∃ c < N,
        CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep (blkOf X wj f1 f2 N) i ta h) j c) ≤
        (1 - et X (wj j).length) ^ N + ε := by
  have hq1 : 1 ≤ qq X := by omega
  have hq2 : 2 ≤ qq X := by omega
  have hQ1 : 1 ≤ qq X ^ (wj j).length := Nat.one_le_pow _ _ hq1
  have hb : ∀ k : ReadPlaceIndex X (wj j).length j, prj k.2.1 ((wj j).get k.1) ∈ backgroundLetters (qq X) :=
    fun k => mem_backgroundLetters_of_inBackground _ _ (hbgj _ (List.get_mem _ _) _ k.2.2)
  have hWlt : ∀ r, WordDigitNumber X (wj j) r < qq X ^ (wj j).length := by
    intro r
    have heW : ∀ x, eW X (wj j) r x < qq X := by
      intro x; unfold eW; split_ifs
      · exact hw _ (List.get_mem _ _) _
      · omega
    have := DigitExtraction.sum_le (qq X) hq1 (eW X (wj j) r) heW (wj j).length
    unfold WordDigitNumber; omega
  have hev : ∀ S ∈ (univ : Finset (Finset (Fin N))), ∀ᶠ i in atTop, ∀ P : Finset ℕ,
      P.card ≤ X.J * wep.length + (blkOf X wj f1 f2 N).length + Fintype.card (Fin N × ReadPlaceIndex X (wj j).length j) →
      ∀ (g : ℕ → Fin 3 → ℕ) (p0 : ℕ), p0 + (wj j).length * N ≤ i.factorial →
      |frac (q := qq X) (i := i) (fun h => CoordinateDigitBlock X i P g p0 ((wj j).length * N) h ∈
          Phi (qq X ^ (wj j).length) N X.t (WordDigitNumber X (wj j)) S) -
        ((Phi (qq X ^ (wj j).length) N X.t (WordDigitNumber X (wj j)) S).card : ℝ) *
          (((qq X : ℝ) ^ ((wj j).length * N)) ^ X.t)⁻¹| ≤ ε := by
    intro S _
    have hΦ : ∀ bx ∈ Phi (qq X ^ (wj j).length) N X.t (WordDigitNumber X (wj j)) S, ∀ r,
        bx r < qq X ^ ((wj j).length * N) := by
      intro bx hbx r
      unfold Phi at hbx
      rw [mem_filter, Fintype.mem_piFinset] at hbx
      rw [pow_mul]; exact mem_range.1 (hbx.1 r)
    obtain ⟨i0, hi0⟩ := u_digit p X hS hq hI hF _ ((wj j).length * N) _ hΦ ε hε
    exact Filter.eventually_atTop.2 ⟨i0, hi0⟩
  rw [← Filter.eventually_all_finset] at hev
  obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨i0, fun i hi ta hpos => ?_⟩
  have hn0 := Nat.factorial_pos i
  have hoB := hOff X wj f1 f2 N j
  have hinj := rho_inj X wep.length (blkOf X wj f1 f2 N).length i.factorial ta (offOf X wj f1 N j)
    (wj j).length N hn0 hpos j hoB hInj
  have hdis := disjoint_of_position X wep (blkOf X wj f1 f2 N) i ta hpos j (offOf X wj f1 N j) (wj j).length N hoB hRoff
  rw [frac_avg (qq X) i hq1 (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j)]
  have hσ : ∀ σ : {a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} → ↥(backgroundLetters (qq X)),
      frac (q := qq X) (i := i) (fun h => ¬ ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta
        (dW X wep (blkOf X wj f1 f2 N) i ta
          (overwriteOn (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) h σ)) j c) ≤
      (∏ c : Fin N, (if tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c = copyLetters X (wj j) j hb
        then 1 - (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹ else 1)) + ε := by
    intro σ
    have hPR : ∀ k, (rho X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j k).val ∈
        P2 X wep (blkOf X wj f1 f2 N) i ta (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) :=
      fun k => mem_union_right _ (mem_image_of_mem _ (rho_mem _ _ _ _ _ _ _ _ k))
    have hg : ∀ k, g2 X wep (blkOf X wj f1 f2 N) i ta
        (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) σ
        (rho X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j k).val =
        (σ ⟨_, rho_mem _ _ _ _ _ _ _ _ k⟩).1 := by
      intro k
      unfold g2 gS
      rw [dif_pos ⟨(rho X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j k).2, rho_mem _ _ _ _ _ _ _ _ k⟩]
    have hcp := fun h c => copy_iff X hq wj j hw (offOf X wj f1 N) i ta N (blkOf X wj f1 f2 N).length
      (hpos.2.2.1 j) hoB hb σ _ _ hPR hg h c
    have heq : (fun h => ¬ ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta
        (dW X wep (blkOf X wj f1 f2 N) i ta
          (overwriteOn (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) h σ)) j c) =
        (fun h => CoordinateDigitBlock X i (P2 X wep (blkOf X wj f1 f2 N) i ta (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j))
          (g2 X wep (blkOf X wj f1 f2 N) i ta (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) σ)
          ((ta + (X.la j i.factorial).val) % i.factorial + offOf X wj f1 N j) ((wj j).length * N) h ∈
          Phi (qq X ^ (wj j).length) N X.t (WordDigitNumber X (wj j))
            (univ.filter (fun c => tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c =
              copyLetters X (wj j) j hb))) := by
      funext h
      apply propext
      rw [update_prescribed_eq X wep (blkOf X wj f1 f2 N) i ta _ hdis h σ]
      unfold Phi
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · intro H
        refine ⟨fun r => mem_range.2 ?_, fun c hc hall => H ⟨c, c.2, (hcp h c).2 ⟨(mem_filter.1 hc).2, hall⟩⟩⟩
        unfold CoordinateDigitBlock; rw [← pow_mul]; exact Nat.mod_lt _ (by positivity)
      · rintro ⟨_, H2⟩ ⟨c, hc, hcop⟩
        have := (hcp h ⟨c, hc⟩).1 hcop
        exact H2 ⟨c, hc⟩ (mem_filter.2 ⟨mem_univ _, this.1⟩) this.2
    rw [heq]
    have hcard : (P2 X wep (blkOf X wj f1 f2 N) i ta
        (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j)).card ≤
        X.J * wep.length + (blkOf X wj f1 f2 N).length + Fintype.card (Fin N × ReadPlaceIndex X (wj j).length j) := by
      unfold P2
      have h1 := card_prescribedPlaces_le i.factorial hn0 (arcsOf X wep (blkOf X wj f1 f2 N) i.factorial ta)
      rw [arcs_sum] at h1
      have h2 : ((ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j).image Fin.val).card ≤
          Fintype.card (Fin N × ReadPlaceIndex X (wj j).length j) := by
        refine card_image_le.trans ?_
        unfold ReadPlaces; exact card_image_le.trans (by rw [card_univ])
      exact (card_union_le _ _).trans (by omega)
    have hp0 : (ta + (X.la j i.factorial).val) % i.factorial + offOf X wj f1 N j + (wj j).length * N ≤ i.factorial := by
      have := hpos.2.2.1 j
      have := Nat.mul_comm (wj j).length N
      omega
    have key := hi0 i hi (univ.filter (fun c => tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c =
        copyLetters X (wj j) j hb)) (mem_univ _) _ hcard
      (g2 X wep (blkOf X wj f1 f2 N) i ta (ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j) σ) _ hp0
    have hpv := phi_val (qq X ^ (wj j).length) N X.t hQ1 (WordDigitNumber X (wj j)) hWlt
      (univ.filter (fun c => tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c =
        copyLetters X (wj j) j hb))
    have hc : (((qq X : ℝ) ^ ((wj j).length * N)) ^ X.t) = ((((qq X ^ (wj j).length : ℕ) : ℝ) ^ N) ^ X.t) := by
      push_cast; rw [pow_mul]
    rw [hc, hpv] at key
    simp only [mem_filter, mem_univ, true_and] at key
    linarith [(abs_le.1 key).2]
  have : Nonempty ↥(backgroundLetters (qq X)) := (PadicSections.G.DigitBoxMembership.backgroundLetters_nonempty (qq X) hq1).to_subtype
  have hK : (0 : ℝ) < Fintype.card ({a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} →
      ↥(backgroundLetters (qq X))) := by exact_mod_cast Fintype.card_pos
  have hS1 : ∑ σ : {a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} → ↥(backgroundLetters (qq X)),
      (∏ c : Fin N, (if tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c = copyLetters X (wj j) j hb
        then 1 - (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹ else 1)) =
      ((Fintype.card (ReadPlaceIndex X (wj j).length j → ↥(backgroundLetters (qq X))) : ℝ) - (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹) ^ N :=
    (tau_sum X _ _ _ _ _ _ j hinj (fun τ => ∏ c : Fin N, (if τ c = copyLetters X (wj j) j hb
        then 1 - (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹ else 1))).trans (prod_sum_ite N _ _)
  calc _ ≤ ((Fintype.card ({a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} →
        ↥(backgroundLetters (qq X))) : ℝ))⁻¹ * ∑ σ : {a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} → ↥(backgroundLetters (qq X)),
        ((∏ c : Fin N, (if tauOf X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j σ c = copyLetters X (wj j) j hb
        then 1 - (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹ else 1)) + ε) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hσ σ) (by positivity)
    _ = ((Fintype.card ({a // a ∈ ReadPlaces X i.factorial ta (offOf X wj f1 N j) (wj j).length N hn0 j} →
        ↥(backgroundLetters (qq X))) : ℝ))⁻¹ * ((Fintype.card (ReadPlaceIndex X (wj j).length j → ↥(backgroundLetters (qq X))) : ℝ) -
          (((qq X ^ (wj j).length : ℕ) : ℝ) ^ X.t)⁻¹) ^ N + ε := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hK.ne',
          one_mul, hS1]
    _ = (1 - et X (wj j).length) ^ N + ε := by
        rw [card_R X _ _ _ _ _ _ j hinj, Fintype.card_fun (α := Fin N), Fintype.card_fin, card_fun_Qt_backgroundLetters X (qq X) _ hq2 j,
          ← et_eq X (wj j).length]
        push_cast
        rw [inv_mul_eq_div, final_alg _ _ (by positivity) N]

end DigitBoxFinalEstimate
end G
end PadicSections
