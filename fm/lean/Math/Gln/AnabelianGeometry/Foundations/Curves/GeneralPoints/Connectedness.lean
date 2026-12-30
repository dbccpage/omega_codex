import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.DivisorDecomposition
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FunctionsOfEachOrder

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem cnn_of (hAv : PlaceDivisorSixthStatement) : Cnn := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC r Pr D₀ hD₀ hr hℓ0 hP0 hmove D hD hℓD
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have hstep : ∀ (E : C.Dv) (V : C.CurvePlace₂), C.ℓ (E + C.pnt V) ≤ C.ℓ E + 1 :=
    fun E V => PadicSections.K.riemann_roch_one_point_step Ω C.F hF E V
  have norms_le_uniformBound : ∀ E : C.Dv, 2 * (C.g : ℤ) - 1 ≤ E.deg → (C.ℓ E : ℤ) = E.deg + 1 - C.g :=
    fun E hE => PadicSections.G.RiemannRochFunctionOrders.riemannRoch_finrank_eq_of_le_deg hF C.g hg E hE
  have hdS : ∀ E : C.Dv, E.deg = E.sum fun _ n => n := by
    intro E; unfold B.HDiv.deg; simp [hdeg1]
  have hdadd : ∀ E E' : C.Dv, (E + E').deg = E.deg + E'.deg := fun E E' =>
    map_add (B.degHom Ω C.F) E E'
  have hdsub : ∀ E E' : C.Dv, (E - E').deg = E.deg - E'.deg := fun E E' =>
    map_sub (B.degHom Ω C.F) E E'
  have hdpnt : ∀ V : C.CurvePlace₂, (C.pnt V).deg = 1 := by
    intro V; rw [hdS]; simp [Cv.pnt]
  have hdns : ∀ (j : ℕ) (E : C.Dv), (j • E).deg = j * E.deg := by
    intro j E
    have := map_nsmul (B.degHom Ω C.F) j E
    rw [nsmul_eq_mul] at this
    exact this
  have hdmd : ∀ E : C.Dv, B.HDiv.deg (Finsupp.mapDomain r E) = B.HDiv.deg E := by
    intro E
    rw [hdS, hdS, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  have hmdpnt : ∀ V, C.IsRationalPointOver (k0 K k Ω) V → Finsupp.mapDomain r (C.pnt V) = C.pnt V := by
    intro V hV; simp [Cv.pnt, Finsupp.mapDomain_single, hr V hV]
  obtain ⟨Q0, -, hQ0, -⟩ := hAv p K k Ω hp hU C hC ∅ ∅
  obtain ⟨P, hPk⟩ : ∃ P, C.IsRationalPointOver (k0 K k Ω) P := ⟨Q0 0, (hQ0 0).1⟩
  have hdsum : ∀ (s : Finset ℕ) (f : ℕ → C.Dv), B.HDiv.deg (∑ i ∈ s, f i) = ∑ i ∈ s, B.HDiv.deg (f i) :=
    fun s f => map_sum (B.degHom Ω C.F) f s
  obtain ⟨m, a, b, hab⟩ := PadicSections.G.DivisorWalk.dec P (D - D₀)
  have hSm : D₀ + ∑ i ∈ Finset.range m, (C.pnt (a i) - C.pnt (b i)) = D := by
    have h0 : (D - D₀).sum (fun _ n => n) = 0 := by rw [← hdS, hdsub, hD, hD₀]; ring
    simp only [Cv.pnt]
    rw [hab, h0, zero_smul, sub_zero]; abel
  have hSd : ∀ i, (∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))).deg = 0 := by
    intro i
    rw [hdsum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hdsub, hdpnt, hdpnt]; ring
  obtain ⟨Q, -, hQ, hℓQ⟩ := hAv p K k Ω hp hU C hC
    ((Finset.range (C.g + 1)).image (fun j : ℕ => Finsupp.mapDomain r D₀ + j • C.pnt P) ∪
     (Finset.range (C.g + 1)).image (fun j : ℕ => Finsupp.mapDomain r D + j • C.pnt P) ∪
     (Finset.range (m + 1)).image (fun i : ℕ => Finsupp.mapDomain r
        (D₀ + ∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))) + C.g • C.pnt P)) ∅
  have hmdT : ∀ j, Finsupp.mapDomain r (∑ i ∈ Finset.range j, C.pnt (Q i)) =
      ∑ i ∈ Finset.range j, C.pnt (Q i) := by
    intro j; rw [Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun i _ => hmdpnt _ (hQ i).1
  have hdT : ∀ j : ℕ, B.HDiv.deg (∑ i ∈ Finset.range j, C.pnt (Q i)) = j := by
    intro j; rw [hdsum]; simp [hdpnt]
  have hup : ∀ (E : C.Dv) (j : ℕ), C.ℓ (E + j • C.pnt P) ≤ C.ℓ E + j := by
    intro E j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      have := hstep (E + j • C.pnt P) P
      omega
  have hform : ∀ (E : C.Dv) (j n : ℕ),
      Finsupp.mapDomain r (E + j • C.pnt P - ∑ i ∈ Finset.range n, C.pnt (Q i)) =
        Finsupp.mapDomain r E + j • C.pnt P - ∑ i ∈ Finset.range n, C.pnt (Q i) := by
    intro E j n
    have h := map_sub (Finsupp.mapDomain.addMonoidHom r) (E + j • C.pnt P)
      (∑ i ∈ Finset.range n, C.pnt (Q i))
    rw [map_add, map_nsmul] at h
    simp only [Finsupp.mapDomain.addMonoidHom_apply] at h
    rw [h, hmdpnt P hPk, hmdT]
  have hmv : ∀ (E : C.Dv) (V V' : C.CurvePlace₂), B.HDiv.deg E = (C.g : ℤ) - 1 →
      C.ℓ (Finsupp.mapDomain r E) = 0 → C.ℓ (Finsupp.mapDomain r (E + C.pnt V - C.pnt V')) = 0 →
      (Pr E ↔ Pr (E + C.pnt V - C.pnt V')) := by
    intro E V V' hE h1 h2
    have hZ : B.HDiv.deg (E + C.pnt V) = C.g := by rw [hdadd, hE, hdpnt]; ring
    have e : E + C.pnt V - C.pnt V = E := add_sub_cancel_right E _
    constructor
    · intro hp
      exact hmove (E + C.pnt V) V V' hZ (by rw [e]; exact h1) h2 (by rw [e]; exact hp)
    · intro hp
      have := hmove (E + C.pnt V) V' V hZ h2 (by rw [e]; exact h1) hp
      rwa [e] at this
  have side : ∀ E : C.Dv, B.HDiv.deg E = (C.g : ℤ) - 1 → C.ℓ (Finsupp.mapDomain r E) = 0 →
      (∀ j ≤ C.g, ∀ n : ℕ, C.ℓ (Finsupp.mapDomain r E + j • C.pnt P -
        ∑ i ∈ Finset.range n, C.pnt (Q i)) = C.ℓ (Finsupp.mapDomain r E + j • C.pnt P) - n) →
      (Pr E ↔ Pr (E + C.g • C.pnt P - ∑ i ∈ Finset.range C.g, C.pnt (Q i))) := by
    intro E hE h0 hmem
    have good : ∀ j ≤ C.g,
        C.ℓ (Finsupp.mapDomain r (E + j • C.pnt P - ∑ i ∈ Finset.range j, C.pnt (Q i))) = 0 := by
      intro j hj
      rw [hform, hmem j hj j]
      have := hup (Finsupp.mapDomain r E) j
      omega
    have hw := PadicSections.G.DivisorWalk.walk Pr
      (fun j : ℕ => E + j • C.pnt P - ∑ i ∈ Finset.range j, C.pnt (Q i)) C.g (by
        intro i hi
        have e : E + (i + 1) • C.pnt P - ∑ x ∈ Finset.range (i + 1), C.pnt (Q x) =
            (E + i • C.pnt P - ∑ x ∈ Finset.range i, C.pnt (Q x)) + C.pnt P - C.pnt (Q i) := by
          rw [Finset.sum_range_succ, succ_nsmul]; abel
        show Pr _ ↔ Pr (E + (i + 1) • C.pnt P - ∑ x ∈ Finset.range (i + 1), C.pnt (Q x))
        rw [e]
        refine hmv _ _ _ ?_ (good i hi.le) ?_
        · rw [hdsub, hdadd, hdns, hdpnt, hdT, hE]; ring
        · rw [← e]; exact good (i + 1) hi)
    simp only [zero_smul, Finset.range_zero, Finset.sum_empty, add_zero, sub_zero] at hw
    exact hw
  have s1 := side D₀ hD₀ hℓ0 (fun j hj n => hℓQ _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩))) n)
  have s3 := side D hD hℓD (fun j hj n => hℓQ _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩))) n)
  have goodm : ∀ i ≤ m, C.ℓ (Finsupp.mapDomain r
      ((D₀ + ∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))) + C.g • C.pnt P -
        ∑ x ∈ Finset.range C.g, C.pnt (Q x))) = 0 := by
    intro i hi
    rw [hform, hℓQ _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)) C.g]
    have hb := norms_le_uniformBound (Finsupp.mapDomain r (D₀ + ∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))) +
      C.g • C.pnt P) (by rw [hdadd, hdmd, hdadd, hSd, hD₀, hdns, hdpnt]; linarith)
    rw [hdadd, hdmd, hdadd, hSd, hD₀, hdns, hdpnt] at hb
    omega
  have hw := PadicSections.G.DivisorWalk.walk Pr
    (fun i : ℕ => (D₀ + ∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))) + C.g • C.pnt P -
        ∑ x ∈ Finset.range C.g, C.pnt (Q x)) m (by
      intro i hi
      have e : (D₀ + ∑ k ∈ Finset.range (i + 1), (C.pnt (a k) - C.pnt (b k))) + C.g • C.pnt P -
          ∑ x ∈ Finset.range C.g, C.pnt (Q x) =
          ((D₀ + ∑ k ∈ Finset.range i, (C.pnt (a k) - C.pnt (b k))) + C.g • C.pnt P -
            ∑ x ∈ Finset.range C.g, C.pnt (Q x)) + C.pnt (a i) - C.pnt (b i) := by
        rw [Finset.sum_range_succ]; abel
      show Pr _ ↔ Pr ((D₀ + ∑ k ∈ Finset.range (i + 1), (C.pnt (a k) - C.pnt (b k))) +
        C.g • C.pnt P - ∑ x ∈ Finset.range C.g, C.pnt (Q x))
      rw [e]
      refine hmv _ _ _ ?_ (goodm i hi.le) ?_
      · rw [hdsub, hdadd, hdadd, hSd, hD₀, hdns, hdpnt, hdT]; ring
      · rw [← e]; exact goodm (i + 1) hi)
  simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hw
  rw [hSm] at hw
  exact s3.2 (hw.1 (s1.1 hP0))

end PadicSections.G.ThetaVarieties
