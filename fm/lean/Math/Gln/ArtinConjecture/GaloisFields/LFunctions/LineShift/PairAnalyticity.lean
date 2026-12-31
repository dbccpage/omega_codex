import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.Rectangle
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

structure Fix (M : Set B.Form) (π : Fin m → B.Form) (S : Finset (Fin m)) (mt : Fin m → Option (Fin m)) (bb : Fr mt)
    (π0 : B.Form) (z0 : ℂ) : Prop where
  hAx : W.Ax c
  N : Num W c i
  hM : Choice W c i M
  hPM : IsReachedMatchingState W c i M π S mt
  hP : ∀ a, W.Pool c i (π a)
  hbM : π bb.1 ∈ M
  Z : PartnerZeroData W c i M (π bb.1) π0 z0

variable {bb : Fr mt} {π0 : B.Form} {z0 : ℂ}

lemma zero_eq_and_partner_eq_of_couple (F : Fix W c i M π S mt bb π0 z0) (ρ : B.Form) (z : ℂ) (h : Couple W c i ρ (π bb.1) z) :
    zc W c i ρ (π bb.1) = z0 ∧ ρ = π0 := by
  have hex : ∃ z, Couple W c i ρ (π bb.1) z := ⟨z, h⟩
  unfold zc; rw [dif_pos hex]
  have := F.Z.coupleUnique ρ _ hex.choose_spec
  exact ⟨this.2, this.1⟩

lemma re_xs_ext_of_notMem (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (x : Fr mt) (hx : x.1 ∉ S) : (xs W i S mt (ext bb t) x).re = W.ι i := by
  simp [xs, hx]

lemma im_xs_ext (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (x : Fr mt) : (xs W i S mt (ext bb t) x).im = ext bb t x := by
  simp [xs]

lemma e1 (F : Fix W c i M π S mt bb π0 z0) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (x : Fr mt)
    (hx : x ∈ CrossedPoleIndices W c i π bb t) :
    x ≠ bb ∧ x.1 ∉ S ∧ zc W c i (π x.1) (π bb.1) = z0 ∧
    (∀ o s, ListPairFactor W (π bb.1) o (kindPointMembers (kindOf W c i π mt x, xs W i S mt (ext bb t) x)) s =
      (PairNumerators W (π bb.1) o (π0, xs W i S mt (ext bb t) x) s * DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s) /
        (s - (xs W i S mt (ext bb t) x - z0))) ∧
    ∀ o s₀, InR W c i s₀ → AnalyticAt ℂ (fun s => PairNumerators W (π bb.1) o (π0, xs W i S mt (ext bb t) x) s *
      DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s) s₀ := by
  simp only [CrossedPoleIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨hnb, ⟨z, hz⟩, -⟩ := hx
  obtain ⟨hzc, hπx⟩ := zero_eq_and_partner_eq_of_couple W c i F _ z hz
  have hxb : x ≠ bb := by rintro rfl; exact hz.1 rfl
  have hk : kindOf W c i π mt x = .inl (π x.1) := by
    rcases kind_cases W c i F.hPM x with h | ⟨b', _, hb', _⟩
    · exact h.1
    · exact absurd hb' (hnb b')
  have hxS : x.1 ∉ S := notMem_indexSet_of_form_notMem W c i F.hPM x (by rw [hπx]; exact F.Z.notM)
  have hmp := mem_pos W c i F.hAx F.N F.hM F.hPM F.hP bb t ht x hxb
  rw [hk] at hmp
  have hq := hmp _ (List.mem_singleton_self _)
  refine ⟨hxb, hxS, hzc, ?_, ?_⟩
  · intro o s
    rw [hk, hπx]
    simp only [kindPointMembers, ListPairFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [Dv_eq_Qp_div_sub W _ π0 F.Z.cp.1 z0 F.Z.cp.2.2.2.1, mul_div_assoc]
  · intro o s₀ hs
    have hy : InR W c i (xs W i S mt (ext bb t) x) := hq.2
    obtain ⟨-, -, -, -, -, -, -, -, w1, w2⟩ := win W c i F.N s₀ _ hs hy
    exact (analyticAt_pairNumerators W c F.hAx _ (F.hP bb.1).1 o (π0, _) F.Z.cp.2.1.1 s₀ w1 w2).mul
      (ml3 W c i F.hAx F.N F.Z (F.hP bb.1) _ s₀ hs hy (re_xs_ext_of_notMem W i bb t x hxS))


lemma e2 (F : Fix W c i M π S mt bb π0 z0) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (x : Fr mt) (hxb : x ≠ bb)
    (hx : x ∉ CrossedPoleIndices W c i π bb t) (o : Bool) (s₀ : ℂ) (hs : InR W c i s₀) :
    AnalyticAt ℂ (ListPairFactor W (π bb.1) o (kindPointMembers (kindOf W c i π mt x, xs W i S mt (ext bb t) x))) s₀ := by
  have hmp := mem_pos W c i F.hAx F.N F.hM F.hPM F.hP bb t ht x hxb
  have hβ := F.hP bb.1
  have hne0 : π bb.1 ≠ π0 := fun h => F.Z.cp.1 h.symm
  rcases kind_cases W c i F.hPM x with ⟨hk, hnb⟩ | ⟨b', z, hb', hc, hb'M, hk⟩
  · rw [hk] at hmp ⊢
    have hq := hmp _ (List.mem_singleton_self _)
    have hy : InR W c i (xs W i S mt (ext bb t) x) := hq.2
    obtain ⟨-, -, -, -, -, -, -, -, w1, w2⟩ := win W c i F.N s₀ _ hs hy
    have hN := analyticAt_pairNumerators W c F.hAx _ hβ.1 o (π x.1, xs W i S mt (ext bb t) x) (F.hP x.1).1 s₀ w1 w2
    have hPl : ListPairFactor W (π bb.1) o (kindPointMembers (.inl (π x.1), xs W i S mt (ext bb t) x)) =
        fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
          PairDenominators W (π bb.1) (π x.1) (xs W i S mt (ext bb t) x) s := by
      funext s; simp [ListPairFactor, kindPointMembers]
    rw [hPl]
    by_cases h0 : π x.1 = π0
    · have hxS : x.1 ∉ S := notMem_indexSet_of_form_notMem W c i F.hPM x (by rw [h0]; exact F.Z.notM)
      have hcp : Couple W c i (π x.1) (π bb.1) z0 := by rw [h0]; exact F.Z.cp
      have hzc := (zero_eq_and_partner_eq_of_couple W c i F _ z0 hcp).1
      have hfar : ¬ |ArtinGalois.ContourResidueClaims.ext bb t x - (zc W c i (π x.1) (π bb.1)).im| ≤ 3 * W.H c i := by
        intro h; apply hx
        simp only [CrossedPoleIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hnb, ⟨z0, hcp⟩, h⟩
      rw [hzc] at hfar
      have hq0 : s₀ - (xs W i S mt (ext bb t) x - z0) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.zero_im, im_xs_ext] at this
        apply hfar
        have e : ArtinGalois.ContourResidueClaims.ext bb t x - z0.im = s₀.im := by linarith
        rw [e]; exact hs.2.2
      have e : (fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
          PairDenominators W (π bb.1) (π x.1) (xs W i S mt (ext bb t) x) s) =
          fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
          (DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s / (s - (xs W i S mt (ext bb t) x - z0))) := by
        funext s; rw [h0, Dv_eq_Qp_div_sub W _ π0 F.Z.cp.1 z0 F.Z.cp.2.2.2.1]
      rw [e]
      exact hN.mul ((ml3 W c i F.hAx F.N F.Z hβ _ s₀ hs hy (re_xs_ext_of_notMem W i bb t x hxS)).div
        (analyticAt_id.sub analyticAt_const) hq0)
    · by_cases h1 : π x.1 = π bb.1
      · have e : (fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
            PairDenominators W (π bb.1) (π x.1) (xs W i S mt (ext bb t) x) s) =
            fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
            ((s - xs W i S mt (ext bb t) x) ^ 2 * SameFormDenominatorRegularPart W (π bb.1) (xs W i S mt (ext bb t) x) s) := by
          funext s; rw [h1, Dv_self_eq_sq_mul_Qz]
        rw [e]
        exact hN.mul (((analyticAt_id.sub analyticAt_const).pow 2).mul (ml2 W c i F.hAx F.N F.Z hβ _ s₀ hs hy))
      · exact hN.mul (ml1 W c i F.hAx F.N F.Z hβ _ (F.hP x.1) h0 _ s₀ hs hy)
  · rw [hk] at hmp ⊢
    have hq1 := hmp (π x.1, xs W i S mt (ext bb t) x) (by simp [kindPointMembers])
    have hq2 := hmp (π b', xs W i S mt (ext bb t) x - z) (by simp [kindPointMembers])
    have hy1 : InR W c i (xs W i S mt (ext bb t) x) := hq1.2
    have hy2 : InR W c i (xs W i S mt (ext bb t) x - z) := hq2.2
    obtain ⟨-, -, -, -, -, -, -, -, w1, w2⟩ := win W c i F.N s₀ _ hs hy1
    obtain ⟨-, -, -, -, -, -, -, -, w3, w4⟩ := win W c i F.N s₀ _ hs hy2
    have hN1 := analyticAt_pairNumerators W c F.hAx _ hβ.1 o (π x.1, xs W i S mt (ext bb t) x) (F.hP x.1).1 s₀ w1 w2
    have hN2 := analyticAt_pairNumerators W c F.hAx _ hβ.1 o (π b', xs W i S mt (ext bb t) x - z) (F.hP b').1 s₀ w3 w4
    have hPl : ListPairFactor W (π bb.1) o (kindPointMembers (.inr (π x.1, π b', z), xs W i S mt (ext bb t) x)) =
        fun s => (PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
          PairDenominators W (π bb.1) (π x.1) (xs W i S mt (ext bb t) x) s) *
          (PairNumerators W (π bb.1) o (π b', xs W i S mt (ext bb t) x - z) s *
          PairDenominators W (π bb.1) (π b') (xs W i S mt (ext bb t) x - z) s) := by
      funext s; simp [ListPairFactor, kindPointMembers]
    rw [hPl]
    have hxM : π x.1 ∉ M := fun h => ((F.hM.1 _ _ z hc).1 h) hb'M
    by_cases h0 : π x.1 = π0
    · have hcp : Couple W c i π0 (π b') z := by rw [← h0]; exact hc
      obtain ⟨e1, e2⟩ := F.Z.cpr _ _ hcp
      have hxS : x.1 ∉ S := notMem_indexSet_of_form_notMem W c i F.hPM x hxM
      have e : (fun s => (PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
          PairDenominators W (π bb.1) (π x.1) (xs W i S mt (ext bb t) x) s) *
          (PairNumerators W (π bb.1) o (π b', xs W i S mt (ext bb t) x - z) s *
          PairDenominators W (π bb.1) (π b') (xs W i S mt (ext bb t) x - z) s)) =
          fun s => PairNumerators W (π bb.1) o (π x.1, xs W i S mt (ext bb t) x) s *
            DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s *
            PairNumerators W (π bb.1) o (π b', xs W i S mt (ext bb t) x - z) s *
            SameFormDenominatorRegularPart W (π bb.1) (xs W i S mt (ext bb t) x - z0) s * (s - (xs W i S mt (ext bb t) x - z0)) := by
        funext s
        rw [h0, e1, e2, Dv_eq_Qp_div_sub W _ π0 F.Z.cp.1 z0 F.Z.cp.2.2.2.1, Dv_self_eq_sq_mul_Qz]
        by_cases hs0 : s - (xs W i S mt (ext bb t) x - z0) = 0
        · rw [hs0]; simp
        · field_simp
      rw [e]
      have hy2' : InR W c i (xs W i S mt (ext bb t) x - z0) := by rw [← e2]; exact hy2
      exact (((hN1.mul (ml3 W c i F.hAx F.N F.Z hβ _ s₀ hs hy1 (re_xs_ext_of_notMem W i bb t x hxS))).mul hN2).mul
        (ml2 W c i F.hAx F.N F.Z hβ _ s₀ hs hy2')).mul (analyticAt_id.sub analyticAt_const)
    · have h2 : π b' ≠ π0 := fun h => F.Z.notM (h ▸ hb'M)
      exact (hN1.mul (ml1 W c i F.hAx F.N F.Z hβ _ (F.hP x.1) h0 _ s₀ hs hy1)).mul
        (hN2.mul (ml1 W c i F.hAx F.N F.Z hβ _ (F.hP b') h2 _ s₀ hs hy2))

end ArtinGaloisProofs.ContourShiftStep
