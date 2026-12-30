import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.LargeParameter
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma couple_re (hAx : W.Ax c) {ρ ρ' : B.Form} {z : ℂ} (h : Couple W c i ρ ρ' z) : z.re ≤ 0 := by
  by_contra hp; push Not at hp
  have e := hAx.a4.eq ρ ρ' h.2.1.1 h.2.2.1.1 z hp
  have : W.DL ρ ρ' z = W.DD ρ ρ' z := by simp [TowerWithFamilies.DL, h.1]
  rw [this, h.2.2.2.1] at e
  unfold Places.D at e; exact Complex.exp_ne_zero _ e.symm

variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

lemma kind_cases (hPM : IsReachedMatchingState W c i M π S mt) (x : Fr mt) :
    (kindOf W c i π mt x = .inl (π x.1) ∧ ∀ b', mt b' ≠ some x.1) ∨
    ∃ b' z, mt b' = some x.1 ∧ Couple W c i (π x.1) (π b') z ∧ π b' ∈ M ∧
      kindOf W c i π mt x = .inr (π x.1, π b', z) := by
  unfold kindOf
  split_ifs with h
  · right
    exact ⟨h.choose.1, h.choose.2, h.choose_spec.1, h.choose_spec.2, (hPM.1.1 _ _ h.choose_spec.1).1, rfl⟩
  · left
    refine ⟨rfl, fun b' hb' => h ?_⟩
    obtain ⟨_, z, hz⟩ := hPM.1.1 _ _ hb'
    exact ⟨(b', z), hb', hz⟩

lemma kindOf_eq_inl_of_mem (hM : Choice W c i M) (hPM : IsReachedMatchingState W c i M π S mt) (bb : Fr mt) (hbb : π bb.1 ∈ M) :
    kindOf W c i π mt bb = .inl (π bb.1) := by
  rcases kind_cases W c i hPM bb with h | ⟨b', z, _, hc, hb'M, _⟩
  · exact h.1
  · exact absurd hb'M ((hM.1 _ _ z hc).1 hbb)

lemma notMem_indexSet_of_form_notMem (hPM : IsReachedMatchingState W c i M π S mt) (x : Fr mt) (h : π x.1 ∉ M) : x.1 ∉ S :=
  fun hx => h (hPM.2.1 _ hx)

lemma mem_pos (hAx : W.Ax c) (N : Num W c i) (hM : Choice W c i M) (hPM : IsReachedMatchingState W c i M π S mt)
    (hP : ∀ a, W.Pool c i (π a)) (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (x : Fr mt) (hx : x ≠ bb) :
    ∀ q ∈ kindPointMembers (kindOf W c i π mt x, xs W i S mt (ext bb t) x),
      W.Pool c i q.1 ∧ W.ι i ≤ q.2.re ∧ q.2.re ≤ W.ι i + dl W i ∧ |q.2.im| ≤ 3 * W.H c i := by
  have htx : t ⟨x, hx⟩ ∈ rng W c i (kindOf W c i π mt x) := ht ⟨x, hx⟩ (Set.mem_univ _)
  have he : ArtinGalois.ContourResidueClaims.ext bb t x = t ⟨x, hx⟩ := by simp [ArtinGalois.ContourResidueClaims.ext, hx]
  have hre : (xs W i S mt (ext bb t) x).re = W.ι i + (if x.1 ∈ S then dl W i else 0) := by simp [xs]
  have him : (xs W i S mt (ext bb t) x).im = t ⟨x, hx⟩ := by simp [xs, he]
  have hd := N.dpos.le
  rcases kind_cases W c i hPM x with ⟨hk, _⟩ | ⟨b', z, hb', hc, hb'M, hk⟩
  · rw [hk] at htx ⊢
    intro q hq
    simp only [kindPointMembers, List.mem_singleton] at hq
    subst hq
    refine ⟨hP _, ?_, ?_, ?_⟩
    · rw [hre]; split_ifs <;> linarith
    · rw [hre]; split_ifs <;> linarith
    · rw [him, abs_le]; simp only [rng, Set.mem_Icc] at htx; constructor <;> linarith [htx.1, htx.2]
  · rw [hk] at htx ⊢
    simp only [rng, Set.mem_ofPred_eq] at htx
    have hxS : x.1 ∉ S := notMem_indexSet_of_form_notMem W c i hPM x (by
      intro h; exact ((hM.1 _ _ z hc).1 h) hb'M)
    have hre' : (xs W i S mt (ext bb t) x).re = W.ι i := by rw [hre]; simp [hxS]
    have hz0 := couple_re W c i hAx hc
    have hz5 := hc.2.2.2.2.1
    intro q hq
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨hc.2.1, by simp only [hre']; rfl, by simp only [hre']; linarith, ?_⟩
      simp only [him]; exact htx.1
    · refine ⟨hc.2.2.1, ?_, ?_, ?_⟩
      · simp only [Complex.sub_re, hre']; linarith
      · simp only [Complex.sub_re, hre']; linarith [N.d5]
      · simp only [Complex.sub_im, him]; exact htx.2


def InR (s : ℂ) : Prop := W.ι i ≤ s.re ∧ s.re ≤ W.ι i + dl W i ∧ |s.im| ≤ 3 * W.H c i

lemma win (N : Num W c i) (s y : ℂ) (hs : InR W c i s) (hy : InR W c i y) :
    -W.𝓛 i ^ (-2 : ℝ) ≤ (s - y).re ∧ |(s - y).im| ≤ 7 * W.H c i ∧ s - y + 1 ≠ 0 ∧
    -W.𝓛 i ^ (-2 : ℝ) ≤ (y - s).re ∧ |(y - s).im| ≤ 7 * W.H c i ∧ y - s + 1 ≠ 0 ∧
    -c.ϑ ≤ (s - y).re ∧ -c.ϑ ≤ (y - s).re ∧ 0 < (y + s).re ∧ (y + s).re ≤ c.ϑ := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨y1, y2, y3⟩ := hy
  have H1 := N.H1; have d2 := N.d2; have di := N.d2i; have th := N.iotaAuxiliary; have io := N.io; have dh := N.dhalf
  have hd := N.dpos
  have a1 := abs_le.1 s3; have a2 := abs_le.1 y3
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re]
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_le]; constructor <;> linarith
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · rw [abs_le]; constructor <;> linarith
  · intro h; have := congrArg Complex.re h; simp at this; linarith

lemma analyticAt_pairNumerators (hAx : W.Ax c) (β : B.Form) (hβ : B.rank β ≤ c.R) (o : Bool) (q : Ptc B) (hq : B.rank q.1 ≤ c.R)
    (s₀ : ℂ) (h1 : 0 < (q.2 + s₀).re) (h2 : (q.2 + s₀).re ≤ c.ϑ) : AnalyticAt ℂ (PairNumerators W β o q) s₀ := by
  have hs : ∀ π, B.rank (B.star π) = B.rank π := fun π => (hAx.a4.star π).2.1
  have an : ∀ α β' : B.Form, B.rank α ≤ c.R → B.rank β' ≤ c.R → ∀ w : ℂ, -c.ϑ ≤ w.re → AnalyticAt ℂ (W.DD α β') w :=
    fun α β' ha hb w hw => hAx.a4.hol α β' ha hb w hw
  have r1 : -c.ϑ ≤ (-q.2 - s₀).re := by simp only [Complex.sub_re, Complex.neg_re, Complex.add_re] at h2 ⊢; linarith
  have r2 : -c.ϑ ≤ (-s₀ - q.2).re := by simp only [Complex.sub_re, Complex.neg_re, Complex.add_re] at h2 ⊢; linarith
  have r3 : -c.ϑ ≤ (q.2 + s₀).re := by linarith [show (0 : ℝ) ≤ c.ϑ by unfold Consts.ϑ; positivity]
  have r4 : -c.ϑ ≤ (s₀ + q.2).re := by rw [add_comm]; exact r3
  have n1 : -q.2 - s₀ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp only [Complex.sub_re, Complex.neg_re, Complex.zero_re,
      Complex.add_re] at this h1; linarith
  have n2 : -s₀ - q.2 ≠ 0 := by rw [show -s₀ - q.2 = -q.2 - s₀ by ring]; exact n1
  have n3 : q.2 + s₀ ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have n4 : s₀ + q.2 ≠ 0 := by rw [add_comm]; exact n3
  cases o
  · have e : PairNumerators W β false q = fun s => W.DL (B.star β) q.1 (-s - q.2) * W.DL β (B.star q.1) (s + q.2) := by
      funext s; simp [PairNumerators]
    rw [e]
    exact (analyticAt_comp_affine (f := W.DL (B.star β) q.1) (fun s => -s - q.2) (-1) (-q.2) s₀ (fun s => by ring)
      (analyticAt_DL W _ _ _ (an _ _ (by rw [hs]; exact hβ) hq _ r2) n2)).mul
      (analyticAt_comp_affine (f := W.DL β (B.star q.1)) (fun s => s + q.2) 1 q.2 s₀ (fun s => by ring)
      (analyticAt_DL W _ _ _ (an _ _ hβ (by rw [hs]; exact hq) _ r4) n4))
  · have e : PairNumerators W β true q = fun s => W.DL (B.star q.1) β (-q.2 - s) * W.DL q.1 (B.star β) (q.2 + s) := by
      funext s; simp [PairNumerators]
    rw [e]
    exact (analyticAt_comp_affine (f := W.DL (B.star q.1) β) (fun s => -q.2 - s) (-1) (-q.2) s₀ (fun s => by ring)
      (analyticAt_DL W _ _ _ (an _ _ (by rw [hs]; exact hq) hβ _ r1) n1)).mul
      (analyticAt_comp_affine (f := W.DL q.1 (B.star β)) (fun s => q.2 + s) 1 q.2 s₀ (fun s => by ring)
      (analyticAt_DL W _ _ _ (an _ _ hq (by rw [hs]; exact hβ) _ r3) n3))

variable {β π0 : B.Form} {z0 : ℂ}

lemma ml1 (hAx : W.Ax c) (N : Num W c i) (Z : PartnerZeroData W c i M β π0 z0) (hβ : W.Pool c i β) (ρ : B.Form)
    (hρ : W.Pool c i ρ) (h0 : ρ ≠ π0) (y s₀ : ℂ) (hs : InR W c i s₀) (hy : InR W c i y) :
    AnalyticAt ℂ (PairDenominators W β ρ y) s₀ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -⟩ := win W c i N s₀ y hs hy
  exact analyticAt_Dv W β ρ y s₀ (hAx.a4.hol _ _ hβ.1 hρ.1 _ a7) (hAx.a4.hol _ _ hρ.1 hβ.1 _ a8)
    (fun h => h0 (Z.z1 ρ _ hρ a1 a2 h).1) (fun h => h0 (Z.z2 ρ _ hρ a4 a5 h).1) a3 a6

lemma ml2 (hAx : W.Ax c) (N : Num W c i) (Z : PartnerZeroData W c i M β π0 z0) (hβ : W.Pool c i β)
    (y s₀ : ℂ) (hs : InR W c i s₀) (hy : InR W c i y) : AnalyticAt ℂ (SameFormDenominatorRegularPart W β y) s₀ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -⟩ := win W c i N s₀ y hs hy
  have hne : β ≠ π0 := fun h => Z.cp.1 h.symm
  exact analyticAt_Qz W β y s₀ (hAx.a4.hol _ _ hβ.1 hβ.1 _ a7) (hAx.a4.hol _ _ hβ.1 hβ.1 _ a8)
    (fun h => hne (Z.z1 β _ hβ a1 a2 h).1) (fun h => hne (Z.z1 β _ hβ a4 a5 h).1) a3 a6

lemma ml3 (hAx : W.Ax c) (N : Num W c i) (Z : PartnerZeroData W c i M β π0 z0) (hβ : W.Pool c i β)
    (y s₀ : ℂ) (hs : InR W c i s₀) (hy : InR W c i y) (hyr : y.re = W.ι i) :
    AnalyticAt ℂ (DenominatorRegularPartAtZero W β π0 z0 y) s₀ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -⟩ := win W c i N s₀ y hs hy
  have hπ0 : W.Pool c i π0 := Z.cp.2.1
  have hth : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hU : IsOpen {w : ℂ | -c.ϑ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (W.DD π0 β) {w : ℂ | -c.ϑ < w.re} :=
    fun w hw => hAx.a4.hol _ _ hπ0.1 hβ.1 w (show -c.ϑ ≤ w.re from le_of_lt hw)
  have hz0 : z0 ∈ {w : ℂ | -c.ϑ < w.re} := by
    show -c.ϑ < z0.re
    have := Z.cp.2.2.2.2.1
    linarith [N.d5, N.d2, N.l2i, N.iotaAuxiliary, N.io]
  have hw : y - s₀ ∈ {w : ℂ | -c.ϑ < w.re} := by
    show -c.ϑ < (y - s₀).re
    simp only [Complex.sub_re]; linarith [hs.2.1, N.d2i, N.iotaAuxiliary, N.io, hy.1]
  refine analyticAt_Qp W β π0 z0 y s₀ _ hU hA hz0 Z.cp.2.2.2.1 hw ?_ (hAx.a4.hol _ _ hβ.1 hπ0.1 _ a7) ?_ a3
  · by_cases h : W.DD π0 β (y - s₀) = 0
    · exact Or.inl ⟨(Z.z2 π0 _ hπ0 a4 a5 h).2, Z.dz⟩
    · exact Or.inr h
  · intro h
    have e := (Z.z1 π0 _ hπ0 a1 a2 h).2
    have := congrArg Complex.re e
    simp only [Complex.sub_re, Complex.conj_re] at this
    linarith [hs.1, Z.reneg]

end ArtinGaloisProofs.ContourShiftStep
