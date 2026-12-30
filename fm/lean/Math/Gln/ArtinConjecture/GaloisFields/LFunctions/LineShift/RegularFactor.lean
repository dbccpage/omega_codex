import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.RankBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
variable {M : Set B.Form} {m : ℕ} (π : Fin m → B.Form) {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

def C1 (bb : Fr mt) (X : Fr mt → ℂ) : ℂ :=
  ∏ a ∈ Finset.univ.erase bb, ∏ b ∈ Finset.univ.erase bb,
    if a < b then pfG W 0 (kindOf W c i π mt a, X a) (kindOf W c i π mt b, X b) else 1
def C2 (bb : Fr mt) (X : Fr mt → ℂ) : ℂ := ∏ a ∈ Finset.univ.erase bb, wt W c i (kindOf W c i π mt a, X a)
def L0 (bb : Fr mt) (X : Fr mt → ℂ) : List (Ptc B) :=
  (((Finset.univ.erase bb).sort).map fun a => (kindOf W c i π mt a, X a)).flatMap kindPointMembers
def MovedPairFactor (bb : Fr mt) (X : Fr mt → ℂ) (x : Fr mt) (s : ℂ) : ℂ :=
  ListPairFactor W (π bb.1) (decide (x < bb)) (kindPointMembers (kindOf W c i π mt x, X x)) s

lemma g_eq (Φ : List (Ptc B) → ℂ) (b : ℝ) (hPhi : IsSymmetricBoundedOnStrip W c i Φ b) (bb : Fr mt)
    (hk : kindOf W c i π mt bb = .inl (π bb.1)) (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) :
    gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t s =
      C1 W c i π bb (xs W i S mt (ext bb t)) * (∏ x ∈ Finset.univ.erase bb, MovedPairFactor W c i π bb (xs W i S mt (ext bb t)) x s) *
        (wt W c i (.inl (π bb.1), s) * C2 W c i π bb (xs W i S mt (ext bb t))) *
        Φ ((π bb.1, s) :: L0 W c i π bb (xs W i S mt (ext bb t))) := by
  unfold gs MatchingStateIntegrand
  set X := xs W i S mt (ext bb t) with hX
  have hx' : ∀ a, a ≠ bb → Function.update X bb s a = X a := fun a h => Function.update_of_ne h _ _
  have hxb : Function.update X bb s bb = s := Function.update_self _ _ _
  rw [prod_pairs_split bb]
  have eA : (∏ a ∈ Finset.univ.erase bb, ∏ b ∈ Finset.univ.erase bb,
      if a < b then pfG W 0 (kindOf W c i π mt a, Function.update X bb s a)
        (kindOf W c i π mt b, Function.update X bb s b) else 1) = C1 W c i π bb X := by
    unfold C1
    apply Finset.prod_congr rfl; intro a ha
    apply Finset.prod_congr rfl; intro b hb
    rw [hx' a (Finset.ne_of_mem_erase ha), hx' b (Finset.ne_of_mem_erase hb)]
  have eB : (∏ x ∈ Finset.univ.erase bb, if x < bb then
      pfG W 0 (kindOf W c i π mt x, Function.update X bb s x) (kindOf W c i π mt bb, Function.update X bb s bb)
      else pfG W 0 (kindOf W c i π mt bb, Function.update X bb s bb) (kindOf W c i π mt x, Function.update X bb s x)) =
      ∏ x ∈ Finset.univ.erase bb, MovedPairFactor W c i π bb X x s := by
    apply Finset.prod_congr rfl; intro x hx
    rw [hx' x (Finset.ne_of_mem_erase hx), hxb, hk]
    unfold MovedPairFactor
    by_cases h : x < bb
    · simp only [h, if_true, decide_true]; exact generalPairFactor_inl_right_eq W _ _ s
    · simp only [h, if_false, decide_false]; exact generalPairFactor_inl_left_eq W _ _ s
  have eC : (∏ a, wt W c i (kindOf W c i π mt a, Function.update X bb s a)) =
      wt W c i (.inl (π bb.1), s) * C2 W c i π bb X := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bb), hxb, hk]
    congr 1
    unfold C2
    apply Finset.prod_congr rfl; intro a ha
    rw [hx' a (Finset.ne_of_mem_erase ha)]
  have eD : Φ (((Finset.univ.sort).map fun a => (kindOf W c i π mt a, Function.update X bb s a)).flatMap kindPointMembers) =
      Φ ((π bb.1, s) :: L0 W c i π bb X) := by
    apply hPhi.1
    have := sort_perm bb (fun a => (kindOf W c i π mt a, Function.update X bb s a)) (fun a => (kindOf W c i π mt a, X a))
      (fun a h => by simp only [hx' a h])
    simp only [hxb, hk, kindPointMembers] at this
    exact this
  rw [eA, eB, eC]; exact congrArg _ eD

variable {π0 : B.Form} {z0 : ℂ} {bb : Fr mt}

lemma analyticAt_weight_inl (hAx : W.Ax c) (N : Num W c i) (hχ : Differentiable ℂ (W.χ c i)) (β : B.Form) (hβ : B.rank β ≤ c.R)
    (s₀ : ℂ) (hs : InR W c i s₀) : AnalyticAt ℂ (fun s => wt W c i (.inl β, s)) s₀ := by
  have h1 : 0 < s₀.re := lt_of_lt_of_le N.io hs.1
  have h2 : s₀.re ≤ 2 * c.y := by
    unfold Consts.y; have := hs.2.1; have := N.d2i; have := N.iotaAuxiliary; have := N.io; linarith
  exact (hAx.a5.ωhol i β hβ s₀ ⟨h1, h2⟩).mul (hχ.analyticAt s₀)

lemma L0_strip (F : Fix W c i M π S mt bb π0 z0) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) :
    Strip W c i (L0 W c i π bb (xs W i S mt (ext bb t))) := by
  intro ξ hξ
  simp only [L0, List.mem_flatMap, List.mem_map, Finset.mem_sort] at hξ
  obtain ⟨g, ⟨a, ha, rfl⟩, hg⟩ := hξ
  have h := mem_pos W c i F.hAx F.N F.hM F.hPM F.hP bb t ht a (Finset.ne_of_mem_erase ha) ξ hg
  refine ⟨h.1, ?_, ?_⟩
  · linarith [h.2.1, F.N.io]
  · linarith [h.2.2.1, F.N.d2i, F.N.dpos]

lemma L0_rank (F : Fix W c i M π S mt bb π0 z0) (hR : ∑ a, B.rank (π a) ≤ c.R) (X : Fr mt → ℂ) :
    B.rank (π bb.1) + rkL (L0 W c i π bb X) ≤ c.R := by
  have hk := kindOf_eq_inl_of_mem W c i F.hM F.hPM bb F.hbM
  have e : rkL (L0 W c i π bb X) = ∑ a ∈ Finset.univ.erase bb, kindRank (kindOf W c i π mt a) := by
    unfold L0
    rw [listRank_flatMap_members_eq_sum, List.map_map, ← Finset.sort_toFinset (Finset.univ.erase bb) (fun a b => a ≤ b),
      List.sum_toFinset _ (Finset.sort_nodup _ _)]
    rw [Finset.sort_toFinset]
    rfl
  have e2 : B.rank (π bb.1) = kindRank (kindOf W c i π mt bb) := by rw [hk]; rfl
  rw [e, e2]
  have h3 := Finset.add_sum_erase Finset.univ (fun a => kindRank (kindOf W c i π mt a)) (Finset.mem_univ bb)
  have h4 : kindRank (kindOf W c i π mt bb) + ∑ a ∈ Finset.univ.erase bb, kindRank (kindOf W c i π mt a) =
      ∑ a, kindRank (kindOf W c i π mt a) := by convert h3 using 3
  rw [h4]
  exact le_trans (rk_total W c i F.hPM) hR

lemma analyticAt_testFunction_cons (F : Fix W c i M π S mt bb π0 z0) (Φ : List (Ptc B) → ℂ) (b : ℝ) (hPhi : IsSymmetricBoundedOnStrip W c i Φ b)
    (hR : ∑ a, B.rank (π a) ≤ c.R) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (s₀ : ℂ) (hs : InR W c i s₀) :
    AnalyticAt ℂ (fun s => Φ ((π bb.1, s) :: L0 W c i π bb (xs W i S mt (ext bb t)))) s₀ := by
  have hd := hPhi.2.2 _ _ (L0_strip W c i π F t ht) (F.hP bb.1) (L0_rank W c i π F hR _)
  have ho : IsOpen {s : ℂ | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  refine hd.analyticAt (ho.mem_nhds ⟨?_, ?_⟩)
  · linarith [hs.1, F.N.io]
  · linarith [hs.2.1, F.N.d2i, F.N.dpos]

def RegularIntegrandFactor (Φ : List (Ptc B) → ℂ) (bb : Fr mt) (X : Fr mt → ℂ) (C : Finset (Fr mt)) (π0 : B.Form) (z0 : ℂ) (s : ℂ) : ℂ :=
  C1 W c i π bb X * ((∏ x ∈ C, PairNumerators W (π bb.1) (decide (x < bb)) (π0, X x) s * DenominatorRegularPartAtZero W (π bb.1) π0 z0 (X x) s) *
    ∏ x ∈ (Finset.univ.erase bb) \ C, MovedPairFactor W c i π bb X x s) *
    (wt W c i (.inl (π bb.1), s) * C2 W c i π bb X) * Φ ((π bb.1, s) :: L0 W c i π bb X)

lemma g_div (F : Fix W c i M π S mt bb π0 z0) (Φ : List (Ptc B) → ℂ) (b : ℝ) (hPhi : IsSymmetricBoundedOnStrip W c i Φ b)
    (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (s : ℂ) :
    gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t s =
      RegularIntegrandFactor W c i π Φ bb (xs W i S mt (ext bb t)) (CrossedPoleIndices W c i π bb t) π0 z0 s /
        ∏ x ∈ CrossedPoleIndices W c i π bb t, (s - (xs W i S mt (ext bb t) x - z0)) := by
  rw [g_eq W c i π Φ b hPhi bb (kindOf_eq_inl_of_mem W c i F.hM F.hPM bb F.hbM)]
  have hsub : CrossedPoleIndices W c i π bb t ⊆ Finset.univ.erase bb := by
    intro x hx; exact Finset.mem_erase.2 ⟨(e1 W c i F t ht x hx).1, Finset.mem_univ _⟩
  rw [← Finset.prod_sdiff hsub]
  have hC : ∏ x ∈ CrossedPoleIndices W c i π bb t, MovedPairFactor W c i π bb (xs W i S mt (ext bb t)) x s =
      ∏ x ∈ CrossedPoleIndices W c i π bb t, (PairNumerators W (π bb.1) (decide (x < bb)) (π0, xs W i S mt (ext bb t) x) s *
        DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s) / (s - (xs W i S mt (ext bb t) x - z0)) := by
    apply Finset.prod_congr rfl; intro x hx
    exact (e1 W c i F t ht x hx).2.2.2.1 _ s
  rw [hC, Finset.prod_div_distrib]
  unfold RegularIntegrandFactor
  ring

lemma analyticAt_regularFactor (F : Fix W c i M π S mt bb π0 z0) (Φ : List (Ptc B) → ℂ) (b : ℝ) (hPhi : IsSymmetricBoundedOnStrip W c i Φ b)
    (hχ : Differentiable ℂ (W.χ c i)) (hR : ∑ a, B.rank (π a) ≤ c.R)
    (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (s₀ : ℂ) (hs : InR W c i s₀) :
    AnalyticAt ℂ (RegularIntegrandFactor W c i π Φ bb (xs W i S mt (ext bb t)) (CrossedPoleIndices W c i π bb t) π0 z0) s₀ := by
  have h1 : AnalyticAt ℂ (fun s => ∏ x ∈ CrossedPoleIndices W c i π bb t, PairNumerators W (π bb.1) (decide (x < bb))
      (π0, xs W i S mt (ext bb t) x) s * DenominatorRegularPartAtZero W (π bb.1) π0 z0 (xs W i S mt (ext bb t) x) s) s₀ :=
    Finset.analyticAt_fun_prod _ fun x hx => (e1 W c i F t ht x hx).2.2.2.2 _ s₀ hs
  have h2 : AnalyticAt ℂ (fun s => ∏ x ∈ (Finset.univ.erase bb) \ CrossedPoleIndices W c i π bb t,
      MovedPairFactor W c i π bb (xs W i S mt (ext bb t)) x s) s₀ := by
    apply Finset.analyticAt_fun_prod
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    exact e2 W c i F t ht x (Finset.ne_of_mem_erase hx1) hx2 _ s₀ hs
  have h3 := analyticAt_weight_inl W c i F.hAx F.N hχ (π bb.1) (F.hP bb.1).1 s₀ hs
  have h4 := analyticAt_testFunction_cons W c i π F Φ b hPhi hR t ht s₀ hs
  exact ((analyticAt_const.mul (h1.mul h2)).mul (h3.mul analyticAt_const)).mul h4

end ArtinGaloisProofs.ContourShiftStep
