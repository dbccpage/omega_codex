import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part34

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {α : E →* MulAut Q} {P : Set (E × padicAbsGaloisGroup p)}
  {F : ClosedCurveField p} {W : CurveWithCusps F} {h : F.Au → Q} {A' : Subgroup Q} {r c : ℕ} {e : F.Au → ℤ_[p]} {d : Fin r → CurvesOverTowers.SheetWithZero 2 F}
theorem st_lev (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (ev : W.RankCuspCondition r c) (zf : IsZeroFamilyOffCusps W e d) (O' : OpenSubgroup Q) :
    ∃ (U : CurveWithCusps F) (j : ℕ) (e₁ : F.Au → ℤ_[p]), W.IsCoveringWithSameCusps U ∧ (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O') ∧ U.IsPadicClass p e₁ ∧ e₁.Surjective ∧ Set.indicator U.J e = p ^ j • e₁ := by
  obtain ⟨H, oH, hH⟩ := cu.2.2.2.1 O'
  obtain ⟨U, le, rfl⟩ := (lv p F p2 W).1 H oH
  obtain ⟨j, e₁, hz, su, ind⟩ := (lf p F p2 W e r d U zf le).1 (st_r W p2 lv eV cu.1 ev)
  exact ⟨U, j, e₁, le, hH, hz, su, ind⟩
theorem st_val {U : CurveWithCusps F} {j : ℕ} {e₁ : F.Au → ℤ_[p]} (ind : Set.indicator U.J e = p ^ j • e₁) {s : F.Au} (hs : s ∈ U.J) : e s = (p : ℤ_[p]) ^ j * e₁ s := by
  have := congrFun ind s
  rw [Set.indicator_of_mem hs] at this
  simpa [nsmul_eq_mul] using this
theorem st_in {U : CurveWithCusps F} {e₁ : F.Au → ℤ_[p]} (hz : U.IsPadicClass p e₁) {s : F.Au} (h1 : e₁ s = 1) : s ∈ U.J := by
  by_contra n
  rw [hz.2.1 s n] at h1
  exact zero_ne_one h1
variable {O₀ : OpenSubgroup Q} {l₀ : O₀.toSubgroup →* Multiplicative ℤ_[p]}
theorem exists_value_eq_pow_on_inter (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (hA : A' ≤ O₀.toSubgroup) (ev : W.RankCuspCondition r c) (co : ∀ s ∈ W.J, ∀ y : O₀.toSubgroup, y = h s → e s = (l₀ y).toAdd) (zf : IsZeroFamilyOffCusps W e d)
    (O₂ : OpenSubgroup Q) : ∃ (a : ℕ) (y : O₀.toSubgroup), y.1 ∈ O₂ ∧ y.1 ∈ A' ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a := by
  obtain ⟨U, j, e₁, -, hU, hz, su, ind⟩ := st_lev p2 lv eV lf cu ev zf O₂
  obtain ⟨s, h1⟩ := su 1
  have sU := st_in hz h1
  have sA : h s ∈ (A' : Set Q) := cu.2.2.1 ▸ Set.mem_image_of_mem h ((hU s).1 sU).1
  refine ⟨j, ⟨h s, hA sA⟩, ((hU s).1 sU).2, sA, ?_⟩
  rw [← co s ((hU s).1 sU).1 ⟨h s, hA sA⟩ rfl, st_val ind sU, h1, mul_one]
theorem le_of_padic_prime_pow_dvd {i j : ℕ} (h : (p : ℤ_[p]) ^ i ∣ (p : ℤ_[p]) ^ j) : i ≤ j :=
  (pow_dvd_pow_iff (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) PadicInt.prime_p.not_isUnit).1 h
theorem st_up (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (hA : A' ≤ O₀.toSubgroup) (ev : W.RankCuspCondition r c) (co : ∀ s ∈ W.J, ∀ y : O₀.toSubgroup, y = h s → e s = (l₀ y).toAdd) (zf : IsZeroFamilyOffCusps W e d)
    (cl1 : ∀ (O : OpenSubgroup Q) U, W.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) → IsProPGroupOfCurve G α P U h (O.toSubgroup ⊓ A')) {O₂ O : OpenSubgroup Q} (le₂ : O₂ ≤ O₀) (leO : O ≤ O₂) {l : O.toSubgroup →* Multiplicative ℤ_[p]} {m : ℕ}
    (mem : ∀ y (h : y ∈ O₂), y ∈ O ↔ (p : ℤ_[p]) ^ m ∣ (l₀ ⟨y, le₂ h⟩).toAdd) (dv : ∀ (y : O.toSubgroup) (z : O₀.toSubgroup), z.1 = y.1 → (l₀ z).toAdd = (p : ℤ_[p]) ^ m * (l y).toAdd)
    (wit : ∃ a ≤ m, ∃ y : O₀.toSubgroup, y.1 ∈ O₂ ∧ y.1 ∈ A' ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a) :
    ∃ (U : CurveWithCusps F) (e₁ : F.Au → ℤ_[p]) (d₁ : Fin (r * U.J.relIndex W.J) → CurvesOverTowers.SheetWithZero 2 F), W.IsCoveringWithSameCusps U ∧ (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) ∧ IsProPGroupOfCurve G α P U h (O.toSubgroup ⊓ A') ∧ U.RankCuspCondition (r * U.J.relIndex W.J) c ∧ U.IsPadicClass p e₁ ∧
      (∀ s ∈ U.J, ∀ y : O.toSubgroup, y = h s → e₁ s = (l y).toAdd) ∧ IsZeroFamilyOffCusps U e₁ d₁ ∧ e₁.Surjective ∧ Set.indicator U.J e = p ^ m • e₁ := by
  obtain ⟨U, j, e₁, le, hU, hz, su, ind⟩ := st_lev p2 lv eV lf cu ev zf O
  have cuU := cl1 O U le hU
  have p0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : ∀ s (hs : s ∈ U.J), e s = (p : ℤ_[p]) ^ m * (l ⟨h s, ((hU s).1 hs).2⟩).toAdd := fun s hs => by
    rw [co s ((hU s).1 hs).1 ⟨h s, le₂ (leO ((hU s).1 hs).2)⟩ rfl]
    exact dv _ _ rfl
  have jm : j ≤ m := by
    obtain ⟨a, am, y, y2, yA, ya⟩ := wit
    have yv : (l₀ (y ^ p ^ (m - a))).toAdd = (p : ℤ_[p]) ^ m := by
      rw [map_pow, toAdd_pow, ya, nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel am]
    have yO : (y ^ p ^ (m - a)).1 ∈ O := (mem _ (pow_mem y2 _)).2 (yv ▸ dvd_rfl)
    have yI : (y ^ p ^ (m - a)).1 ∈ ((O.toSubgroup ⊓ A' : Subgroup Q) : Set Q) := ⟨yO, pow_mem yA _⟩
    rw [← cuU.2.2.1] at yI
    obtain ⟨s, sJ, hs⟩ := yI
    have := co s ((hU s).1 sJ).1 _ hs.symm
    rw [yv, st_val ind sJ] at this
    exact le_of_padic_prime_pow_dvd (Dvd.intro _ this)
  have mj : m ≤ j := by
    obtain ⟨s, h1⟩ := su 1
    have sJ := st_in hz h1
    have := hl s sJ
    rw [st_val ind sJ, h1, mul_one] at this
    exact le_of_padic_prime_pow_dvd (Dvd.intro _ this.symm)
  obtain rfl : j = m := le_antisymm jm mj
  obtain ⟨d₁, zf₁, -⟩ := (lf p F p2 W e r d U zf le).2 j e₁ hz ind
  refine ⟨U, e₁, d₁, le, hU, cuU, (eV p F p2 W).2 r c U ev le, hz, fun s hs y hy => ?_, zf₁, su, ind⟩
  obtain rfl : y = ⟨h s, ((hU s).1 hs).2⟩ := Subtype.ext hy
  exact mul_left_cancel₀ p0 ((st_val ind hs).symm.trans (hl s hs))
end
theorem st_of (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (ku : K.InertiaNontrivialAtCusp) (rp : FinitelyManyGraphClasses) (cl : LevelsConjugatesClasses) (gn : ThirdGraphReductionStatement) (nv : ZeroValuesNotAffineHolds) : ST := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α h1 h2 h3 h4 η N v zs
  have p2 := Y.odd
  have CLr := cl p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4
  obtain ⟨O₀, le₀, l₀, ne₀, gn₀⟩ := gn p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4 N
  have mv : ∀ O' : OpenSubgroup Y.Q, O'.toSubgroup ⊓ G.D v ∈ LayerVertexGroups G O'.toSubgroup := fun O' => ⟨v, 1, congrArg _ (by ext; simp)⟩
  obtain ⟨Fv, Wv, hv, rv, cv, ev, dv, cuv, evv, hzv, cov, zfv, ccv⟩ := gn₀ _ (mv O₀)
  have nz : ∀ V ∈ Wv.C, ¬ Wv.Z0 V ev := fun V hV z => by
    obtain ⟨s, sJ, sV, sK⟩ := ku p Fv p2 Wv Wv cuv.1 le_rfl V hV
    have hA : hv s ∈ ((O₀.toSubgroup ⊓ G.D v : Subgroup Y.Q) : Set Y.Q) := cuv.2.2.1 ▸ Set.mem_image_of_mem hv sJ
    obtain ⟨i, g, hg⟩ := (cuv.2.2.2.2.1 _ hA).2 ⟨V, hV, s, sJ, sV, rfl⟩
    have e0 := z s sJ sV
    rw [cov s sJ ⟨hv s, hA.1⟩ rfl] at e0
    have := ne₀.2 i g ⟨hv s, hA.1⟩ hg (toAdd_eq_zero.1 e0)
    exact sK ((cuv.2.1 s sJ).1.1 (congrArg Subtype.val this))
  obtain ⟨A₁, le₁, kp₁, nv₁⟩ := nv p Fv p2 Wv η ev rv dv zs cuv.1 ccv zfv nz
  obtain ⟨O₁, ho₁⟩ := (CLr Fv Wv hv _ cuv).2.2.1 A₁.J le₁.1 kp₁
  obtain ⟨O₂, le₂, le₂₁⟩ : ∃ O₂ : OpenSubgroup Y.Q, O₂ ≤ O₀ ∧ O₂ ≤ O₁ := ⟨O₀ ⊓ O₁, inf_le_left, inf_le_right⟩
  obtain ⟨H₂, oH₂, hH₂⟩ := cuv.2.2.2.1 O₂
  obtain ⟨A₂, lA₂, rfl⟩ := (lv p Fv p2 Wv).1 H₂ oH₂
  have l12 : A₁.IsCoveringWithSameCusps A₂ := ⟨(((lv p Fv p2 Wv).2.1 A₁ le₁).2.2.2.2 A₂.J).2 ⟨lA₂.1, fun s hs => ho₁ s ((hH₂ s).1 hs).1 (le₂₁ ((hH₂ s).1 hs).2)⟩, lA₂.2.trans le₁.2.symm⟩
  have w1 : ∀ B ∈ LayerVertexGroups G O₂.toSubgroup, ∃ (a : ℕ) (y : O₀.toSubgroup), y.1 ∈ B ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a := by
    rintro _ ⟨w, g, rfl⟩
    obtain ⟨F, W, h, r, c, e, d, cu, ev, -, co, zf, -⟩ := gn₀ _ ⟨w, g, rfl⟩
    obtain ⟨a, y, y2, yA, ya⟩ := exists_value_eq_pow_on_inter p2 lv eV lf cu inf_le_left ev co zf O₂
    exact ⟨a, y, ⟨y2, yA.2⟩, ya⟩
  choose! a ha using w1
  obtain ⟨T, TV, Tf, Tr⟩ := rp p Y k G k0 gd rg O₂
  obtain ⟨M, hM⟩ := (Tf.image a).bddAbove
  have w2 : ∀ B ∈ LayerVertexGroups G O₂.toSubgroup, ∃ b ≤ M, ∃ y : O₀.toSubgroup, y.1 ∈ B ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ b := fun B hB => by
    obtain ⟨B₀, hB₀, q, hq, rfl⟩ := Tr B hB
    obtain ⟨y, yB, ya⟩ := ha B₀ (TV hB₀)
    refine ⟨a B₀, hM (Set.mem_image_of_mem a hB₀), ⟨q, le₂ hq⟩ * y * ⟨q, le₂ hq⟩⁻¹, ⟨y.1, yB, rfl⟩, ?_⟩
    have e : l₀ (⟨q, le₂ hq⟩ * y * ⟨q, le₂ hq⟩⁻¹) = l₀ y := by
      rw [map_mul l₀, map_mul l₀, map_inv l₀, mul_comm (l₀ _) (l₀ y), mul_inv_cancel_right]
    rw [e]
    exact ya
  obtain ⟨m, hm, mM⟩ := ((nv₁ A₂ l12).and (eventually_ge_atTop M)).exists
  obtain ⟨O, l, leO, cl', mem, dvl⟩ := st_div O₀ O₂ le₂ l₀ ne₀.1 m
  have eqA : ∀ D : Subgroup Y.Q, O.toSubgroup ⊓ (O₀.toSubgroup ⊓ D) = O.toSubgroup ⊓ D := fun D => by
    rw [← inf_assoc, inf_eq_left.2 (show O.toSubgroup ≤ O₀.toSubgroup from leO.trans le₂)]
  have wt : ∀ D : Subgroup Y.Q, O₂.toSubgroup ⊓ D ∈ LayerVertexGroups G O₂.toSubgroup → ∃ b ≤ m, ∃ y : O₀.toSubgroup, y.1 ∈ O₂ ∧ y.1 ∈ O₀.toSubgroup ⊓ D ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ b := fun D hD => by
    obtain ⟨b, bM, y, yB, yb⟩ := w2 _ hD
    exact ⟨b, bM.trans mM, y, yB.1, ⟨y.2, yB.2⟩, yb⟩
  refine ⟨O, (leO.trans le₂).trans le₀, l, ⟨cl', fun i g y hg hy => ?_⟩, fun A hA => ?_⟩
  · have := ne₀.2 i g ⟨y.1, le₂ (leO y.2)⟩ hg (toAdd_eq_zero.1 (by rw [dvl y _ rfl, hy]; simp))
    exact Subtype.ext (congrArg (Subtype.val : O₀.toSubgroup → Y.Q) this)
  by_cases hAv : A = O.toSubgroup ⊓ G.D v
  · subst hAv
    obtain ⟨U, e₁, d₁, le, hU, cuU, evU, hzU, coU, zfU, su, ind⟩ := st_up p2 lv eV lf cuv inf_le_left evv cov zfv (CLr Fv Wv hv _ cuv).1 le₂ leO mem dvl (wt _ (mv O₂))
    refine ⟨Fv, U, hv, _, cv, e₁, d₁, eqA _ ▸ cuU, evU, hzU, coU, zfU, su, fun _ => hm U e₁ ?_ (fun u => ?_) hzU ind⟩
    · exact ⟨(((lv p Fv p2 Wv).2.1 A₂ lA₂).2.2.2.2 U.J).2 ⟨le.1, fun s hs => (hH₂ s).2 ⟨((hU s).1 hs).1, leO ((hU s).1 hs).2⟩⟩, le.2.trans lA₂.2.symm⟩
    · rw [hU, hH₂, and_assoc]
      refine and_congr_right fun uW => ⟨fun uO => ⟨leO uO, ?_⟩, fun ⟨u2, dd⟩ => (mem _ u2).2 ?_⟩
      · rw [cov u uW ⟨hv u, le₂ (leO uO)⟩ rfl]
        exact (mem _ (leO uO)).1 uO
      · rwa [cov u uW ⟨hv u, le₂ u2⟩ rfl] at dd
  · obtain ⟨w, g, rfl⟩ := hA
    obtain ⟨F, W, h, r, c, e, d, cu, ev, -, co, zf, -⟩ := gn₀ _ ⟨w, g, rfl⟩
    obtain ⟨U, e₁, d₁, le, hU, cuU, evU, hzU, coU, zfU, su, ind⟩ := st_up p2 lv eV lf cu inf_le_left ev co zf (CLr F W h _ cu).1 le₂ leO mem dvl (wt _ ⟨w, g, rfl⟩)
    exact ⟨F, U, h, _, c, e₁, d₁, eqA _ ▸ cuU, evU, hzU, coU, zfU, su, fun x => absurd x hAv⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
