import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.FixedPlaces

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section PlD

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

theorem fixedPlace_map_injective (h : GeometricFunctionFieldClauses p l X L S rs) (hOK : X.IsAdmissibleCurve p a) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) {v v' : X.I} {i i' : ℕ} (hi : i < dg v) (hi' : i' < dg v')
    (e : conjFrobeniusPlace h hFz g0 v i = conjFrobeniusPlace h hFz g0 v' i') : v = v' ∧ i = i' := by
  have hv : v = v' := by
    have := comap_curveField_eq_of_comap_eq h (congrArg (fun V : HPlace (kF (K := K) p) L => V.1) e)
    rw [comap_act_eq_of_mem_group, comap_act_eq_of_mem_group, (frobeniusPlaceOver_spec hFz v).1, (frobeniusPlaceOver_spec hFz v').1] at this
    exact Subtype.ext this
  subst hv
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd e (chosenPlace_injective h hOK hFz g0 hg0 v hlt hi')
  · exact heq
  · exact absurd e.symm (chosenPlace_injective h hOK hFz g0 hg0 v hgt hi)

theorem fixedPlace_map_surjective (h : GeometricFunctionFieldClauses p l X L S rs) (hOK : X.IsAdmissibleCurve p a) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) {n : ℕ} (hn : 1 ≤ n)
    (hfin : {x : HPlace (kF (K := K) p) L | x ∉ S ∧ CurveTraceFormula.phFix (rs (g0 ^ n)) x}.Finite)
    (x : HPlace (kF (K := K) p) L) (hxS : x ∉ S) (hxF : CurveTraceFormula.phFix (rs (g0 ^ n)) x) :
    ∃ v : X.I, ∃ i, dg v ∣ n ∧ i < dg v ∧ conjFrobeniusPlace h hFz g0 v i = x := by
  classical
  obtain ⟨w, hw⟩ := ValuationSubringExistsOver.exists_over (Y := HE.Cl K) x.1
  have hGd : Gd X.F X.S w := by
    by_contra hc; exact hxS ((h.2.2.2.2.2.1 w x hw).2 hc)
  let v : X.I := ⟨w.comap (algebraMap X.F (HE.Cl K)), comap_ne_top_of_ne_top hGd.1, hGd.2⟩
  have hxf : x ∈ fixedPlacesOver rs (g0 ^ n) v.1 := ⟨hxF, w, hw, rfl⟩
  have hsubF : fixedPlacesOver rs (g0 ^ n) v.1 ⊆ {x | x ∉ S ∧ CurveTraceFormula.phFix (rs (g0 ^ n)) x} := by
    rintro V ⟨hV, w', hw', hw''⟩
    refine ⟨fixedPlacesOver_notS h w' (by rw [hw'']; exact v.2.1) (by rw [hw'']; exact v.2.2) V hw', hV⟩
  have finF := hfin.subset hsubF
  have hcount := card_fixedPlaces h hOK hFz (g0 ^ n) n hn (group_pow_apply_constant g0 hg0 n) v
  by_cases hd : dg v ∣ n
  swap
  · rw [if_neg hd] at hcount
    rw [(Set.ncard_eq_zero finF).1 hcount] at hxf; exact absurd hxf (Set.notMem_empty x)
  rw [if_pos hd] at hcount
  let I : Finset (HPlace (kF (K := K) p) L) := (Finset.range (dg v)).image fun i => conjFrobeniusPlace h hFz g0 v i
  have hIsub : (I : Set (HPlace (kF (K := K) p) L)) ⊆ fixedPlacesOver rs (g0 ^ n) v.1 := by
    intro y hy
    simp only [I, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact (chosenPlace_mem_fixedPlaces h hFz g0 hg0 hd i).1
  have hIcard : I.card = dg v := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact (fixedPlace_map_injective h hOK hFz g0 hg0 (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e).2
  have heqI := Set.eq_of_subset_of_ncard_le hIsub (by rw [hcount, Set.ncard_coe_finset, hIcard]) finF
  rw [← heqI] at hxf
  simp only [I, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hxf
  obtain ⟨i, hi, e⟩ := hxf
  exact ⟨v, i, hd, hi, e⟩

end PlD

section PlD2

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {a : ℕ} {dg : X.I → ℕ} {gF : X.I → X.G}

theorem keeps_congr {ph : twT (kF (K := K) p) L (HE.Cl K) l S ≃+* twT (kF (K := K) p) L (HE.Cl K) l S}
    {σ σ' : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S} {Wt : towerPlace (kF (K := K) p) L (HE.Cl K) l S}
    (e : ∀ t, σ t = σ' t) (hk : CurveTraceFormula.keeps ph σ Wt) : CurveTraceFormula.keeps ph σ' Wt := fun t => by
  rw [← e]; exact hk t

theorem fixedPlaces_parametrization (h : GeometricFunctionFieldClauses p l X L S rs) (hOK : X.IsAdmissibleCurve p a) (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (g0 : X.G)
    (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a) {n : ℕ} (hn : 1 ≤ n)
    (hfin : {x : HPlace (kF (K := K) p) L | x ∉ S ∧ CurveTraceFormula.phFix (rs (g0 ^ n)) x}.Finite)
    {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (Wd : towerPlace (kF (K := K) p) L (HE.Cl K) l S) :
    ∃ (Wp : HPlace (kF (K := K) p) L → towerPlace (kF (K := K) p) L (HE.Cl K) l S) (c : HPlace (kF (K := K) p) L → X.G)
      (hc : ∀ x, (c x).1 ∈ HE.barPart (K := K) p X.G),
      (∀ x, x ∉ S → CurveTraceFormula.phFix (rs (g0 ^ n)) x →
        CurveTraceFormula.lies (Wp x) x ∧ CurveTraceFormula.keeps (rs (g0 ^ n)) (towerElementOfGeometric h (c x) (hc x)) (Wp x)) ∧
      ∑ᶠ x ∈ {x : HPlace (kF (K := K) p) L | x ∉ S ∧ CurveTraceFormula.phFix (rs (g0 ^ n)) x}, (W (c x * g0 ^ n)).val.trace =
        ∑ᶠ v ∈ {v : X.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * (W (gF v) ^ (n / dg v)).val.trace := by
  classical
  set Dm : Set (X.I × ℕ) := {q | dg q.1 ∣ n ∧ q.2 < dg q.1} with hDm
  set φ : X.I × ℕ → HPlace (kF (K := K) p) L := fun q => conjFrobeniusPlace h hFz g0 q.1 q.2 with hφ
  have inj : Set.InjOn φ Dm := fun q hq q' hq' e => by
    obtain ⟨e1, e2⟩ := fixedPlace_map_injective h hOK hFz g0 hg0 hq.2 hq'.2 e
    exact Prod.ext e1 e2
  let c : HPlace (kF (K := K) p) L → X.G := fun x =>
    if hx : ∃ q, q ∈ Dm ∧ φ q = x then conjFrobeniusPow gF g0 n dg (Classical.choose hx).1 (Classical.choose hx).2 * (g0 ^ n)⁻¹
    else 1
  let Wp : HPlace (kF (K := K) p) L → towerPlace (kF (K := K) p) L (HE.Cl K) l S := fun x =>
    if hx : ∃ q, q ∈ Dm ∧ φ q = x then
      towerPlaceUnderClosure h (HE.act (g0 ^ (Classical.choose hx).2).1 (frobeniusPlaceOver hFz (Classical.choose hx).1))
        (comap_act_frobeniusPlaceOver_ne_top hFz g0 _ _)
    else Wd
  have sel : ∀ q ∈ Dm, ∀ hx : ∃ q', q' ∈ Dm ∧ φ q' = φ q, Classical.choose hx = q := fun q hq hx =>
    inj (Classical.choose_spec hx).1 hq (Classical.choose_spec hx).2
  have cq : ∀ q ∈ Dm, c (φ q) = conjFrobeniusPow gF g0 n dg q.1 q.2 * (g0 ^ n)⁻¹ := fun q hq => by
    have hx : ∃ q', q' ∈ Dm ∧ φ q' = φ q := ⟨q, hq, rfl⟩
    simp only [c, dif_pos hx]; rw [sel q hq hx]
  have Wq : ∀ q ∈ Dm, Wp (φ q) = towerPlaceUnderClosure h (HE.act (g0 ^ q.2).1 (frobeniusPlaceOver hFz q.1)) (comap_act_frobeniusPlaceOver_ne_top hFz g0 _ _) :=
    fun q hq => by
      have hx : ∃ q', q' ∈ Dm ∧ φ q' = φ q := ⟨q, hq, rfl⟩
      simp only [Wp, dif_pos hx]; rw [sel q hq hx]
  have hc : ∀ x, (c x).1 ∈ HE.barPart (K := K) p X.G := fun x => by
    by_cases hx : ∃ q, q ∈ Dm ∧ φ q = x
    · simp only [c, dif_pos hx]
      exact conjFrobeniusPow_mul_inv_mem_geometricPart hFz g0 hg0 (Classical.choose_spec hx).1.1 _
    · simp only [c, dif_neg hx]
      exact ⟨X.G.one_mem, fun _ _ => rfl⟩
  have hFix : {x : HPlace (kF (K := K) p) L | x ∉ S ∧ CurveTraceFormula.phFix (rs (g0 ^ n)) x} = φ '' Dm := by
    ext x
    constructor
    · rintro ⟨hxS, hxF⟩
      obtain ⟨v, i, hd, hi, e⟩ := fixedPlace_map_surjective h hOK hFz g0 hg0 hn hfin x hxS hxF
      exact ⟨(v, i), ⟨hd, hi⟩, e⟩
    · rintro ⟨q, hq, rfl⟩
      have := chosenPlace_mem_fixedPlaces h hFz g0 hg0 hq.1 q.2
      exact ⟨this.2, this.1.1⟩
  refine ⟨Wp, c, hc, fun x hxS hxF => ?_, ?_⟩
  · obtain ⟨v, i, hd, hi, rfl⟩ := fixedPlace_map_surjective h hOK hFz g0 hg0 hn hfin x hxS hxF
    have hq : (v, i) ∈ Dm := ⟨hd, hi⟩
    change CurveTraceFormula.lies (Wp (φ (v, i))) (φ (v, i)) ∧ CurveTraceFormula.keeps _ (towerElementOfGeometric h (c (φ (v, i))) (hc _)) (Wp (φ (v, i)))
    rw [Wq _ hq]
    refine ⟨towerPlaceUnderClosure_lies_placeUnderClosure h _ _, keeps_congr (fun t => ?_) (conjFrobenius_keeps h hFz g0 hg0 hd i)⟩
    rw [towerElementOfGeometric_apply, towerElementOfGeometric_apply, cq _ hq]
  · rw [hFix, finsum_mem_image inj]
    rw [finsum_mem_congr rfl (fun q hq => by rw [cq q hq, trace_conjFrobeniusPow W g0 n q.1 q.2])]
    have hDmF : Dm.Finite := Set.Finite.of_finite_image (hFix ▸ hfin) inj
    have hDvF : {v : X.I | dg v ∣ n}.Finite := by
      refine (hDmF.image Prod.fst).subset fun v hv => ⟨(v, 0), ⟨hv, ?_⟩, rfl⟩
      rcases Nat.eq_zero_or_pos (dg v) with h0 | h0
      · rw [Set.mem_setOf_eq, h0, zero_dvd_iff] at hv; omega
      · exact h0
    rw [finsum_mem_eq_finite_toFinset_sum _ hDmF, finsum_mem_eq_finite_toFinset_sum _ hDvF]
    rw [Finset.sum_finset_product (hDmF.toFinset) (hDvF.toFinset) (fun v => Finset.range (dg v)) (fun q => by
      simp [Dm])]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end PlD2

end AffineCurveCorrespondences
end G
end PadicSections
