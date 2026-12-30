import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.MeasureLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ShapiroForMeasures
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section hom
variable {F : Type} [Group F] {U : Subgroup F} {l : F → ZMod p}

theorem map_one_eq_zero_of_additiveOn (hl : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y) : l 1 = 0 := by
  have := hl 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem map_inv_of_additiveOn (hl : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y) {x : F} (hx : x ∈ U) :
    l x⁻¹ = -l x := by
  have := hl x hx x⁻¹ (U.inv_mem hx)
  rw [mul_inv_cancel, map_one_eq_zero_of_additiveOn p hl] at this
  linear_combination -this

theorem map_pow_of_additiveOn (hl : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y) {x : F} (hx : x ∈ U) (n : ℕ) :
    l (x ^ n) = n * l x := by
  induction n with
  | zero => simp [map_one_eq_zero_of_additiveOn p hl]
  | succ n ih =>
    rw [pow_succ, hl _ (U.pow_mem hx n) _ hx, ih]
    push_cast; ring

theorem map_zpow_of_additiveOn (hl : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y) {x : F} (hx : x ∈ U) (k : ℤ) :
    l (x ^ k) = k * l x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, map_pow_of_additiveOn p hl hx]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, map_inv_of_additiveOn p hl (U.pow_mem hx n), map_pow_of_additiveOn p hl hx]
    push_cast; ring

theorem exists_eq_mul_of_vanish_on_ker {m1 m2 : F → ZMod p} (hl : ∀ x ∈ U, ∀ y ∈ U, l (x * y) = l x + l y)
    (h1 : ∀ x ∈ U, ∀ y ∈ U, m1 (x * y) = m1 x + m1 y)
    (h2 : ∀ x ∈ U, ∀ y ∈ U, m2 (x * y) = m2 x + m2 y)
    (hv1 : ∀ z ∈ U, l z = 0 → m1 z = 0) (hv2 : ∀ z ∈ U, l z = 0 → m2 z = 0)
    {z0 : F} (hz0 : z0 ∈ U) (hne : m1 z0 ≠ 0) : ∃ s : ZMod p, ∀ h ∈ U, m2 h = s * m1 h := by
  have hl0 : l z0 ≠ 0 := fun h => hne (hv1 z0 hz0 h)
  refine ⟨m2 z0 / m1 z0, fun h hh => ?_⟩
  set n := (l h / l z0).val
  have hn : (n : ZMod p) = l h / l z0 := ZMod.natCast_zmod_val _
  have hy : h * (z0 ^ n)⁻¹ ∈ U := U.mul_mem hh (U.inv_mem (U.pow_mem hz0 n))
  have hval : ∀ k' : F → ZMod p, (∀ x ∈ U, ∀ y ∈ U, k' (x * y) = k' x + k' y) →
      k' (h * (z0 ^ n)⁻¹) = k' h - n * k' z0 := by
    intro k' hk'
    rw [hk' _ hh _ (U.inv_mem (U.pow_mem hz0 n)), map_inv_of_additiveOn p hk' (U.pow_mem hz0 n),
      map_pow_of_additiveOn p hk' hz0]
    ring
  have hly : l (h * (z0 ^ n)⁻¹) = 0 := by
    rw [hval l hl, hn, div_mul_cancel₀ _ hl0, sub_self]
  have e1 : m1 h = n * m1 z0 := by
    have := hv1 _ hy hly
    rw [hval m1 h1] at this
    linear_combination this
  have e2 : m2 h = n * m2 z0 := by
    have := hv2 _ hy hly
    rw [hval m2 h2] at this
    linear_combination this
  rw [e1, e2]
  field_simp
end hom

section top
variable {F : Type} [Group F] [TopologicalSpace F]

theorem surfaceForm_antisymm {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l l' : F → ℤ_[p]) :
    om p a b l l' = -om p a b l' l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem toZMod_hom_map_mul {V : Subgroup F} {ℓ : F → ℤ_[p]} (hℓ : IsHom p V ℓ) :
    ∀ x ∈ V, ∀ y ∈ V, PadicInt.toZMod (ℓ (x * y)) = PadicInt.toZMod (ℓ x) + PadicInt.toZMod (ℓ y) :=
  fun x hx y hy => by rw [hℓ.2 x hx y hy, map_add]

theorem isOpen_ker_toZMod_hom [IsTopologicalGroup F] {U : Subgroup F} (hU : IsOpen (U : Set F))
    {π : F → ℤ_[p]} (hπ : IsHom p U π) : IsOpen {x | x ∈ U ∧ PadicInt.toZMod (π x) = 0} := by
  have hc : Continuous fun y : U => π y := continuousOn_iff_continuous_domRestrict.1 hπ.1
  have hlc : IsLocallyConstant fun y : U => PadicInt.toZMod (π y) :=
    (isLocallyConstant_toZMod₂ p).comp_continuous hc
  have ho : IsOpen {y : U | PadicInt.toZMod (π y) = 0} := hlc.isOpen_fiber 0
  have := hU.isOpenMap_subtype_val _ ho
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, h0⟩; exact ⟨⟨x, hx⟩, h0, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩

theorem toZMod_hom_eq_zero_on_cyc [IsTopologicalGroup F] {V : Subgroup F} {ℓ : F → ℤ_[p]} (hℓ : IsHom p V ℓ)
    {x : F} (hxV : Cyc x ≤ V) (hx : PadicInt.toZMod (ℓ x) = 0) :
    ∀ y ∈ Cyc x, PadicInt.toZMod (ℓ y) = 0 := by
  have hxv : x ∈ V := hxV (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x))
  have hpow : ∀ y ∈ Subgroup.zpowers x, PadicInt.toZMod (ℓ y) = 0 := by
    rintro y ⟨k, rfl⟩
    have e := map_zpow_of_additiveOn p (l := fun z => PadicInt.toZMod (ℓ z)) (toZMod_hom_map_mul p hℓ) hxv k
    simp only at e ⊢
    rw [e, hx, mul_zero]
  intro y hy
  have hcont : ContinuousOn (fun z => PadicInt.toZMod (ℓ z)) (Cyc x : Set F) :=
    (isLocallyConstant_toZMod₂ p).continuous.comp_continuousOn (hℓ.1.mono hxV)
  have := Set.EqOn.of_subset_closure (f := fun z => PadicInt.toZMod (ℓ z))
    (g := fun _ => (0 : ZMod p)) (s := (Subgroup.zpowers x : Set F)) (t := (Cyc x : Set F))
    hpow hcont continuousOn_const (Subgroup.le_topologicalClosure _)
    (by rw [Cyc, Subgroup.topologicalClosure_coe])
  exact this hy
end top

open scoped Classical in
theorem levelHom_proportional_of_crossed {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (hSF : Surf p (⊤ : Subgroup F))
    (c : F) (U : Subgroup F) (hU : IsOpen (U : Set F)) (hCU : Cyc c ≤ U)
    (u d : F → measureModP p (F ⧸ Cyc c)) (hu : isCrossedMeasureMap p u) (hd : isCrossedMeasureMap p d) {z0 : F} (hz0 : z0 ∈ U)
    (hne : d z0 (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) ≠ 0) :
    ∃ s : ZMod p, ∀ h ∈ U, u h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) =
      s * d h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) := by
  obtain ⟨gU, a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSF U hU
  have hc : c ∈ U := hCU (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c))
  choose L hL hLd using fun z : U => exists_surfaceForm_eq_eval p hS z.2
  set ℓ := L ⟨c, hc⟩ with hℓdef
  obtain ⟨π, hπ, hπe⟩ := exists_dual_homs_surfaceGenerators p hS
  let U' : Subgroup F :=
    { carrier := {x | x ∈ U ∧ ∀ z : U, PadicInt.toZMod (ℓ z) = 0 → PadicInt.toZMod (L z x) = 0}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨U.mul_mem hx hy, fun z hz => ?_⟩
        rw [toZMod_hom_map_mul p (hL z) x hx y hy, hx' z hz, hy' z hz, add_zero]
      one_mem' := ⟨U.one_mem, fun z _ => by rw [padicHom_map_one p (hL z), map_zero]⟩
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨U.inv_mem hx, fun z hz => ?_⟩
        rw [padicHom_map_inv p (hL z) hx, map_neg, hx' z hz, neg_zero] }
  have hU'U : U' ≤ U := fun x hx => hx.1
  have hCU' : Cyc c ≤ U' := by
    intro x hx
    refine ⟨hCU hx, fun z hz => ?_⟩
    have hzc : PadicInt.toZMod (L z c) = 0 := by
      have e1 : L z c = om p a b ℓ (L z) := (hLd ⟨c, hc⟩ (L z) (hL z)).symm
      have e3 : om p a b (L z) ℓ = ℓ z := hLd z ℓ (hL ⟨c, hc⟩)
      rw [e1, surfaceForm_antisymm, e3, map_neg, hz, neg_zero]
    exact toZMod_hom_eq_zero_on_cyc p (hL z) (hCU) hzc x hx
  have hK : IsOpen ((U : Set F) ∩ ⋂ j, {x | x ∈ U ∧ PadicInt.toZMod (π j x) = 0}) :=
    hU.inter (isOpen_iInter_of_finite fun j => isOpen_ker_toZMod_hom p hU (hπ j))
  have hKU' : (U : Set F) ∩ ⋂ j, {x | x ∈ U ∧ PadicInt.toZMod (π j x) = 0} ⊆ U' := by
    rintro x ⟨hx, hxj⟩
    rw [Set.mem_iInter] at hxj
    refine ⟨hx, fun z _ => ?_⟩
    rw [padicHom_eq_sum_dual_homs p hS hπ hπe (hL z) x hx, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, (hxj j).2, mul_zero]
  have h1K : (1 : F) ∈ (U : Set F) ∩ ⋂ j, {x | x ∈ U ∧ PadicInt.toZMod (π j x) = 0} := by
    refine ⟨U.one_mem, Set.mem_iInter.2 fun j => ⟨U.one_mem, ?_⟩⟩
    rw [padicHom_map_one p (hπ j), map_zero]
  have hU'o : IsOpen (U' : Set F) :=
    Subgroup.isOpen_of_mem_nhds U' (g := 1) (Filter.mem_of_superset (hK.mem_nhds h1K) hKU')
  obtain ⟨g', a', b', hS'⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSF U' hU'o
  set f := cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U) with hfdef
  set f' := cosetIndicatorOnQuotient p hU'o hCU' ((1 : F) : F ⧸ U') with hf'def
  have hf : ∀ x : F, f (x : F ⧸ Cyc c) = if x ∈ U then 1 else 0 := levelIndicator_one_apply p hU hCU
  have hf' : ∀ x : F, f' (x : F ⧸ Cyc c) = if x ∈ U' then 1 else 0 := levelIndicator_one_apply p hU'o hCU'
  have : (U'.subgroupOf U).FiniteIndex := by
    obtain ⟨i⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hU'o
    exact Subgroup.finiteIndex_of_finite_quotient
  have vanish : ∀ w : F → measureModP p (F ⧸ Cyc c), isCrossedMeasureMap p w → ∀ z : U,
      PadicInt.toZMod (ℓ z) = 0 → w z f = 0 := by
    intro w hw z hz
    have hsh1 := shapiroForMeasures_holds p F (Cyc c) w hw U' U' le_rfl hU'o hCU' f' f' hf' hf'
    have hsh2 := shapiroForMeasures_holds p F (Cyc c) w hw U U' hU'U hU'o hCU' f f' hf hf'
    let ϕ : U'.subgroupOf U →* Multiplicative (ZMod p) :=
      { toFun := fun x => Multiplicative.ofAdd (w ((x : U) : F) f')
        map_one' := by
          show Multiplicative.ofAdd (w (1 : F) f') = 1
          rw [(map_one_eq_zero_of_additiveOn p (l := fun h => w h f') hsh1.1.2 : w 1 f' = 0)]; rfl
        map_mul' := fun x y => by
          show Multiplicative.ofAdd (w (((x : U) : F) * ((y : U) : F)) f') =
            Multiplicative.ofAdd (w ((x : U) : F) f') * Multiplicative.ofAdd (w ((y : U) : F) f')
          have e : w (((x : U) : F) * ((y : U) : F)) f' = w ((x : U) : F) f' + w ((y : U) : F) f' :=
            hsh1.1.2 _ (Subgroup.mem_subgroupOf.1 x.2) _ (Subgroup.mem_subgroupOf.1 y.2)
          rw [e]
          rfl }
    have hϕ : ∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = w ((x : U) : F) f' := fun x => rfl
    rw [hsh2.2 ϕ hϕ z]
    exact transferModP_holds p F hP U U' hU'U hU'o gU g' a b a' b' hS hS' (L z) z (hL z) (hLd z)
      (fun x hx => hx.2 z hz) (fun h => w h f') hsh1.1 ϕ hϕ
  have hdU := (shapiroForMeasures_holds p F (Cyc c) d hd U U' hU'U hU'o hCU' f f' hf hf').1
  have huU := (shapiroForMeasures_holds p F (Cyc c) u hu U U' hU'U hU'o hCU' f f' hf hf').1
  exact exists_eq_mul_of_vanish_on_ker p (l := fun z => PadicInt.toZMod (ℓ z)) (m1 := fun h => d h f)
    (m2 := fun h => u h f) (toZMod_hom_map_mul p (hL ⟨c, hc⟩)) hdU.2 huU.2
    (fun z hz h0 => vanish d hd ⟨z, hz⟩ h0) (fun z hz h0 => vanish u hu ⟨z, hz⟩ h0) hz0 hne

theorem frattini_exists_open_hom_ne_zero_at_generator {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {c : F} (hc1 : c ≠ 1) :
    ∃ U0 : Subgroup F, IsOpen (U0 : Set F) ∧ Cyc c ≤ U0 ∧
      ∃ χ : F → ZMod p, isLocallyConstantHomOn p U0 χ ∧ χ c ≠ 0 := by
  classical
  obtain ⟨V, hVo, hVn, hcV⟩ := exists_open_normal_not_mem_of_ne_one hc1
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  let xb : F ⧸ V := (c : F ⧸ V)
  let U0 : Subgroup F := (Subgroup.zpowers xb).comap (QuotientGroup.mk' V)
  have hVU0 : V ≤ U0 := by
    intro v hv
    show ((v : F) : F ⧸ V) ∈ Subgroup.zpowers xb
    rw [(QuotientGroup.eq_one_iff v).2 hv]
    exact Subgroup.one_mem _
  have hU0o : IsOpen (U0 : Set F) := Subgroup.isOpen_mono hVU0 hVo
  have hcU0 : c ∈ U0 := Subgroup.mem_zpowers xb
  have hCU0 : Cyc c ≤ U0 :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hcU0)
      (Subgroup.isClosed_of_isOpen U0 hU0o)
  have hord : p ∣ orderOf xb := by
    obtain ⟨n, hn⟩ := hP V hVo hVn
    have hd : orderOf xb ∣ p ^ n := by
      rw [← hn, Subgroup.index]
      exact orderOf_dvd_natCard xb
    obtain ⟨e, he, hoe⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0, pow_zero, orderOf_eq_one_iff] at hoe
      exact hcV ((QuotientGroup.eq_one_iff c).1 hoe)
    rw [hoe]
    exact dvd_pow_self p he0
  have hwd : ∀ k k' : ℤ, xb ^ k = xb ^ k' → (k : ZMod p) = k' := by
    intro k k' hkk
    have h1 : xb ^ (k - k') = 1 := by rw [zpow_sub, hkk, mul_inv_cancel]
    have h2 : (orderOf xb : ℤ) ∣ k - k' := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h3 : (p : ℤ) ∣ k - k' := (Int.natCast_dvd_natCast.2 hord).trans h2
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h3
  let θ : F ⧸ V → ZMod p := fun y =>
    if h : y ∈ Subgroup.zpowers xb then ((Classical.choose (Subgroup.mem_zpowers_iff.1 h) : ℤ) : ZMod p)
    else 0
  have hθ : ∀ (y : F ⧸ V) (k : ℤ), xb ^ k = y → θ y = k := by
    intro y k hk
    have hy : y ∈ Subgroup.zpowers xb := Subgroup.mem_zpowers_iff.2 ⟨k, hk⟩
    simp only [θ, dif_pos hy]
    exact hwd _ _ ((Classical.choose_spec (Subgroup.mem_zpowers_iff.1 hy)).trans hk.symm)
  let χ : F → ZMod p := fun x => θ (x : F ⧸ V)
  have hχr : ∀ x, ∀ v ∈ V, χ (x * v) = χ x := by
    intro x v hv
    show θ ((x * v : F) : F ⧸ V) = θ (x : F ⧸ V)
    congr 1
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using V.inv_mem hv
  have hlc : IsLocallyConstant χ := isLocallyConstant_of_right_invariant_open p hVo hχr
  refine ⟨U0, hU0o, hCU0, χ, ⟨hlc.comp_continuous continuous_subtype_val, fun x hx y hy => ?_⟩, ?_⟩
  · obtain ⟨kx, hkx⟩ := Subgroup.mem_zpowers_iff.1 (show (x : F ⧸ V) ∈ Subgroup.zpowers xb from hx)
    obtain ⟨ky, hky⟩ := Subgroup.mem_zpowers_iff.1 (show (y : F ⧸ V) ∈ Subgroup.zpowers xb from hy)
    have hxy : xb ^ (kx + ky) = ((x * y : F) : F ⧸ V) := by
      rw [zpow_add, hkx, hky]; rfl
    show θ _ = θ _ + θ _
    rw [hθ _ _ hxy, hθ _ _ hkx, hθ _ _ hky]
    push_cast; ring
  · show θ xb ≠ 0
    rw [hθ xb 1 (zpow_one xb)]
    simp
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
