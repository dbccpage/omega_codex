import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.NonzeroClassStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.PushforwardTransfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing CategoryTheory
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section push
variable {F : Type} [Group F]

theorem quotientMapOfLE_quotientMapOfLE {W V U : Subgroup F} (hWV : W ≤ V) (hVU : V ≤ U) (q : F ⧸ W) :
    Subgroup.quotientMapOfLE hVU (Subgroup.quotientMapOfLE hWV q) =
      Subgroup.quotientMapOfLE (hWV.trans hVU) q := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem quotientMapOfLE_refl_apply {U : Subgroup F} (q : F ⧸ U) :
    Subgroup.quotientMapOfLE (le_refl U) q = q := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem levelPush_refl {U : Subgroup F} [Finite (F ⧸ U)] (u : F → F ⧸ U → ZMod p) :
    cosetPushforward p (le_refl U) u = u := by
  classical
  let _ : Fintype (F ⧸ U) := Fintype.ofFinite _
  funext g q
  rw [cosetPushforward_eq_sum_fiber]
  simp only [quotientMapOfLE_refl_apply]
  rw [Finset.sum_ite_eq']
  simp

theorem levelPush_trans {W V U : Subgroup F} [Finite (F ⧸ W)] [Finite (F ⧸ V)]
    (hWV : W ≤ V) (hVU : V ≤ U) (u : F → F ⧸ W → ZMod p) :
    cosetPushforward p hVU (cosetPushforward p hWV u) = cosetPushforward p (hWV.trans hVU) u := by
  classical
  let _ : Fintype (F ⧸ W) := Fintype.ofFinite _
  let _ : Fintype (F ⧸ V) := Fintype.ofFinite _
  funext g q
  rw [cosetPushforward_eq_sum_fiber, cosetPushforward_eq_sum_fiber]
  simp only [cosetPushforward_eq_sum_fiber]
  have key : ∀ q'' : F ⧸ W, (∑ q' : F ⧸ V, if Subgroup.quotientMapOfLE hVU q' = q then
      (if Subgroup.quotientMapOfLE hWV q'' = q' then u g q'' else 0) else 0) =
      if Subgroup.quotientMapOfLE (hWV.trans hVU) q'' = q then u g q'' else 0 := by
    intro q''
    rw [Finset.sum_eq_single (Subgroup.quotientMapOfLE hWV q'')]
    · rw [quotientMapOfLE_quotientMapOfLE]
      split_ifs <;> simp_all
    · intro b _ hb
      split_ifs with h1 h2
      · exact absurd h2.symm hb
      · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc (∑ q' : F ⧸ V, if Subgroup.quotientMapOfLE hVU q' = q then
        (∑ q'' : F ⧸ W, if Subgroup.quotientMapOfLE hWV q'' = q' then u g q'' else 0) else 0)
      = ∑ q' : F ⧸ V, ∑ q'' : F ⧸ W, (if Subgroup.quotientMapOfLE hVU q' = q then
          (if Subgroup.quotientMapOfLE hWV q'' = q' then u g q'' else 0) else 0) := by
        refine Finset.sum_congr rfl fun q' _ => ?_
        by_cases hq : Subgroup.quotientMapOfLE hVU q' = q <;> simp [hq]
    _ = ∑ q'' : F ⧸ W, ∑ q' : F ⧸ V, (if Subgroup.quotientMapOfLE hVU q' = q then
          (if Subgroup.quotientMapOfLE hWV q'' = q' then u g q'' else 0) else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun q'' _ => key q''

theorem levelPush_smul {V U : Subgroup F} [Finite (F ⧸ V)] (hVU : V ≤ U) (s : ZMod p)
    (u : F → F ⧸ V → ZMod p) :
    cosetPushforward p hVU (fun g q => s * u g q) = fun g q => s * cosetPushforward p hVU u g q := by
  classical
  let _ : Fintype (F ⧸ V) := Fintype.ofFinite _
  funext g q
  rw [cosetPushforward_eq_sum_fiber, cosetPushforward_eq_sum_fiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  split_ifs <;> simp

theorem levelCrossed_smul {U : Subgroup F} [TopologicalSpace F] {u : F → F ⧸ U → ZMod p}
    (hu : isCosetCrossedMap p U u) (s : ZMod p) : isCosetCrossedMap p U (fun g q => s * u g q) := by
  refine ⟨fun q => (IsLocallyConstant.const s).mul (hu.1 q), fun g h => ?_⟩
  funext q
  simp only [hu.2 g h, Pi.add_apply]
  ring

theorem levelCrossed_linearCombination {U : Subgroup F} [TopologicalSpace F] {u v : F → F ⧸ U → ZMod p}
    (hu : isCosetCrossedMap p U u) (hv : isCosetCrossedMap p U v) (s t : ZMod p) :
    isCosetCrossedMap p U (fun g q => s * u g q + t * v g q) := by
  refine ⟨fun q => ?_, fun g h => ?_⟩
  · exact ((IsLocallyConstant.const s).mul (hu.1 q)).add ((IsLocallyConstant.const t).mul (hv.1 q))
  · funext q
    simp only [hu.2 g h, hv.2 g h, Pi.add_apply]
    ring
end push

section sel
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

abbrev openIntermediateSubgroups (c : F) (U0 : Subgroup F) : Type :=
  {U : Subgroup F // IsOpen (U : Set F) ∧ Cyc c ≤ U ∧ U ≤ U0}

instance codirectedOpenIntermediateSubgroups (c : F) (U0 : Subgroup F) : IsCodirectedOrder (openIntermediateSubgroups c U0) :=
  ⟨fun a b => ⟨⟨a.1 ⊓ b.1, by rw [Subgroup.coe_inf]; exact a.2.1.inter b.2.1,
    le_inf a.2.2.1 b.2.2.1, inf_le_left.trans a.2.2.2⟩, (show a.1 ⊓ b.1 ≤ a.1 from inf_le_left),
    (show a.1 ⊓ b.1 ≤ b.1 from inf_le_right)⟩⟩

def crossedMapsNonzeroClass (ℓ : Subgroup F → F → ℤ_[p]) (U : Subgroup F) : Set (F → F ⧸ U → ZMod p) :=
  {w | isCosetCrossedMap p U w ∧ ∃ s : ZMod p, s ≠ 0 ∧
    ∀ h ∈ U, w h ((1 : F) : F ⧸ U) = s * PadicInt.toZMod (ℓ U h)}

def crossedMapsInverseSystem [CompactSpace F] (c : F) (U0 : Subgroup F) (ℓ : Subgroup F → F → ℤ_[p])
    (hmap : ∀ (j j' : openIntermediateSubgroups c U0) (h : j.1 ≤ j'.1) (w : F → F ⧸ j.1 → ZMod p),
      w ∈ crossedMapsNonzeroClass p ℓ j.1 → cosetPushforward p h w ∈ crossedMapsNonzeroClass p ℓ j'.1) :
    openIntermediateSubgroups c U0 ⥤ Type where
  obj j := ↥(crossedMapsNonzeroClass p ℓ j.1)
  map {j j'} f := TypeCat.ofHom fun w => ⟨cosetPushforward p (leOfHom f) w.1, hmap j j' (leOfHom f) w.1 w.2⟩
  map_id j := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    rw [types_id_apply]
    apply Subtype.ext
    have : Finite (F ⧸ j.1) := Subgroup.quotient_finite_of_isOpen j.1 j.2.1
    exact levelPush_refl p w.1
  map_comp {j j' j''} f f' := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    rw [types_comp_apply]
    apply Subtype.ext
    have : Finite (F ⧸ j.1) := Subgroup.quotient_finite_of_isOpen j.1 j.2.1
    have : Finite (F ⧸ j'.1) := Subgroup.quotient_finite_of_isOpen j'.1 j'.2.1
    exact (levelPush_trans p (leOfHom f) (leOfHom f') w.1).symm
end sel

theorem compatibleLevelsNonzeroClass_holds : compatibleLevelsNonzeroClass p := by
  intro F _ _ _ _ _ _ hP hSurf c U0 hU0 hcU0 hχ
  obtain ⟨χ, hχ, hχc⟩ := hχ
  classical
  have hc : ∀ U : Subgroup F, Cyc c ≤ U → c ∈ U := fun U h =>
    h (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c))
  have hsys : ∀ U : Subgroup F, ∃ (l : F → ℤ_[p]), IsOpen (U : Set F) → Cyc c ≤ U →
      ∃ (g : ℕ) (a b : Fin g → U), SurfSys p U g a b ∧ IsHom p U l ∧
        ∀ l', IsHom p U l' → om p a b l l' = l' c := by
    intro U
    by_cases hU : IsOpen (U : Set F) ∧ Cyc c ≤ U
    · obtain ⟨g, a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSurf U hU.1
      obtain ⟨l, hl, hd⟩ := exists_surfaceForm_eq_eval p hS (hc U hU.2)
      exact ⟨l, fun _ _ => ⟨g, a, b, hS, hl, hd⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hU⟩
  choose ℓ hℓ using hsys
  have hZ : ∀ U : Subgroup F, IsOpen (U : Set F) → Cyc c ≤ U →
      isLocallyConstantHomOn p U (fun x => PadicInt.toZMod (ℓ U x)) := by
    intro U hU hcU
    obtain ⟨g, a, b, hS, hl, hd⟩ := hℓ U hU hcU
    refine ⟨(isLocallyConstant_toZMod₂ p).comp_continuous hl.1.domRestrict, fun x hx y hy => ?_⟩
    show PadicInt.toZMod (ℓ U (x * y)) = PadicInt.toZMod (ℓ U x) + PadicInt.toZMod (ℓ U y)
    rw [hl.2 x hx y hy, map_add]
  have hne : ∀ U : Subgroup F, IsOpen (U : Set F) → Cyc c ≤ U →
      ∃ e, isCosetCrossedMap p U e ∧ ∀ h ∈ U, e h ((1 : F) : F ⧸ U) = PadicInt.toZMod (ℓ U h) := by
    intro U hU hcU
    exact (shapiroModP_holds (p := p) F U hU).2.2 _ (hZ U hU hcU)
  have hTne : ∀ U : Subgroup F, IsOpen (U : Set F) → Cyc c ≤ U → (crossedMapsNonzeroClass p ℓ U).Nonempty := by
    intro U hU hcU
    obtain ⟨e, he, he1⟩ := hne U hU hcU
    exact ⟨e, he, 1, one_ne_zero, fun h hh => by rw [he1 h hh, one_mul]⟩
  have hTfin : ∀ U : Subgroup F, IsOpen (U : Set F) → Cyc c ≤ U → (crossedMapsNonzeroClass p ℓ U).Finite := by
    intro U hU hcU
    have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
    obtain ⟨e, he, he1⟩ := hne U hU hcU
    refine (Set.finite_range (fun sφ : ZMod p × (F ⧸ U → ZMod p) =>
      fun (g : F) (q : F ⧸ U) => sφ.1 * e g q + (sφ.2 (g⁻¹ • q) - sφ.2 q))).subset ?_
    rintro w ⟨hw, s, -, hws⟩
    have hu := levelCrossed_linearCombination p hw he 1 (-s)
    have hcob := ((shapiroModP_holds (p := p) F U hU).2.1 _ hu).2 (fun h hh => by
      show 1 * w h ((1 : F) : F ⧸ U) + -s * e h ((1 : F) : F ⧸ U) = 0
      rw [hws h hh, he1 h hh]
      ring)
    obtain ⟨φ, hφ⟩ := hcob
    refine ⟨(s, φ), ?_⟩
    funext g q
    have h2 : 1 * w g q + -s * e g q = φ (g⁻¹ • q) - φ q := congrFun (hφ g) q
    show s * e g q + (φ (g⁻¹ • q) - φ q) = w g q
    linear_combination -h2
  have hmap : ∀ (j j' : openIntermediateSubgroups c U0) (h : j.1 ≤ j'.1) (w : F → F ⧸ j.1 → ZMod p),
      w ∈ crossedMapsNonzeroClass p ℓ j.1 → cosetPushforward p h w ∈ crossedMapsNonzeroClass p ℓ j'.1 := by
    rintro ⟨V, hV, hcV, hVU0⟩ ⟨U, hU, hcU, hUU0⟩ hVU w ⟨hw, s, hs, hws⟩
    change V ≤ U at hVU
    have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨gV, aV, bV, hSV, hlV, hdV⟩ := hℓ V hV hcV
    obtain ⟨gU, aU, bU, hSU, hlU, hdU⟩ := hℓ U hU hcU
    obtain ⟨s', hs', htr⟩ := transferDualClassUnitMul_holds p F hP U V hVU hV gU gV aU bU aV bV hSU hSV c (hc V hcV)
      (ℓ U) (ℓ V) hlU hlV hdU hdV
    let w₁ : F → F ⧸ V → ZMod p := fun g q => s⁻¹ * w g q
    have hw₁ : isCosetCrossedMap p V w₁ := levelCrossed_smul p hw s⁻¹
    let ϕ : V.subgroupOf U →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun x => Multiplicative.ofAdd (PadicInt.toZMod (ℓ V ((x : U) : F))))
        (fun x y => by
          have hx : ((x : U) : F) ∈ V := Subgroup.mem_subgroupOf.mp x.2
          have hy : ((y : U) : F) ∈ V := Subgroup.mem_subgroupOf.mp y.2
          show Multiplicative.ofAdd (PadicInt.toZMod (ℓ V (((x : U) : F) * ((y : U) : F)))) = _
          rw [hlV.2 _ hx _ hy, map_add, ofAdd_add])
    have hϕ : ∀ x : V.subgroupOf U, Multiplicative.toAdd (ϕ x) = w₁ ((x : U) : F) ((1 : F) : F ⧸ V) := by
      intro x
      have hx : ((x : U) : F) ∈ V := Subgroup.mem_subgroupOf.mp x.2
      show PadicInt.toZMod (ℓ V ((x : U) : F)) = s⁻¹ * w ((x : U) : F) ((1 : F) : F ⧸ V)
      rw [hws _ hx, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    have hϕ' : ∀ x : V.subgroupOf U, Multiplicative.toAdd (ϕ x) = PadicInt.toZMod (ℓ V ((x : U) : F)) :=
      fun x => rfl
    have hpush := (shapiroTransfer_holds (p := p) F V U hVU hV w₁ hw₁).2 ϕ hϕ
    have hweq : w = fun g q => s * w₁ g q := by
      funext g q
      show w g q = s * (s⁻¹ * w g q)
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    refine ⟨(shapiroTransfer_holds (p := p) F V U hVU hV w hw).1, s * s', mul_ne_zero hs hs', fun h hh => ?_⟩
    rw [hweq, levelPush_smul p hVU s w₁]
    show s * cosetPushforward p hVU w₁ h ((1 : F) : F ⧸ U) = _
    rw [hpush ⟨h, hh⟩, htr ϕ hϕ' ⟨h, hh⟩, mul_assoc]
  let Fn := crossedMapsInverseSystem p c U0 ℓ hmap
  have hFin : ∀ j : openIntermediateSubgroups c U0, Finite (Fn.obj j) := fun j =>
    (hTfin j.1 j.2.1 j.2.2.1).to_subtype
  have hNe : ∀ j : openIntermediateSubgroups c U0, Nonempty (Fn.obj j) := fun j =>
    (hTne j.1 j.2.1 j.2.2.1).to_subtype
  obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_cofiltered_system Fn
  have hnz : ∃ h ∈ U0, PadicInt.toZMod (ℓ U0 h) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨g, a, b, hS, hl, hd⟩ := hℓ U0 hU0 hcU0
    obtain ⟨M, hM, hMe⟩ := exists_padicHom_lift_of_homP p hS hχ
    have e := congrArg PadicInt.toZMod (hd M hM)
    have hL : PadicInt.toZMod (om p a b (ℓ U0) M) = 0 := by
      unfold om
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_sub, map_mul, map_mul, hall _ (a i).2, hall _ (b i).2]
      ring
    rw [hL, hMe c (hc U0 hcU0)] at e
    exact hχc e.symm
  obtain ⟨h0, hh0, hnz0⟩ := hnz
  refine ⟨fun U => if hU : IsOpen (U : Set F) ∧ Cyc c ≤ U ∧ U ≤ U0 then
    (sec ⟨U, hU⟩ : ↥(crossedMapsNonzeroClass p ℓ U)).1 else 0, ?_, ?_, ?_⟩
  · intro U hU hcU hUU0
    simp only [dif_pos (And.intro hU (And.intro hcU hUU0))]
    exact (sec ⟨U, hU, hcU, hUU0⟩).2.1
  · intro U V hVU hV hcV hUU0
    have hU : IsOpen (U : Set F) := Subgroup.isOpen_mono hVU hV
    simp only [dif_pos (And.intro hV (And.intro hcV (hVU.trans hUU0))),
      dif_pos (And.intro hU (And.intro (hcV.trans hVU) hUU0))]
    exact congrArg Subtype.val (hsec (homOfLE (show (⟨V, hV, hcV, hVU.trans hUU0⟩ :
      openIntermediateSubgroups c U0) ≤ ⟨U, hU, hcV.trans hVU, hUU0⟩ from hVU)))
  · refine ⟨h0, hh0, ?_⟩
    simp only [dif_pos (And.intro hU0 (And.intro hcU0 (le_refl U0)))]
    obtain ⟨-, s, hs, hws⟩ := (sec ⟨U0, hU0, hcU0, le_refl U0⟩).2
    rw [hws h0 hh0]
    exact mul_ne_zero hs hnz0
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
