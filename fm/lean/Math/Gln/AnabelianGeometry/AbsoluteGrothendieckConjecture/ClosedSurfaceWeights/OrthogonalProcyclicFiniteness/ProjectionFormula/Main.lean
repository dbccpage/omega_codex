import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.IndexPStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.CorestrictionTransitivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

theorem surfaceForm_congr_right {U : Subgroup F} {g : ℕ} (a b : Fin g → U) (l : F → ℤ_[p]) {f f' : F → ℤ_[p]}
    (h : ∀ x ∈ U, f x = f' x) : om p a b l f = om p a b l f' := by
  unfold om
  exact Finset.sum_congr rfl fun i _ => by rw [h _ (a i).2, h _ (b i).2]

theorem surfaceForm_mul_right {U : Subgroup F} {g : ℕ} (a b : Fin g → U) (l m : F → ℤ_[p]) (c : ℤ_[p]) :
    om p a b l (fun x => c * m x) = c * om p a b l m := by
  unfold om
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem padicHom_restrict_of_le {U W : Subgroup F} (hle : W ≤ U) {l : F → ℤ_[p]} (hl : IsHom p U l) : IsHom p W l :=
  ⟨hl.1.mono hle, fun x hx y hy => hl.2 x (hle hx) y (hle hy)⟩

end Grp

section Top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem projectionFormula_index_prime {U V : Subgroup F} (hU : IsOpen (U : Set F)) (hV : IsOpen (V : Set F))
    (hI : IsIndexPKernel p U V) {g g' : ℕ} (a b : Fin g → U) (a' b' : Fin g' → V) (hS : SurfSys p U g a b)
    (hS' : SurfSys p V g' a' b') :
    ∃ ε : ℤ_[p]ˣ, ∀ l m, IsHom p U l → IsHom p V m →
      om p a' b' l m = (ε : ℤ_[p]) * om p a b l (homCorestriction p U V m) := by
  classical
  obtain ⟨hle, ch, hchl, hsurj, hker⟩ := hI
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hV
  obtain ⟨a1, b1, hS1, hN, hom1⟩ := SurfaceNormalForm.surfaceSystemNormalForm_holds p F U g a b ch hchl hsurj hS
  obtain ⟨hN0, hN1, hN2⟩ := hN
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by have := hS.1; omega⟩
  have ha0 : ch (a1 0) = Multiplicative.ofAdd 1 := hN0 0 rfl
  have ha : ∀ i : Fin h, ch (a1 i.succ) = 1 := fun i => hN1 i.succ (by simp)
  have hA : ∀ k, ch (ssA p a1 k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPFirstFamily_zero, char_pow_eq_ofAdd_natCast ch (a1 0) ha0, ZMod.natCast_self, ofAdd_zero]
    · rw [indexPFirstFamily_succ, char_conjByPow, ha]
  have hB : ∀ k, ch (indexPSecondFamily p a1 b1 k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPSecondFamily_zero, hN2]
    · rw [indexPSecondFamily_succ, char_conjByPow, hN2]
  let A : Fin (p * h + 1) → V := fun k => ⟨ssA p a1 k, (hker _).2 (hA k)⟩
  let B : Fin (p * h + 1) → V := fun k => ⟨indexPSecondFamily p a1 b1 k, (hker _).2 (hB k)⟩
  have hrelE : (List.ofFn fun k => A k * B k * (A k)⁻¹ * (B k)⁻¹).prod = 1 := by
    apply Subgroup.inclusion_injective hle
    rw [map_list_prod, map_one, List.map_ofFn]
    rw [← prod_commutator_indexPFamilies_eq_one (p := p) a1 b1 hS1.2.1]
    rfl
  obtain ⟨y, hy⟩ := H2.surfaceForm_proportional p F V g' (p * h + 1) a' b' A B hS' hrelE
  obtain ⟨g2, a2, b2, hS2, hom2⟩ := SurfaceIndexP.surfaceStep_of_normalForm_of_normalized (p := p) (SurfaceNormalForm.surfaceSystemNormalForm_holds p) (SurfaceIndexP.normalizedSurfaceStep_holds (p := p))
    F U V (h + 1) a b hU ⟨hle, ch, hchl, hsurj, hker⟩ hS
  obtain ⟨z, hz⟩ := H2.surfaceForm_proportional p F V g2 g' a2 b2 a' b' hS2 hS'.2.1
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := H2.h2_dual_pair p hS
  have hcard := card_quotient_subgroupOf_eq_prime p ch hker hsurj
  have e1 : om p A B l0 m0 = om p a1 b1 l0 (homCorestriction p U V m0) :=
    surfaceForm_ker_eq_surfaceForm_homCorestriction p hker hsurj a1 b1 hS1.2.1 ha0 ha hN2 A B (fun k => rfl) (fun k => rfl) hl0
      (padicHom_restrict_of_le p hle hm0)
  have e2 : om p a1 b1 l0 (homCorestriction p U V m0) = p := by
    rw [surfaceForm_congr_right p a1 b1 l0 (f := homCorestriction p U V m0) (f' := fun x => (p : ℤ_[p]) * m0 x)
        (fun x hx => by
          have e := homCorestriction_res p hle hm0 ⟨x, hx⟩
          rw [hcard] at e
          exact e),
      surfaceForm_mul_right, hom1 l0 m0 hl0 hm0, h01, mul_one]
  have e3 : om p A B l0 m0 = y * (z * (p * om p a b l0 m0)) := by
    rw [hy l0 m0 (padicHom_restrict_of_le p hle hl0) (padicHom_restrict_of_le p hle hm0),
      hz l0 m0 (padicHom_restrict_of_le p hle hl0) (padicHom_restrict_of_le p hle hm0), hom2 l0 m0 hl0 hm0]
  have hyz : z * y = 1 := by
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [e1, e2, h01, mul_one] at e3
    have : (p : ℤ_[p]) * (z * y - 1) = 0 := by linear_combination -e3
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hp0
    · linear_combination h0
  refine ⟨Units.mkOfMulEqOne z y hyz, fun l m hl hm => ?_⟩
  have hcm : IsHom p U (homCorestriction p U V m) := homCorestriction_isHom p hV hm
  rw [Units.val_mkOfMulEqOne, ← hom1 l _ hl hcm,
    ← surfaceForm_ker_eq_surfaceForm_homCorestriction p hker hsurj a1 b1 hS1.2.1 ha0 ha hN2 A B (fun k => rfl) (fun k => rfl) hl hm,
    hy l m (padicHom_restrict_of_le p hle hl) hm, ← mul_assoc, hyz, one_mul]

theorem surfaceForm_eq_unit_mul_surfaceForm {W : Subgroup F} {g g' : ℕ} (a b : Fin g → W) (a' b' : Fin g' → W)
    (hS : SurfSys p W g a b) (hS' : SurfSys p W g' a' b') :
    ∃ ε : ℤ_[p]ˣ, ∀ l m, IsHom p W l → IsHom p W m → om p a' b' l m = (ε : ℤ_[p]) * om p a b l m := by
  obtain ⟨z, hz⟩ := H2.surfaceForm_proportional p F W g g' a b a' b' hS hS'.2.1
  obtain ⟨z', hz'⟩ := H2.surfaceForm_proportional p F W g' g a' b' a b hS' hS.2.1
  obtain ⟨l1, m1, hl1, hm1, h1⟩ := H2.h2_dual_pair p hS'
  have : z * z' = 1 := by
    have e := hz l1 m1 hl1 hm1
    rw [hz' l1 m1 hl1 hm1, h1, mul_one] at e
    linear_combination -e
  exact ⟨Units.mkOfMulEqOne z z' this, fun l m hl hm => by rw [Units.val_mkOfMulEqOne, hz l m hl hm]⟩

end Top

theorem intersectionProjectionFormula_holds : intersectionProjectionFormula p := by
  intro F _ _ _ _ _ _ hF U W hU hW hWU g g' a b a' b' hS hS'
  classical
  have : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have key : ∀ k, ∀ (U : Subgroup F) (g : ℕ) (a b : Fin g → U), IsOpen (U : Set F) → W ≤ U →
      SurfSys p U g a b → W.relIndex U = k →
      ∃ ε : ℤ_[p]ˣ, ∀ l m, IsHom p U l → IsHom p W m →
        om p a' b' l m = (ε : ℤ_[p]) * om p a b l (homCorestriction p U W m) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro U g a b hU hWU hS hk
      obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hW
      by_cases hUW : U ≤ W
      · have hEq : W = U := le_antisymm hWU hUW
        subst hEq
        obtain ⟨ε, hε⟩ := surfaceForm_eq_unit_mul_surfaceForm p a b a' b' hS hS'
        refine ⟨ε, fun l m hl hm => ?_⟩
        have hc : Fintype.card (W ⧸ W.subgroupOf W) = 1 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index, Subgroup.subgroupOf_self,
            Subgroup.index_top]
        rw [hε l m hl hm, surfaceForm_congr_right p a b l (f := homCorestriction p W W m) (f' := m) (fun x hx => by
          have e := homCorestriction_res p le_rfl hm ⟨x, hx⟩
          rw [hc, Nat.cast_one, one_mul] at e
          exact e)]
      · obtain ⟨V, hWV, hI, hr⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.exists_indexPKernel_ge_of_proper_open hF U W hW hWU hUW
        have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hWV hW
        obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hVo
        obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := V) hW
        obtain ⟨g2, a2, b2, hS2, -⟩ := SurfaceIndexP.surfaceStep_of_normalForm_of_normalized (p := p) (SurfaceNormalForm.surfaceSystemNormalForm_holds p) (SurfaceIndexP.normalizedSurfaceStep_holds (p := p))
          F U V g a b hU hI hS
        obtain ⟨ε1, hε1⟩ := projectionFormula_index_prime p hU hVo hI a b a2 b2 hS hS2
        have hlt : W.relIndex V < k := by
          have hmul := Subgroup.relIndex_mul_relIndex W V U hWV hI.1
          rw [hr] at hmul
          have h0 : W.relIndex U ≠ 0 := by
            intro h
            have hd := Subgroup.relIndex_dvd_index_of_le hWU
            rw [h, zero_dvd_iff] at hd
            exact Subgroup.FiniteIndex.index_ne_zero hd
          have hp2 := hp.out.two_le
          have hx : 0 < W.relIndex V := by
            rcases Nat.eq_zero_or_pos (W.relIndex V) with h | h
            · rw [h, zero_mul] at hmul; exact absurd hmul.symm h0
            · exact h
          rw [← hk, ← hmul]
          nlinarith
        obtain ⟨ε2, hε2⟩ := ih _ hlt V g2 a2 b2 hVo hWV hS2 rfl
        refine ⟨ε2 * ε1, fun l m hl hm => ?_⟩
        rw [hε2 l m (padicHom_restrict_of_le p hI.1 hl) hm, hε1 l _ hl (homCorestriction_isHom p hW hm),
          surfaceForm_congr_right p a b l (f' := homCorestriction p U W m) (fun x hx =>
            homCorestriction_trans_aux p hWV hI.1 hm ⟨x, hx⟩), Units.val_mul, mul_assoc]
  exact key _ U g a b hU hWU hS rfl

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
