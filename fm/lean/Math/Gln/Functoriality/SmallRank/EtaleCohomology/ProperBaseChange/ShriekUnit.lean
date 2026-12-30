import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.assoc0_c3 {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)

theorem isGE_of_isZero_c3 {K : D Λ X} (h : IsZero K) (a : ℤ) : K.IsGE a :=
  (DerivedCategory.TStructure.t).isGE_of_isZero h a

theorem isZero_derivedEtalePullback_of_geometricPoint {f : X ⟶ Y} {K : D Λ Y} (h : ∀ x : GPt X, x.Small → IsZero ((derivedEtalePullback Λ (x.x ≫ f)).obj K)) :
    IsZero ((derivedEtalePullback Λ f).obj K) :=
  isZero_of_small _ fun x hx => (h x hx).of_iso ((derivedPullbackCompIso Λ x.x f _ rfl).app K)

theorem DerivedArrowOver.IsExt0.bdd_c3 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    (hK : Bdd K) : Bdd L := by
  obtain ⟨a, ha⟩ := hK
  refine ⟨a, isGE_of_small _ a fun x _ => ?_⟩
  by_cases hx : x.pt ∈ Set.range j
  · obtain ⟨m, hm⟩ := factor_of_pt_c3 x.x j hx
    obtain ⟨α, hα⟩ := h.1.ex_c3 (m := 0) (k := 0) hm (by omega) (DerivedArrowOver.cartesianArrow x.x L)
    have : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp hm (by omega) (hα ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) h.1
    exact IsCartesianOfDegree.isGE this a a (by omega)
  · exact isGE_of_isZero_c3 (h.2 x hx) a

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.sub_comp_c3 {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ φ' : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg : X ⟶ Z} (h : f ≫ g = fg) (hk : n + m = k) :
    (φ - φ').comp ψ fg k h hk = φ.comp ψ fg k h hk - φ'.comp ψ fg k h hk := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.add_comp, sub_add_cancel]

theorem coh_of_splitting_c3 {V : SmallScheme₂} {ι : Type} [Fintype ι] [DecidableEq ι] {P : D Λ V} {K : ι → D Λ V}
    (ιs : ∀ s, DerivedArrowOver (𝟙 V) 0 P (K s)) (γs : ∀ s, DerivedArrowOver (𝟙 V) 0 (K s) P)
    (hd : ∀ s, (γs s).comp (ιs s) (𝟙 V) 0 = DerivedArrowOver.id (K s))
    (ho : ∀ s s', s ≠ s' → (γs s').comp (ιs s) (𝟙 V) 0 = 0)
    (hJ : ∀ x : DerivedArrowOver (𝟙 V) 0 P P, (∀ s, x.comp (ιs s) (𝟙 V) 0 = 0) → x = 0) (n : ℤ) :
    Function.Bijective fun (d : EtaleHypercohomology P n) (s : ι) => (γs s).act d n := by
  have hsum : ∑ s, (ιs s).comp (γs s) (𝟙 V) 0 = DerivedArrowOver.id P := by
    rw [← sub_eq_zero]
    refine hJ _ fun s0 => ?_
    rw [DerivedArrowOver.sub_comp_c3, DerivedArrowOver.sum_comp_c3, DerivedArrowOver.id_comp, Finset.sum_eq_single s0]
    · rw [DerivedArrowOver.assoc0_c3 _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hd, DerivedArrowOver.comp_id, sub_self]
    · intro s _ hs
      rw [DerivedArrowOver.assoc0_c3 _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), ho s0 s (Ne.symm hs),
        DerivedArrowOver.comp_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have key : ∀ d : EtaleHypercohomology P n, d = ∑ s, (ιs s).act ((γs s).act d n) n := fun d => by
    conv_lhs => rw [← DerivedArrowOver.id_act_c3 d, ← hsum]
    rw [DerivedArrowOver.sum_act_c3 _ _ _ (by omega)]
    exact Finset.sum_congr rfl fun s _ =>
      (DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.comp_id _) (by omega) (by omega) (by omega)).symm
  constructor
  · intro d d' hdd
    rw [key d, key d']
    exact Finset.sum_congr rfl fun s _ => by
      have h := congrFun hdd s
      exact congrArg (fun c => (ιs s).act c n) h
  · intro c
    refine ⟨∑ s, (ιs s).act (c s) n, funext fun s' => ?_⟩
    beta_reduce
    rw [DerivedArrowOver.act_sum_c3 _ _ _ (by omega), Finset.sum_eq_single s']
    · rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.comp_id _) (by omega) (by omega) (by omega), hd,
        DerivedArrowOver.id_act_c3]
    · intro s _ hs
      rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.comp_id _) (by omega) (by omega) (by omega),
        ho s s' hs, DerivedArrowOver.zero_act_c3]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem cart_naturality {f : X ⟶ Y} {L₀ L : D Λ Y} (x : ShiftedHom L₀ L 0) :
    (DerivedArrowOver.ofD (x.map (derivedEtalePullback Λ f))).comp (DerivedArrowOver.cartesianArrow f L₀) f 0 = (DerivedArrowOver.cartesianArrow f L).comp (DerivedArrowOver.ofD x) f 0 :=
  DerivedArrowOver.ext_c3 (by rw [DerivedArrowOver.ofD_comp_hom, DerivedArrowOver.comp_ofD_hom, DerivedArrowOver.cart_hom_eq_mk_id, DerivedArrowOver.cart_hom_eq_mk_id, ShiftedHom.mk₀_id_comp,
    ShiftedHom.comp_mk₀_id])

theorem eq_zero_of_shriek_adjunct_eq_zero {h : X ⟶ Y} {B : D Λ X} {L₀ R : D Λ Y} {η₀ : B ⟶ (derivedEtalePullback Λ h).obj L₀} (hη₀ : IsEtaleShriek η₀)
    (y : DerivedArrowOver (𝟙 Y) 0 R L₀) (yU : DerivedArrowOver (𝟙 X) 0 ((derivedEtalePullback Λ h).obj R) ((derivedEtalePullback Λ h).obj L₀))
    (hyU : yU.comp (DerivedArrowOver.cartesianArrow h L₀) h 0 = (DerivedArrowOver.cartesianArrow h R).comp y h 0) (hz : yU.comp (DerivedArrowOver.ofD₀ η₀) (𝟙 X) 0 = 0) :
    y = 0 := by
  obtain ⟨y', hy'⟩ := (DerivedArrowOver.ofDEquiv R L₀ 0).surjective y
  change DerivedArrowOver.ofD y' = y at hy'
  subst hy'
  have e1 : yU = DerivedArrowOver.ofD (y'.map (derivedEtalePullback Λ h)) :=
    (DerivedArrowOver.cart_isCartesianOfDegree h L₀).inj_c3 (m := 0) (k := 0) (Category.id_comp h) (by omega) (hyU.trans (cart_naturality y').symm)
  subst e1
  change (DerivedArrowOver.ofD (y'.map (derivedEtalePullback Λ h))).comp (DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl η₀)) (𝟙 X) 0 = 0 at hz
  rw [DerivedArrowOver.ofD_comp] at hz
  have h2 : (ShiftedHom.mk₀ 0 rfl η₀).comp (y'.map (derivedEtalePullback Λ h)) (add_zero 0) =
      (ShiftedHom.mk₀ 0 rfl η₀).comp ((0 : ShiftedHom L₀ R (0 : ℤ)).map (derivedEtalePullback Λ h)) (add_zero 0) := by
    rw [ShiftedHom.map_zero, ShiftedHom.comp_zero]
    exact (DerivedArrowOver.ofDEquiv _ _ 0).injective (hz.trans (map_zero (DerivedArrowOver.ofDEquiv _ _ 0)).symm)
  rw [(hη₀ 0 R).1 h2]
  exact map_zero (DerivedArrowOver.ofDEquiv _ _ 0)

end EtaleCohomologyTheory
end
end
