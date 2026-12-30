import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.RestrictedProductSums
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.LocalSeries
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)

abbrev LocalLevelQuotient (w : RamanujanSelberg.Pl K) : Type := GL (Fin N) (w.adicCompletion K) ⧸ Λ.J w

def o (w : RamanujanSelberg.Pl K) : LocalLevelQuotient Λ w := ((1 : GL (Fin N) (w.adicCompletion K)) : LocalLevelQuotient Λ w)

theorem mk_eq_o {w : RamanujanSelberg.Pl K} (g : GL (Fin N) (w.adicCompletion K)) : (g : LocalLevelQuotient Λ w) = o Λ w ↔ g ∈ Λ.J w := by
  rw [o, QuotientGroup.eq, mul_one, inv_mem_iff]

def θ (g : FiniteAdelicGeneralLinear₂ K N) : ∀ w, LocalLevelQuotient Λ w := fun w => (cpt w g : LocalLevelQuotient Λ w)

theorem norm_det_eq_one_of_mem_KO₂ {w : RamanujanSelberg.Pl K} {g : GL (Fin N) (w.adicCompletion K)} (h : g ∈ RamanujanSelberg.KO w N) : ‖g.val.det‖ = 1 :=
  SymplecticTransfer.norm_det_integralGLSubgroup ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).1 h)

theorem norm_det_eq_one_of_mem_J {w : RamanujanSelberg.Pl K} {g : GL (Fin N) (w.adicCompletion K)} (h : g ∈ Λ.J w) : ‖g.val.det‖ = 1 :=
  norm_det_eq_one_of_mem_KO₂ ((Λ.le w).2 ((Λ.le w).1 h))

theorem eventually_cofinite_component_mem_integralGL (g : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w in cofinite, cpt w g ∈ RamanujanSelberg.KO w N := by
  simp only [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g

theorem glue (y : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K)) (h : ∀ᶠ w in cofinite, y w ∈ RamanujanSelberg.KO w N) :
    ∃ g : FiniteAdelicGeneralLinear₂ K N, ∀ w, cpt w g = y w := by
  simp only [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h; exact SimpleTraceFormula.Soft.exists_finiteAdelicGL_component_eq y h

theorem θ_eq_iff (g h : FiniteAdelicGeneralLinear₂ K N) : θ Λ g = θ Λ h ↔ g⁻¹ * h ∈ X.U := by
  rw [Λ.mem, funext_iff]
  refine forall_congr' fun w => ?_
  simp only [θ, map_mul, map_inv]
  exact QuotientGroup.eq

theorem θ_mk_out (g : FiniteAdelicGeneralLinear₂ K N) : θ Λ (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out = θ Λ g := by
  rw [θ_eq_iff, ← QuotientGroup.eq, QuotientGroup.out_eq']

theorem quot_ext (a b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (h : θ Λ a.out = θ Λ b.out) : a = b := by
  rw [θ_eq_iff, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h; exact h

theorem θ_fin (g : FiniteAdelicGeneralLinear₂ K N) : {w | θ Λ g w ≠ o Λ w}.Finite := by
  refine ((Λ.S.finite_toSet).union (Filter.eventually_cofinite.1 (eventually_cofinite_component_mem_integralGL g))).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at h
  apply hw
  show ((cpt w g : _) : LocalLevelQuotient Λ w) = o Λ w
  rw [mk_eq_o, Λ.max w h.1]; exact h.2

theorem θ_surj (x : ∀ w, LocalLevelQuotient Λ w) (hx : {w | x w ≠ o Λ w}.Finite) : ∃ g : FiniteAdelicGeneralLinear₂ K N, θ Λ g = x := by
  let y : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K) := fun w => if x w = o Λ w then 1 else (x w).out
  obtain ⟨g, hg⟩ := glue y (by
    refine Filter.eventually_cofinite.2 (hx.subset ?_)
    intro w hw; by_contra h; apply hw
    simp only [Set.mem_ofPred_eq, not_not] at h
    simp only [y, h, if_true]; exact one_mem _)
  refine ⟨g, funext fun w => ?_⟩
  simp only [θ, hg, y]
  split_ifs with h
  · rw [h]; rfl
  · exact QuotientGroup.out_eq' _

def lift (x : ∀ w, LocalLevelQuotient Λ w) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U :=
  if hx : {w | x w ≠ o Λ w}.Finite then ((θ_surj Λ x hx).choose : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) else ((1 : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)

theorem θ_lift (x : ∀ w, LocalLevelQuotient Λ w) (hx : {w | x w ≠ o Λ w}.Finite) : θ Λ (lift Λ x).out = x := by
  rw [lift, dif_pos hx, θ_mk_out]; exact (θ_surj Λ x hx).choose_spec

abbrev PlaceOutsideS : Type := {w : RamanujanSelberg.Pl K // w ∉ Λ.S}
def oo : ∀ j : PlaceOutsideS Λ, LocalLevelQuotient Λ j.1 := fun j => o Λ j.1

def Θ (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : (∀ w : Λ.S, LocalLevelQuotient Λ w.1) × FinitelySupportedFamilies (oo Λ) :=
  (fun w => θ Λ a.out w.1, ⟨fun j => θ Λ a.out j.1,
    (θ_fin Λ a.out).preimage (Subtype.val_injective.injOn)⟩)

theorem Θ_bij : Function.Bijective (Θ Λ) := by
  constructor
  · intro a b h
    apply quot_ext Λ
    funext w
    by_cases hw : w ∈ Λ.S
    · exact congrFun (congrArg Prod.fst h) ⟨w, hw⟩
    · exact congrFun (congrArg (fun p => p.2.1) h) ⟨w, hw⟩
  · rintro ⟨z, x⟩
    let full : ∀ w, LocalLevelQuotient Λ w := fun w => if h : w ∈ Λ.S then z ⟨w, h⟩ else x.1 ⟨w, h⟩
    have hfin : {w | full w ≠ o Λ w}.Finite := by
      refine ((Λ.S.finite_toSet).union (x.2.image Subtype.val)).subset ?_
      intro w hw
      by_cases h : w ∈ Λ.S
      · exact Or.inl h
      · refine Or.inr ⟨⟨w, h⟩, ?_, rfl⟩
        simp only [Set.mem_ofPred_eq, full, dif_neg h] at hw
        exact hw
    refine ⟨lift Λ full, ?_⟩
    have := θ_lift Λ full hfin
    refine Prod.ext (funext fun w => ?_) (Subtype.ext (funext fun j => ?_))
    · show θ Λ (lift Λ full).out w.1 = z w
      rw [this]; simp [full, w.2]
    · show θ Λ (lift Λ full).out j.1 = x.1 j
      rw [this]; simp [full, j.2]

theorem split (φ : ∀ w, LocalLevelQuotient Λ w → ℂ) (h1 : ∀ w ∉ Λ.S, φ w (o Λ w) = 1) (g : FiniteAdelicGeneralLinear₂ K N) :
    ∏ᶠ w, φ w (θ Λ g w) = (∏ w : Λ.S, φ w.1 (θ Λ g w.1)) * ∏ᶠ j : PlaceOutsideS Λ, φ j.1 (θ Λ g j.1) := by
  have hfin : (Function.mulSupport fun w => φ w (θ Λ g w)).Finite :=
    ((θ_fin Λ g).union Λ.S.finite_toSet).subset (fun w hw => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at h
      apply hw; show φ w (θ Λ g w) = 1; rw [h.1]; exact h1 w h.2)
  rw [← finprod_mem_univ, ← Set.union_compl_self (Λ.S : Set (RamanujanSelberg.Pl K)),
    finprod_mem_union' disjoint_compl_right (hfin.subset Set.inter_subset_right)
      (hfin.subset Set.inter_subset_right),
    finprod_mem_coe_finset]
  congr 1
  · exact (Finset.prod_coe_sort Λ.S (fun w => φ w (θ Λ g w))).symm
  · exact (finprod_subtype_eq_finprod_cond (f := fun w => φ w (θ Λ g w)) (fun w => w ∉ Λ.S)).symm

end ArtinGaloisProofs.z6eul
