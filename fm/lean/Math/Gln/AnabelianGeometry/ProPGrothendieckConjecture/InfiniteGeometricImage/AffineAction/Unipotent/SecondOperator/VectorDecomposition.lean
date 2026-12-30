import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.Matrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SurfaceGroupOuterActions.A
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open MulAut (conj)
open scoped Classical
theorem exists_subgroup_of_small_automorphisms {p : ℕ} [hp : Fact p.Prime] (Y : ClosedProPSurfaceGroup p) : ∃ G : Subgroup (MulAut Y.Q), (∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → k ∈ G) ∧ (∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) ∧ ∀ T, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Y.Q G := by
  have he := endomorphismsEquicontinuous_of_proP (proP_surfaceGroup Y) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have jt : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meK z.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have cp : IsCompactOverInner ((⊤ : Subgroup (meM Y.Q)ˣ).map meK) := ⟨by rintro _ ⟨y, rfl⟩; exact ⟨unitOfContinuousMulAut (conj y) (hasMultiplier_conj_one y).1 (continuous_inv_mulAut_of_t2 (hasMultiplier_conj_one y).1), trivial, rfl⟩,
    (meM Y.Q)ˣ, inferInstance, inferInstance, inferInstance, inferInstance, meK, jt, (MonoidHom.range_eq_map _).symm⟩
  have c2 := ((cg_holds p Y).2.2 _ cp).1
  have ag := (((cg_holds p Y).2.2 _ c2).2.1 inf_le_right).1
  exact ⟨(⊤ : Subgroup (meM Y.Q)ˣ).map meK ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}, fun k s => ⟨⟨unitOfContinuousMulAut k s.1 (continuous_inv_mulAut_of_t2 s.1), trivial, rfl⟩, Subgroup.subset_closure s⟩, fun k m => automorphism_condition_top_iff.2 (cg_cl.1 m.2), ag⟩
theorem fs_l1 {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (k : MulAut Q) : lw (p := p) (.single k 1) = lg k := funext fun f => by simp [lw]
theorem fs_mu {k I : Type} [Field k] [Fintype I] (μ : I → k) (P : k → Prop) {m : ℕ} (ej : Fin m ≃ {b // P (-μ b)}) :
    Finset.univ.val.map (fun i => -(Fin.cons 0 (fun i => μ (ej i).1) : Fin (m + 1) → k) i) = 0 ::ₘ (Finset.univ.val.map fun b => -μ b).filter P := by
  rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Fin.cons_zero, neg_zero, Finset.map_val, Multiset.map_map, Multiset.filter_map]
  change 0 ::ₘ _ = 0 ::ₘ Multiset.map (fun b => -μ b) (Multiset.filter (fun b => P (-μ b)) Finset.univ.val)
  rw [← Finset.filter_val, ← Finset.univ_val_map_subtype_val (fun b => P (-μ b)), Multiset.map_map, ← Multiset.map_univ_val_equiv ej, Multiset.map_map]
  rfl
theorem coeffs_eq_zero_of_column_relation {R I : Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I] {g Gi : Matrix I I R} (Gg : Gi * g = 1) (η : I → R) {m : ℕ} {ι : Fin m → I} (inj : Function.Injective ι) {a1 : I} (h1 : η a1 ≠ 0) (n1 : ∀ i, ι i ≠ a1)
    (x : Fin (m + 1) → R) (h : x 0 • (g *ᵥ η) + ∑ i : Fin m, x i.succ • (fun a => g a (ι i)) = 0) : ∀ i, x i = 0 := by
  have c : ∀ b, Gi *ᵥ (fun a => g a b) = fun a => (1 : Matrix I I R) a b := fun b => funext fun a => by rw [← Gg]; rfl
  have := congrArg (Gi *ᵥ ·) h
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec, Gg, one_mulVec, mulVec_zero, mulVec_sum, c] at this
  have x0 : x 0 = 0 := by
    have w := congrFun this a1
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_apply, Pi.zero_apply] at w
    rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (n1 i).symm, mul_zero], add_zero] at w
    exact (mul_eq_zero.1 w).resolve_right h1
  refine Fin.cases x0 fun j => ?_
  have w := congrFun this (ι j)
  simp only [x0, zero_smul, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_apply, Pi.zero_apply, inj.eq_iff] at w
  simpa using w
theorem eq_smul_add_sum_high_weight_columns {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] {g Gi : Matrix I I R} (gG : g * Gi = 1) (Hi : I → Prop) (η w : I → R) (lam : R) (h : ∀ a, ¬ Hi a → (Gi *ᵥ w) a = lam * η a) :
    w = lam • (g *ᵥ η) + ∑ b : {b // Hi b}, ((Gi *ᵥ w) b.1 - lam * η b.1) • fun a => g a b.1 := by
  have e : w = g *ᵥ (Gi *ᵥ w) := by rw [mulVec_mulVec, gG, one_mulVec]
  generalize Gi *ᵥ w = r at h e ⊢
  have s : ∑ b : {b // Hi b}, (r b.1 - lam * η b.1) • (fun a => g a b.1) = ∑ b, (r b - lam * η b) • fun a => g a b := by
    rw [← Fintype.sum_subtype_add_sum_subtype Hi fun b => (r b - lam * η b) • fun a => g a b, Finset.sum_eq_zero (s := (Finset.univ : Finset {b // ¬ Hi b})) fun b _ => by rw [h b.1 b.2, sub_self, zero_smul], add_zero]
  rw [s]
  conv_lhs => rw [e]
  ext a
  simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring
end ProPGrothendieck.SO.A.U
