import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.TensorComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Kunneth₂
open CategoryTheory MonoidalCategory Filter
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {P Q : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {t : ℤ} {u : StageRingProduct R}
  (su : Function.Surjective x)

def IsKappa (κ : (patchingFunctor x).obj P ⊗ (patchingFunctor x).obj Q ⟶ (patchingFunctor x).obj fun i => P i ⊗ Q i) : Prop :=
  ∀ ⦃a b n⦄, a + b = n → ∀ v w, (κ.f n).hom (tm n (toPatched x P a v) (toPatched x Q b w)) = toPatched x (fun i => P i ⊗ Q i) n fun i => tm n (v i) (w i)

include su

theorem of_map₂ (Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (a b n) (B : ∀ i : StageIndex₂, (P i).X a →ₗ[R i.1] (Q i).X b →ₗ[R i.1] (Z i).X n) :
    ∃ F : ((patchingFunctor x).obj P).X a →ₗ[A] ((patchingFunctor x).obj Q).X b →ₗ[A] ((patchingFunctor x).obj Z).X n,
      ∀ v w, F (toPatched x P a v) (toPatched x Q b w) = toPatched x Z n fun i => B i (v i) (w i) := by
  choose F e using fun v : ∀ i, (P i).X a => of_map x fun i => B i (v i)
  refine (of_lift (x := x) ⟨⟨F, ?_⟩, ?_⟩).imp fun G k v w => by rw [k]; exact e v w
  all_goals exact fun _ _ => LinearMap.ext ((of_surj su).forall.2 (by simp [e, of_add, of_smul]))

variable (P Q) in
theorem exists_kappa : ∃ κ, IsKappa (x := x) (P := P) (Q := Q) κ := by
  choose B hB using fun n b => of_map₂ su (fun i => P i ⊗ Q i) (n - b) b n fun _ => tm n
  choose F hF using fun n => tensorObj_exists_lift (B n)
  have e {a b n} (h : a + b = n) (v w) : F n (tm n (toPatched x P a v) (toPatched x Q b w)) = toPatched x (fun i => P i ⊗ Q i) n fun i => tm n (v i) (w i) := by
    obtain rfl := eq_sub_of_add_eq h
    rw [hF, hB]
  refine ⟨⟨fun n => ModuleCat.ofHom (F n), ?_⟩, @e⟩
  rintro n _ rfl
  refine ModuleCat.hom_ext (tensorObj_ext_tmul fun b => (of_surj su).forall.2 fun v => (of_surj su).forall.2 fun w => ?_)
  have h := sub_add_cancel n b
  change (((patchingFunctor x).obj fun i => P i ⊗ Q i).d n (n + 1)).hom (F n (tm n (toPatched x P (n - b) v) (toPatched x Q b w))) =
    F (n + 1) ((((patchingFunctor x).obj P ⊗ (patchingFunctor x).obj Q).d n (n + 1)).hom (tm n (toPatched x P (n - b) v) (toPatched x Q b w)))
  simp only [e h, d_of, tensorObj_d_tmul h, map_add, map_zsmul, of_add, of_zsmul]
  rw [e (by omega), e (by omega)]

theorem IsKappa.nat {κ} (h : IsKappa (x := x) κ) (f : ∀ i, P i ⟶ P i) (g : ∀ i, Q i ⟶ Q i) : κ ≫ pt x (fun i => f i ⊗ₘ g i) = (pt x f ⊗ₘ pt x g) ≫ κ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (tensorObj_ext_tmul fun b => (of_surj su).forall.2 fun v => (of_surj su).forall.2 fun w => ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, tensorHom_apply_tmul, pt_of, h (sub_add_cancel n b)]

omit su in
theorem htpy_right (P : ArtinAllFields.OperatorCalculus.Cx A) {Q : ArtinAllFields.OperatorCalculus.Cx A} {φ : Q ⟶ Q} {c : A} (h : Htpy (c • 𝟙 _) φ) : Htpy (c • 𝟙 _) (𝟙 P ⊗ₘ φ) := by
  simpa only [one_mul] using htpy_scalar ⟨.ofEq (one_smul A (𝟙 P))⟩ h

variable (ae : FactorsThroughGerm x) (aP : ∀ i, Above t (P i)) (aQ : ∀ i, Above t (Q i)) (fP : IsFin u P) (fQ : IsFin u Q)
include ae aP aQ fP fQ

theorem betti_tensor : (∃ r, Betti (x u) ((patchingFunctor x).obj P ⊗ (patchingFunctor x).obj Q) r) ∧ ∃ r, Betti (x u) ((patchingFunctor x).obj fun i => P i ⊗ Q i) r := by
  choose! k φ hφ r hr using fP
  choose! l ψ hψ s hs using fQ
  constructor <;> refine Classical.skolem (p := fun n r => ∃ k : ℕ, RankAt (.id A) (x u ^ k • 𝟙 _) n r) |>.1 fun n => ?_
  · exact ⟨_, k (n - t) + l (n - t), rank_iff.2 ⟨_, by rw [pow_add]; exact htpy_scalar (htpy_pt_of_eventually ae (hφ _)) (htpy_pt_of_eventually ae (hψ _)),
      rank_tensor (above_patF su aP) (above_patF su aQ) (fun j m => fac_pt_of_surjective su (hr (n - t) j m)) fun j m => fac_pt_of_surjective su (hs (n - t) j m)⟩⟩
  · exact ⟨_, k (n - t) + l (n - t), rank_iff.2 ⟨pt x fun i => φ (n - t) i ⊗ₘ ψ (n - t) i,
      htpy_pt_of_eventually ae (((hφ (n - t)).and (hψ (n - t))).mono fun i h => by rw [pow_add]; exact htpy_scalar h.1 h.2),
      fac_pt_of_surjective su fun i => rank_tensor (aP i) (aQ i) (hr (n - t) · · i) (hs (n - t) · · i)⟩⟩

theorem IsKappa.cone {κ} (h : IsKappa (x := x) (P := P) (Q := Q) κ) : Betti (x u) (CochainComplex.mappingCone κ) 0 := by
  obtain ⟨⟨_, B⟩, _, B'⟩ := betti_tensor su ae aP aQ fP fQ
  refine cone_zero B B' ((above_patF su aP).tensor (above_patF su aQ)) (above_patF su fun i => (aP i).tensor (aQ i)) fun J => ?_
  obtain ⟨k, φ, hφ, fin⟩ := fQ (J - t)
  refine ⟨k, _, _, htpy_right _ (htpy_pt_of_eventually ae hφ), htpy_pt_of_eventually ae (hφ.mono fun i => htpy_right (P i)), fun n le => ?_⟩
  choose! r s y e using fin
  choose F F₁ F₀ using fun b l (i : StageIndex₂) => exists_linear_tm_extend_zero (P := P i) (Q := Q i) (n := n) ((LinearMap.lsmul (R i.1) ((P i).X (n - b))).flip.compl₂ (s b i l))
  choose G hG using fun b l => of_map x (F b l)
  obtain ⟨L, hL⟩ : ∃ L : _ →ₗ[A] _, ∀ v, L (toPatched x (fun i => P i ⊗ Q i) n v) =
      ∑ b ∈ Finset.Icc (n - t) t, ∑ l, tm n (toPatched x P _ fun i => F b l i (v i)) (toPatched x Q b (y b · l)) :=
    ⟨∑ b ∈ Finset.Icc (n - t) t, ∑ l, (tm n).flip (toPatched x Q b (y b · l)) ∘ₗ G b l, by simp [hG]⟩
  have ge {b} (m : b ∈ Finset.Icc (n - t) t) : b ≥ J - t := by have := Finset.mem_Icc.1 m; omega
  refine ⟨L, LinearMap.congr_fun (f := L ∘ₗ (κ.f n).hom) ((above_patF su aP).ext (above_patF su aQ) fun b m =>
    (of_surj su).forall.2 fun v => (of_surj su).forall.2 fun w => ?_), (of_surj su).forall.2 fun v => ?_⟩
  · rw [LinearMap.comp_apply, h (sub_add_cancel n b), hL, tensorHom_apply_tmul, Finset.sum_eq_single_of_mem b m fun c _ ne => by simp [F₀ _ _ _ _ ne, of_zero]]
    simp [F₁, pt_of, e b (ge m), of_sum, of_smul]
  · simp only [hL, map_sum, fun b => h (sub_add_cancel n b), ← of_sum, pt_of]
    refine congrArg _ (funext fun i => ?_)
    rw [← (aP i).ext (aQ i) (f := ∑ b ∈ Finset.Icc (n - t) t, ∑ l, (tm n).flip (y b i l) ∘ₗ F b l i) (g := ((𝟙 _ ⊗ₘ φ i).f n).hom) fun b m v w => ?_]
    · simp
    rw [LinearMap.sum_apply, tensorHom_apply_tmul, Finset.sum_eq_single_of_mem b m fun c _ ne => by simp [F₀ _ _ _ _ ne]]
    simp [F₁, e b (ge m)]

end ArtinAllFields.EF.Sh.Kunneth₂
