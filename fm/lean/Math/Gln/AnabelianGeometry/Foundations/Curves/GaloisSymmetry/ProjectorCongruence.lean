import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ)

theorem cover_matrixAction_annihilation [Fintype (ScalingSubgroup X Kt yt ht)] (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (κ n : ℕ) (E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.A (κ + 1)))
    (Is' : Set (ScalingGaloisElements X Kt yt ht → Fin n → Wkk X om (κ + 1)))
    (hIs2 : ∀ m ∈ E', ∃ D : Polynomial (Wkk X om (κ + 1)), (∃ j, IsUnit (D.coeff j)) ∧
      (fun c => (D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y * m c) ∈
        AddSubmonoid.closure {z | ∃ i ∈ Is', ∃ a, z = groupRingAction X om Gt Kt yt ht act κ i a})
    (hdiv : ∀ D : Polynomial (Wkk X om (κ + 1)), (∃ j, IsUnit (D.coeff j)) →
      rd κ ((D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) ≠ 0) :
    ∀ κ₁, κ₁ ≤ κ + 1 → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) (ScalingSubgroup X Kt yt ht)),
      (∀ i ∈ {i : ScalingSubgroup X Kt yt ht → Fin n → WittRingOfSource X om | ∃ i' ∈ Is', ∀ g c,
          Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) (i g c) = i' (ScalingSubgroupEquiv X Kt yt ht g) c},
        ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) (ScalingSubgroup X Kt yt ht), ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
      ∀ m ∈ E', ∃ z : Fin n → Gt.A (κ + 1),
        phM Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph m =
          (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) ((p : WittRingOfSource X om) ^ κ₁)) • z := by
  intro κ₁ hκ₁ ph hph m hm
  obtain ⟨D, hDu, hDm⟩ := hIs2 m hm
  set e := (D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y with he
  have hefix : ∀ g : ScalingSubgroup X Kt yt ht, act (κ + 1) g.1 e = e :=
    act_eval_map_eq_self X om Gt Kt yt Fs ht ist b rd act hu hG κ D
  have hcl : ∀ v ∈ AddSubmonoid.closure {z | ∃ i ∈ Is', ∃ a, z = groupRingAction X om Gt Kt yt ht act κ i a},
      ∃ z : Fin n → Gt.toModel.A (κ + 1), phM Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph v =
        (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) ((p : WittRingOfSource X om) ^ κ₁)) • z := by
    intro v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i', hi', a, rfl⟩ := hv
      let i : ScalingSubgroup X Kt yt ht → Fin n → WittRingOfSource X om := fun g c =>
        Classical.choose (Ideal.Quotient.mk_surjective (i' (ScalingSubgroupEquiv X Kt yt ht g) c))
      have hii : ∀ g c, Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) (i g c) =
          i' (ScalingSubgroupEquiv X Kt yt ht g) c := fun g c =>
        Classical.choose_spec (Ideal.Quotient.mk_surjective (i' (ScalingSubgroupEquiv X Kt yt ht g) c))
      have e1 := modelSumAction_eq_groupRingAction X om Gt Kt yt ht act κ n i' i hii a
      choose zz hzz using hph i ⟨i', hi', hii⟩
      refine ⟨fun c => ModelMonoidAlgebraAction Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) (zz c) a, ?_⟩
      funext c
      have e2 := matrixAction_modelSumAction_key Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph i a c
      have e3 := (congrArg (fun Φ => ModelMonoidAlgebraAction Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) Φ a)
        (hzz c)).trans (modelMonoidAlgebraAction_smul Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) _ (zz c) a)
      exact (congrArg (fun v => phM Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph v c) e1.symm).trans
        (e2.trans e3)
    | zero => exact ⟨0, (monoidAlgebra_matrix_action_zero Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph).trans (smul_zero _).symm⟩
    | add v v' _ _ h1 h2 =>
      obtain ⟨z1, hz1⟩ := h1
      obtain ⟨z2, hz2⟩ := h2
      exact ⟨z1 + z2, (monoidAlgebra_matrix_action_add Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph v v').trans
        (by rw [hz1, hz2, smul_add])⟩
  obtain ⟨z, hz⟩ := hcl _ hDm
  have hc : ∀ c, ∃ c' : Gt.A (κ + 1),
      phM Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) ph m c = (p : Gt.A (κ + 1)) ^ κ₁ * c' := by
    intro c
    have a1 := (matrixAction_invariant_mul X om Gt Kt yt ht act (κ + 1) e hefix ph m c).symm.trans (congrFun hz c)
    have a2 := a1.trans (mk_smul_eq_algebraMap_mul X om Gt (κ + 1) _ (z c))
    rw [algebraMap_mk_prime_pow] at a2
    exact exists_eq_prime_pow_mul_of_red_ne_zero X om Gt Kt yt Fs ht ist b rd act hu hG κ e (hdiv D hDu) κ₁ hκ₁ _ _ a2
  choose c' hc' using hc
  refine ⟨c', ?_⟩
  funext c
  refine (hc' c).trans ?_
  rw [← algebraMap_mk_prime_pow X om Gt κ κ₁]
  exact (mk_smul_eq_algebraMap_mul X om Gt (κ + 1) _ (c' c)).symm

end

end Hzk
end G
end PadicSections
