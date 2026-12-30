import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.GlobalLift
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.PlaceRepresentatives
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section s3
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem over_mk {H : Subgroup G} {k l : ℕ} (hkl : k ≤ l) (σ σ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
    (h : ∀ g ∈ H, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkl)) σ' g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkl)) σ g) :
    Over H ((FiltrationIdeal₂ S 𝔟 k).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l))) σ'
      (push (Ideal.Quotient.mk ((FiltrationIdeal₂ S 𝔟 k).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l)))) σ) := by
  intro g hg
  have h1 := h g hg
  ext a b
  have := congrArg (fun X : GL (Fin p) _ => X.val a b) h1
  simp only [push, generalLinearGroup_map_val, Matrix.map_apply] at this ⊢
  apply (DoubleQuot.quotQuotEquivQuotOfLE (filtrationIdeal_antitone S 𝔟 hkl)).injective
  have e := quotQuotEquivQuot_comp_mk_eq_factor (filtrationIdeal_antitone S 𝔟 hkl)
  have e1 := congrArg (fun f : _ →+* _ => f ((σ' g).val a b)) e
  have e2 := congrArg (fun f : _ →+* _ => f ((σ g).val a b)) e
  simp only [RingHom.comp_apply] at e1 e2
  exact (e1.trans this).trans e2.symm

theorem localLift_differs_by_local_cocycle (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j : ℕ} (hj : S.m ≤ j) (hDC : LiftsDifferByCocycle)
    (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)))
    (hC : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hj.trans (Nat.le_add_right j _)))) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (ρ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))) (hl' : IsLift S.δ S.s S.F ρ')
    (hρ' : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m))) ρ' g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν ≤ j + 2 * S.ν by omega))) ρ g)
    {H : Subgroup G} (hH : H ≤ Gal S.F) (σv : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)))
    (hσv : LL S 𝔟 (Nat.le_add_right _ S.m) H σv ρ) :
    ∃ zM : G → Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟), Z1 H (adM S.δ S.rb) zM ∧ IsLocallyConstantOnSubgroup H zM ∧
      ∀ g ∈ H, (push (Ideal.Quotient.factor
        (filtrationIdeal_antitone S 𝔟 (show j + S.ν + S.m ≤ j + 2 * S.ν + S.m by omega))) σv g).val =
        op ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))))
          (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν)) (zM g)) * (ρ' g).val := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  have hj1 : S.m ≤ j + S.ν := hj.trans (Nat.le_add_right j _)
  have hkk : j + S.ν ≤ j + 2 * S.ν := by omega
  have hl21 : j + S.ν + S.m ≤ j + 2 * S.ν + S.m := by omega
  let σ2 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl21)) σv
  have hloc' : LocHom S.δ H ρ' := ⟨ghom_of_subgroup_le hl'.hom hH, cont_mono hl'.cont hH⟩
  have hloc2 : LocHom S.δ H σ2 :=
    ⟨ghom_map_ringHom _ _ _ hσv.1.1, push_cont _ (map_jac_le _ (Ideal.Quotient.factor_surjective _)) hσv.1.2⟩
  have hover : Over H ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m)))) σ2
      (push (Ideal.Quotient.mk ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))))) ρ') := by
    refine over_mk S 𝔟 (Nat.le_add_right (j + S.ν) S.m) ρ' σ2 fun g hg => ?_
    rw [hρ' g (hH hg)]
    have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hl21) (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m)) σv) g
    have e2 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + 2 * S.ν) S.m))
      (filtrationIdeal_antitone S 𝔟 hkk) σv) g
    have e3 := hσv.2 g hg
    simp only [push] at e1 e2 e3 ⊢
    show Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ (σv g)) = _
    rw [e1, ← e2, e3]
  obtain ⟨z, hz1, hzs, hz⟩ := ((hDC p S.δ S.s S.F _ _ S.mod.p7 S.mod.ok (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega))
    (finite_transitionKernel S 𝔟 hfin hfree (j + S.ν)) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) H hH ρ' hloc').1) σ2 hloc2 hover
  have hρ'C := cmp S 𝔟 hj1 hkk (Nat.le_add_right _ _) ρ hC ρ' hρ'
  let φ1 := entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν))
  have he1 : ∀ g ∈ H, ∀ X, φ1 (adM S.δ S.rb g X) = adM S.δ ρ' g (φ1 X) := fun g hg X =>
    (adjointAction_map_gradedModuleAddEquiv S 𝔟 hfree S.δ ρ' S.rb g (hρ'C g (hH hg)) X).symm
  refine ⟨fun g => φ1.symm (z g), z1_map H φ1.symm.toAddMonoidHom (symm_eq H φ1 he1) hz1,
    smooth_oneCochain_map H _ hzs, fun g hg => ?_⟩
  rw [hz g hg]
  congr 2
  exact (AddEquiv.apply_symm_apply φ1 (z g)).symm

theorem red_agree {j : ℕ} (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)))
    (ρ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m)))
    (hρ' : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m))) ρ' g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν ≤ j + 2 * S.ν by omega))) ρ g) :
    ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m)))
      (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ') g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j ≤ j + 2 * S.ν by omega))) ρ g := by
  intro g hg
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))
    (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m)) ρ') g
  have e2 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m))
    (filtrationIdeal_antitone S 𝔟 (show j ≤ j + S.ν by omega)) ρ') g
  have e3 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν ≤ j + 2 * S.ν by omega))
    (filtrationIdeal_antitone S 𝔟 (show j ≤ j + S.ν by omega)) ρ) g
  have e4 := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor
    (filtrationIdeal_antitone S 𝔟 (show j ≤ j + S.ν by omega)))) (hρ' g hg)
  simp only [push] at e1 e2 e3 e4 ⊢
  rw [e1, ← e2, e4, e3]

theorem glob_twist (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j : ℕ} (hj : S.m ≤ j) (hDC : LiftsDifferByCocycle)
    (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)))
    (hC : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hj.trans (Nat.le_add_right j _)))) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (ρ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))) (hl' : IsLift S.δ S.s S.F ρ')
    (hρ' : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m))) ρ' g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν ≤ j + 2 * S.ν by omega))) ρ g)
    {Sx : Ideal Zb → Prop} (z : G → Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟)) (hz : Z1 (Gal S.F) (adM S.δ S.rb) z)
    (hzC : C1S S.F Sx z) :
    ∃ ρ'' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)), LocHom S.δ (Gal S.F) ρ'' ∧ ∀ g, (ρ'' g).val =
      op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)))) (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (z g)) *
        (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ' g).val := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  let τ1 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ'
  have hl1 : IsLift S.δ S.s S.F τ1 := push_isLift _ (Ideal.Quotient.factor_surjective _) hl'
  have hτC := cmp S 𝔟 hj (show j ≤ j + 2 * S.ν by omega) (Nat.le_add_right _ _) ρ hC τ1
    (red_agree S 𝔟 ρ ρ' hρ')
  let φ0 := entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j)
  have he0 : ∀ g ∈ Gal S.F, ∀ X, φ0 (adM S.δ S.rb g X) = adM S.δ τ1 g (φ0 X) := fun g hg X =>
    (adjointAction_map_gradedModuleAddEquiv S 𝔟 hfree S.δ τ1 S.rb g (hτC g hg) X).symm
  have hsm : IsLocallyConstantOnSubgroup (Gal S.F) (fun g => φ0 (z g)) := by
    obtain ⟨N, hN, hf⟩ := hzC
    exact ⟨N, hN.1, oneCochain_factorsThrough_map _ φ0 hf⟩
  obtain ⟨ρ'', h1, h2⟩ := ((hDC p S.δ S.s S.F _ _ S.mod.p7 S.mod.ok (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega))
    (finite_transitionKernel S 𝔟 hfin hfree j) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) (Gal S.F) le_rfl τ1 ⟨hl1.hom, hl1.cont⟩).2.1)
    (fun g => φ0 (z g)) (z1_map (Gal S.F) φ0.toAddMonoidHom he0 hz) hsm
  exact ⟨ρ'', h1, h2⟩

end s3
end ArtinGaloisProofs.LiftingIterationStep
