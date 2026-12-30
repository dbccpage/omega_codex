import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.ReductionCompatibility
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section step2
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem push_factor_eq_push_factor_base {k l : ℕ} (hk : S.m ≤ k) (hl : k ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hρ : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 hk)) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
    (hσ : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl)) σ g = ρ g) :
    ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hk.trans hl))) σ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g := by
  intro g hg
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hl) (Ik_le_Kc_of_le S 𝔟 hk) σ) g
  rw [← e1, ← hρ g hg]
  simp only [push] at hσ ⊢
  rw [hσ g hg]

theorem factor_io_eq_io_nsmul {j k : ℕ} (h : j ≤ k) (x : GradedQuotientModule S 𝔟) :
    Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.add_le_add_right h S.m)) (io S 𝔟 k x) =
      io S 𝔟 j ((p ^ (k - j) : ℕ) • x) := by
  rw [factor_gradedEmbedding S 𝔟 h, ← Nat.cast_smul_eq_nsmul S.B.R, Nat.cast_pow]

theorem step2 (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j n : ℕ} (hj : S.m ≤ j) (hjn : j + 2 * S.ν ≤ n)
    {ι : Type} [Finite ι] {Q : FrobeniusTameData ι} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ)
    (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν))) (htq : S.IsTameProjectorLift Q (FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)) ρ)
    (hC : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hj.trans (Nat.le_add_right j _)))) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (hB72 : LemmaB7_2) (hOE : ObstructionCocycleExists) (hOK : LiftOfCoboundaryDefect) (hLQ : LocQ) :
    ∃ ρ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 ((j + S.ν) + S.m)), IsLift S.δ S.s S.F ρ' ∧
      UnrOff S.δ S.F (Q.S p S.F) ρ' ∧
      ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right (j + S.ν) S.m))) ρ' g =
        push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν ≤ j + 2 * S.ν by omega))) ρ g := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  have hj2 : S.m ≤ j + 2 * S.ν := hj.trans (Nat.le_add_right j _)
  have hj1 : S.m ≤ j + S.ν := hj.trans (Nat.le_add_right j _)
  have := finM S 𝔟 hfin
  have hle2 : FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m) ≤ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν) := filtrationIdeal_antitone S 𝔟 (Nat.le_add_right _ _)
  let e := DoubleQuot.quotQuotEquivQuotOfLE hle2
  obtain ⟨σ, c, hov, hsec, hdef, hz2, hB⟩ := hOE p S.δ S.s S.F _
    ((FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)))) S.mod.p7 S.mod.ok
    (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega)) (finite_transitionKernel S 𝔟 hfin hfree _) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) (Q.S p S.F)
    (push e.symm.toRingHom ρ) (push_isLift (f := e.symm.toRingHom) e.symm.surjective htq.lift)
    (push_unrOff _ htq.unr)
  have hov' := (over_iff hle2 σ ρ).1 hov
  have hσC := push_factor_eq_push_factor_base S 𝔟 hj2 (Nat.le_add_right _ _) ρ hC σ hov'
  let φ := entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + 2 * S.ν))
  have he : ∀ g ∈ Gal S.F, ∀ X, φ (adM S.δ S.rb g X) = adM S.δ σ g (φ X) := fun g hg X =>
    (adjointAction_map_gradedModuleAddEquiv S 𝔟 hfree S.δ σ S.rb g (hσC g hg) X).symm
  have he' := symm_eq (Gal S.F) φ he
  let cM : G → G → Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟) := fun g h => φ.symm (c g h)
  have hz2M : Z2S S.F (Q.S p S.F) (adM S.δ S.rb) cM := unramifiedOutside_twoCocycle_map (φ := φ.symm.toAddMonoidHom) he' hz2
  have hB2M : ∀ P : Ideal Zb, P.IsMaximal → Q.S p S.F P → B2 (loc S.F P) (adM S.δ S.rb) cM := by
    intro P hP hS
    obtain ⟨σ', hσ'⟩ := lift_all S 𝔟 h𝔟 hfin hfree hj2 (by omega) hQ hf ρ htq hLQ hP hS
    have := hB (loc S.F P) inf_le_right σ' hσ'.1 ((over_iff hle2 σ' ρ).2 hσ'.2)
    exact b2_map (loc S.F P) φ.symm.toAddMonoidHom (fun g hg => he' g hg.2) this
  have hQ0 : Q.Ok p 0 S.F := ⟨hQ.max, hQ.inj, hQ.frob, hQ.tame, fun i => by simp [Nat.ModEq, Nat.mod_one]⟩
  obtain ⟨hA, -⟩ := hB72 p (2 * S.ν + 1) S.ν S.δ S.s S.F S.W (A0 S) S.rb (GradedQuotientModule S 𝔟) ι Q S.mod hQ0 hf
  obtain ⟨z, hzC, hzd⟩ := hA cM hz2M hB2M
  have hkk : j + S.ν ≤ j + 2 * S.ν := by omega
  have hle1 : FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m) ≤ FiltrationIdeal₂ S 𝔟 (j + S.ν) := filtrationIdeal_antitone S 𝔟 (Nat.le_add_right _ _)
  have hl21 : j + S.ν + S.m ≤ j + 2 * S.ν + S.m := by omega
  let e1 := DoubleQuot.quotQuotEquivQuotOfLE hle1
  let ρ2 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkk)) ρ
  let σ2 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl21)) σ
  let φ1 := entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν))
  let c2 : G → G → Matrix (Fin p) (Fin p) (TransitionKernel S 𝔟 (j + S.ν) (j + S.ν + S.m)) :=
    fun g h => φ1 (p ^ S.ν • cM g h)
  let z2 : G → Matrix (Fin p) (Fin p) (TransitionKernel S 𝔟 (j + S.ν) (j + S.ν + S.m)) := fun g => φ1 (z g)
  have hσ2ρ : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor hle1) σ2 g = ρ2 g := by
    intro g hg
    have e1' := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hl21) hle1 σ) g
    have e2' := congrFun (push_factor hle2 (filtrationIdeal_antitone S 𝔟 hkk) σ) g
    simp only [push] at e1' e2' hov'
    show Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor hle1)
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl21)) (σ g)) =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkk)) (ρ g)
    rw [e1', ← e2', hov' g hg]
  have hσ2C := cmp S 𝔟 hj1 hkk (Nat.le_add_right _ _) ρ hC σ2 hσ2ρ
  have he1 : ∀ g ∈ Gal S.F, ∀ X, φ1 (adM S.δ S.rb g X) = adM S.δ σ2 g (φ1 X) := fun g hg X =>
    (adjointAction_map_gradedModuleAddEquiv S 𝔟 hfree S.δ σ2 S.rb g (hσ2C g hg) X).symm
  have hdef2 : Defect S.δ S.F _ σ2 c2 := by
    refine defect_push _ c2 (fun g h a b => ?_) hdef
    have hc : c g h = φ (cM g h) := (AddEquiv.apply_symm_apply φ (c g h)).symm
    rw [hc]
    show Ideal.Quotient.factor _ (io S 𝔟 (j + 2 * S.ν) (cM g h a b)) =
      io S 𝔟 (j + S.ν) ((p ^ S.ν • cM g h) a b)
    rw [factor_io_eq_io_nsmul S 𝔟 hkk, Matrix.smul_apply, show j + 2 * S.ν - (j + S.ν) = S.ν by omega]
  obtain ⟨ρ', h1, h2, h3⟩ := hOK p S.δ S.s S.F _
    ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m)))) S.mod.p7 S.mod.ok
    (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega)) (finite_transitionKernel S 𝔟 hfin hfree _) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) (Q.S p S.F)
    (push e1.symm.toRingHom ρ2) σ2 c2 z2
    (push_isLift (f := e1.symm.toRingHom) e1.symm.surjective
      (push_isLift _ (Ideal.Quotient.factor_surjective _) htq.lift))
    (push_unrOff _ (push_unrOff _ htq.unr)) ((over_iff hle1 σ2 ρ2).2 hσ2ρ)
    (sec_push _ (Ideal.Quotient.factor_surjective _) hsec) hdef2 (unramifiedOutside_oneCochain_map _ hzC)
    (fun g hg h hh => by
      show φ1 (p ^ S.ν • cM g h) = _
      rw [hzd g hg h hh]
      exact d1_map (Gal S.F) φ1.toAddMonoidHom he1 z g hg h)
  exact ⟨ρ', h1, h2, (over_iff hle1 ρ' ρ2).1 h3⟩

end step2
end ArtinGaloisProofs.LiftingIterationStep
