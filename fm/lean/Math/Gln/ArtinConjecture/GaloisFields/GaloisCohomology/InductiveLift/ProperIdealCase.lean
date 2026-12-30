import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.TwistReduction
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section main
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem main_ne (h𝔟 : 𝔟 ≠ ⊤) {n j : ℕ} (hj : S.m ≤ j) (hjn : j + 2 * S.ν < n) {ι : Type} [Finite ι]
    {Q : FrobeniusTameData ι} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)))
    (htq : S.IsTameProjectorLift Q (FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν)) ρ)
    (hag : Agree (Gal S.F) (𝔟 ⊔ pa p (j + 2 * S.ν) S.𝔞) _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r')
    (hPF : ProjFacts) (hB72 : LemmaB7_2) (hOE : ObstructionCocycleExists) (hOK : LiftOfCoboundaryDefect) (hDC : LiftsDifferByCocycle) (hLQ : LocQ) :
    ∃ ρ'' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)), S.IsTameProjectorLift Q (FiltrationIdeal₂ S 𝔟 (j + S.m)) ρ'' ∧
      ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) ρ'' g =
        push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j ≤ j + 2 * S.ν by omega))) ρ g := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  have hj2 : S.m ≤ j + 2 * S.ν := hj.trans (Nat.le_add_right j _)
  have hj1 : S.m ≤ j + S.ν := hj.trans (Nat.le_add_right j _)
  have := finM S 𝔟 hfin
  have hC := push_eq_push_residual_of_agree S 𝔟 hj2 ρ hag
  obtain ⟨ρ', hl', hu', hρ'⟩ := step2 S 𝔟 h𝔟 hfin hfree hj hjn.le hQ hf ρ htq hC hB72 hOE hOK hLQ
  obtain ⟨V', hPl, hform, hcov⟩ := places_V S
  have hl2 : j + S.ν + S.m ≤ j + 2 * S.ν + S.m := by omega
  have hV : ∀ P' ∈ V', ∃ P₀ ∈ S.V, ∃ g ∈ Gal (kF S.δ S.F₀), P' = g • P₀ ∧
      ∃ X : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)),
        LL S 𝔟 (Nat.le_add_right _ S.m) (loc S.F P')
          (fun h => X * push (Ideal.Quotient.mk _) (S.ρl P₀) (g⁻¹ * h * g) * X⁻¹) ρ ∧
        ∃ zM : G → Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟), Z1 (loc S.F P') (adM S.δ S.rb) zM ∧
          IsLocallyConstantOnSubgroup (loc S.F P') zM ∧ ∀ h ∈ loc S.F P', (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl2))
            (fun h => X * push (Ideal.Quotient.mk _) (S.ρl P₀) (g⁻¹ * h * g) * X⁻¹) h).val =
            op ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))))
              (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν)) (zM h)) * (ρ' h).val := by
    intro P' hP'
    obtain ⟨P₀, hP₀, g, hg, rfl⟩ := hform P' hP'
    obtain ⟨X, hX⟩ := lift_std S 𝔟 h𝔟 (by omega) (Nat.le_add_right (j + 2 * S.ν) S.m) ρ htq.std hP₀ hg
    have hX' := hX.mono S 𝔟 (loc_le_loc_adjoinField S hP₀ (gal_anti le_sup_left hg))
    obtain ⟨zM, h1, h2, h3⟩ := localLift_differs_by_local_cocycle S 𝔟 h𝔟 hfin hfree hj hDC ρ hC ρ' hl' hρ' inf_le_right _ hX'
    exact ⟨P₀, hP₀, g, hg, rfl, X, hX', zM, h1, h2, h3⟩
  choose! P0f hP0f gf hgf hPf Xf hXf zpf hzp1 hzp2 hzp3 using hV
  have hQd : ∀ i : ι, ∃ d0 : S.B.R, d0 - 1 ∈ pa p S.m S.𝔞 ∧
      ∃ σq : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)), LL S 𝔟 (Nat.le_add_right _ S.m) (loc S.F (Q.P i)) σq ρ ∧
        IsTameProjectorForm (σq (Q.φ i)) (σq (Q.τ i)) (Ideal.Quotient.mk _ d0) ∧
        ∃ zM : G → Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟), Z1 (loc S.F (Q.P i)) (adM S.δ S.rb) zM ∧
          IsLocallyConstantOnSubgroup (loc S.F (Q.P i)) zM ∧ ∀ h ∈ loc S.F (Q.P i),
            (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl2)) σq h).val =
            op ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))))
              (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν)) (zM h)) * (ρ' h).val := by
    intro i
    obtain ⟨d0, hd0, hb⟩ := htq.loc i
    obtain ⟨σq, hσq, hb'⟩ := lift_q0 S 𝔟 h𝔟 hfin hfree hj2 (by omega) hQ hf ρ htq.lift hLQ i hd0 hb
    obtain ⟨zM, h1, h2, h3⟩ := localLift_differs_by_local_cocycle S 𝔟 h𝔟 hfin hfree hj hDC ρ hC ρ' hl' hρ' inf_le_right _ hσq
    exact ⟨d0, hd0, σq, hσq, hb', zM, h1, h2, h3⟩
  choose! d0f hd0f σqf hσqf hbqf zqf hzq1 hzq2 hzq3 using hQd
  have hQ0 : Q.Ok p 0 S.F := ⟨hQ.max, hQ.inj, hQ.frob, hQ.tame, fun i => by simp [Nat.ModEq, Nat.mod_one]⟩
  obtain ⟨-, hBb⟩ := hB72 p (2 * S.ν + 1) S.ν S.δ S.s S.F S.W (A0 S) S.rb (GradedQuotientModule S 𝔟) ι Q S.mod hQ0 hf
  obtain ⟨z, hz1, hzC, hzV, hzQ⟩ := hBb V' zpf zqf hPl (fun P hP => ⟨hzp1 P hP, hzp2 P hP⟩)
    (fun i => ⟨hzq1 i, hzq2 i⟩)
  obtain ⟨ρ'', hloc'', hρ''⟩ := glob_twist S 𝔟 h𝔟 hfin hfree hj hDC ρ hC ρ' hl' hρ' z hz1 hzC
  have hτl : IsLift S.δ S.s S.F
      (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ') :=
    push_isLift _ (Ideal.Quotient.factor_surjective _) hl'
  have hl'' : IsLift S.δ S.s S.F ρ'' := by
    refine ⟨hloc''.1, hloc''.2, fun g hg => ?_⟩
    rw [hρ'' g]
    exact cong_op (J_le_jac S 𝔟 h𝔟 (by omega)) _ (hτl.red g hg)
  have hagr : ∀ g ∈ Gal S.F, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) ρ'' g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j ≤ j + 2 * S.ν by omega))) ρ g := by
    intro g hg
    rw [← red_agree S 𝔟 ρ ρ' hρ' g hg]
    exact op_factor S 𝔟 _ _ _ (hρ'' g)
  refine ⟨ρ'', ⟨hl'', ?_, ?_, ?_⟩, hagr⟩
  ·
    intro P hP hS g hg
    have hz0 := cocycle_eq_zero_on_inertia S.δ (twistedHom_map_one S.mod.lift.hom) hz1 hzC hP hS g hg
    refine ⟨?_, (hu' P hP hS g hg).2⟩
    apply Units.ext
    rw [hρ'' g, hz0, map_zero, op_zero, one_mul]
    show ((Matrix.GeneralLinearGroup.map _ (ρ' g)).val) = _
    rw [(hu' P hP hS g hg).1, map_one]
  ·
    intro P₀ hP₀ g hg
    obtain ⟨P', hP', hs⟩ := hcov (g • P₀) (isMaximal_smul_of_isMaximal g (S.pl.max P₀ hP₀).1) (natCast_mem_smul_ideal g (S.pl.max P₀ hP₀).2)
    have hP0' := hP0f P' hP'
    have hg' := hgf P' hP'
    have hPe := hPf P' hP'
    have heq : P0f P' = P₀ := by
      obtain ⟨c, hc, hcP⟩ := hs
      refine S.pl.inj _ hP0' _ hP₀ ⟨g⁻¹ * c * gf P', ?_, ?_⟩
      · exact (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem (gal_anti le_sup_left hg))
          (gal_anti S.le hc)) (gal_anti le_sup_left hg')
      · rw [mul_smul, mul_smul, ← hPe, ← hcP, inv_smul_smul]
    rw [hPe] at hs
    rw [← heq] at hs ⊢
    have hH : loc S.F P' ≤ Gal S.F := inf_le_right
    let σv : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)) := fun h =>
      Xf P' * push (Ideal.Quotient.mk _) (S.ρl (P0f P')) ((gf P')⁻¹ * h * gf P') * (Xf P')⁻¹
    have hLL : LL S 𝔟 (Nat.le_add_right _ S.m) (loc S.F P') σv ρ := hXf P' hP'
    let σv1 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega))) σv
    have hσ1 : LocHom S.δ (loc S.F P') σv1 :=
      ⟨ghom_map_ringHom _ _ _ hLL.1.1, push_cont _ (map_jac_le _ (Ideal.Quotient.factor_surjective _)) hLL.1.2⟩
    have hσC : ∀ h ∈ loc S.F P', push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hj.trans
        (Nat.le_add_right j S.m)))) σv1 h = push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb h := by
      intro h hh
      refine cmp_pt S 𝔟 hj (show j ≤ j + 2 * S.ν by omega) (Nat.le_add_right j S.m) ρ σv1 h
        (hC h (hH hh)) ?_
      have e1 := push_pt S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega) (Nat.le_add_right j S.m) σv h
      have e2 := push_pt S 𝔟 (Nat.le_add_right (j + 2 * S.ν) S.m) (show j ≤ j + 2 * S.ν by omega) σv h
      have e3 := hLL.2 h hh
      simp only [push] at e1 e2 e3
      simp only [σv1, push]
      rw [e1, ← e2, e3]
    obtain ⟨x, hx⟩ := hzV P' hP'
    have hx' : ∀ h ∈ loc S.F P', (ρ'' h).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
        (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (adM S.δ S.rb h x - x)) * (σv1 h).val := by
      intro h hh
      have h1 := red_rel S 𝔟 hfree σv ρ' (zpf P' h) h (hzp3 P' hP' h hh)
      have h2 := twist_rel S 𝔟 hfree hj ρ''
        (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ')
        σv1 (z h) (zpf P' h) h (hρ'' h) h1
      rwa [hx h hh] at h2
    have hHδ : ∀ h ∈ loc S.F P', h S.δ = S.δ := by
      intro h hh; rw [hPe] at hh; exact fixes_generator_of_mem_loc_smul S hP0' (gal_anti le_sup_left hg') h hh
    obtain ⟨X, hX⟩ := std_at S 𝔟 h𝔟 hfin hfree hj hDC hH hHδ ρ'' σv1 hσ1 hσC x hx'
    refine std_transport S 𝔟 ρ'' hloc''.1 hP0' hg'
      (X * Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor
        (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega))) (Xf P')) (fun h hh => ?_)
      hg hs
    rw [← hPe] at hh
    rw [hX h hh]
    simp only [σv1, σv, push, map_mul, map_inv]
    have e : Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor
        (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega)))
        (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m)))
          (S.ρl (P0f P') ((gf P')⁻¹ * h * gf P'))) =
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)))
          (S.ρl (P0f P') ((gf P')⁻¹ * h * gf P')) := by
      ext a b; simp
    rw [e]; group
  ·
    intro i
    have hPmax := (hQ.max i).1
    have hφF : Q.φ i ∈ Gal S.F := by simpa using (Gal S.F).inv_mem (hQ.frob i).1
    have hφloc : Q.φ i ∈ loc S.F (Q.P i) := by
      simpa using (loc S.F (Q.P i)).inv_mem (LocalLiftingRing.B.frob_loc S.mod.ok.tr.1 hPmax (hQ.frob i))
    have hτloc : Q.τ i ∈ loc S.F (Q.P i) := LocalLiftingRing.B.mem_loc_of_mem_inertia (hQ.tame i).1
    have hφk : Q.φ i ∈ Gal (kF S.δ S.F) := mem_gal_adjoinField_iff.2 ⟨hφF, (phi_fix S hf i).1⟩
    have hφs := (phi_fix S hf i).2
    have hLLq := hσqf i
    let σq1 := push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega))) (σqf i)
    have hagq : ∀ h ∈ loc S.F (Q.P i), push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m)))
        σq1 h = push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j ≤ j + 2 * S.ν by omega))) ρ h := by
      intro h hh
      have e1 := push_pt S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega) (Nat.le_add_right j S.m) (σqf i) h
      have e2 := push_pt S 𝔟 (Nat.le_add_right (j + 2 * S.ν) S.m) (show j ≤ j + 2 * S.ν by omega) (σqf i) h
      have e3 := hLLq.2 h hh
      simp only [push] at e1 e2 e3
      simp only [σq1, push]
      rw [e1, ← e2, e3]
    obtain ⟨et, het, hτ⟩ := auxiliaryPrimeCondition_map _ (Ideal.Quotient.factor_surjective
      (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega))) (hbqf i)
    rw [Ideal.Quotient.factor_mk] at hτ
    have hφC := cmp_pt S 𝔟 hj (show j ≤ j + 2 * S.ν by omega) (Nat.le_add_right j S.m) ρ σq1 (Q.φ i)
      (hC _ hφF) (hagq _ hφloc)
    have hφj : push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) ρ'' (Q.φ i) =
        push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) σq1 (Q.φ i) := by
      rw [hagr _ hφF, hagq _ hφloc]
    obtain ⟨e, -, he, -⟩ := (hPF p S.δ S.s S.F _ S.rb S.mod.p7 S.mod.ok S.mod.ringComplete S.mod.lift).1 _ hφk hφs
    obtain ⟨x, hx⟩ := hzQ i e he
    have hρτ : (ρ'' (Q.τ i)).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
        (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (tn e x)) * (σq1 (Q.τ i)).val := by
      have h1 := red_rel S 𝔟 hfree (σqf i) ρ' (zqf i (Q.τ i)) (Q.τ i) (hzq3 i _ hτloc)
      have h2 := twist_rel S 𝔟 hfree hj ρ''
        (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ')
        σq1 (z (Q.τ i)) (zqf i (Q.τ i)) (Q.τ i) (hρ'' _) h1
      rwa [hx] at h2
    exact twistedLift_auxiliaryPrimeCondition S 𝔟 h𝔟 hfree hPF hj ρ'' σq1 hl'' hφk hφs (hd0f i) et het hτ hφC hφj e he x hρτ

end main
end ArtinGaloisProofs.LiftingIterationStep
