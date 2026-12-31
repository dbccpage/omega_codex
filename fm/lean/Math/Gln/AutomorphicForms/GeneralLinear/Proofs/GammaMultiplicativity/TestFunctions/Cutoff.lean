import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.NeighbourhoodMonotonicity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffNearIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ZetaIntegralOneSide

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → WhittakerRays.St_cut → UnipotentFactorisationUpperBlock → ExistsCutoffOperatorAndModulus := by
  intro hb hc hp hm hcut hU k _ _ m c S' M₀ _ hc0 hMd hψ
  have A := hm (Ad k) m
  have A1 := hm (Ad k) (m + 1)
  by_cases hne : S'.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨Finsupp.single 1 1, 1, ⟨by simp, fun v => by simp, fun v _ => by simp⟩, fun y hy => ?_, fun Λ _ _ h x hh _ => ?_⟩
    · have : y = 1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
      rw [this]; exact ⟨map_one _, fun v _ => map_one _⟩
    · have h1 : h = 1 := (hc k m).ext _ _ (by rw [hh.1, map_one]) (fun v => by rw [hh.2 v (by simp), map_one])
      have ea : act (Finsupp.single 1 1) Λ (up m.le_succ h * x) = Λ x := by
        rw [h1]; unfold act; rw [Finsupp.sum_single_index (by simp)]; simp
      have n1 : Near ((∅ : Finset (Pl k)) : Set (Pl k)) 0 M₀ (1 : G k m) :=
        near_mk (map_one _) (fun v _ => map_one _) (fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by rw [map_one]; simp⟩)
      have u1 : Uni (1 : G k m) := (A.z0 1).2.1.2 (A.zs 0).1
      have s1 : sup 0 (1 : G k m) = 0 := by
        have := A.sup 0 1 1 u1 u1
        rw [mul_one] at this
        simpa using this
      refine ⟨Or.inr ⟨1, 1, u1, ⟨map_one _, fun v _ => map_one _⟩, n1, by rw [h1, mul_one], ?_⟩, fun _ => ⟨h1 ▸ n1, ea⟩⟩
      rw [ea, s1, mul_zero, psi_zero hp, one_mul]
  · obtain ⟨μ, M, U, hM, hμ, hUn, hdec, hΛ⟩ := hcut k (m + 1) c S' M₀ 0 m hc0 (Nat.zero_le _) (Nat.lt_succ_self _) hne hMd
    refine ⟨μ, M * M₀, ⟨by rw [Units.val_mul, map_mul, hM.1, hMd.1, mul_one], fun v => ?_, fun v hv => ?_⟩, fun y hy => (hμ y hy).1,
      fun Λ hL hT h x hh hx => ?_⟩
    · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (hM.2.1 v) (norm_nonneg _) (hMd.2.1 v)
    · rw [Units.val_mul, map_mul, norm_mul, hM.2.2 v hv, hMd.2.2 v hv, mul_one]
    have onU : IsTrivialOffPlaces S' (up m.le_succ h) := ⟨by rw [archComponent_upperBlock hm, hh.1, map_one], fun v hv => by rw [localComponent_upperBlock_eq hm, hh.2 v hv, map_one]⟩
    have qU : IsUnipotentFromRow m (up m.le_succ h) := ((A1.up m m.le_succ h).2.1 m le_rfl).2 (A.z0 h).2.2.2.2.1
    obtain ⟨c1, c2⟩ := ((hΛ Λ hL).2 (up m.le_succ h) x onU qU hx).2 hT
    have tyb : ∀ b : G k (m + 1), IsUnipotentFromRow 0 b → IsTrivialOffPlaces S' b → Λ (b * x) = psi (algebraMap k _ c * sup 0 b) * Λ x :=
      fun b hb' ho => hT b x ((A1.z0 b).2.1.1 ((A1.z0 b).1.2 hb')) ho
    constructor
    · by_cases hex : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ up m.le_succ h = b * η
      · obtain ⟨b, η, hη, hqb, e⟩ := hex
        right
        have ub : Uni b := (A1.z0 b).1.2 hqb
        obtain ⟨b', η', ub', e', hent, hsup⟩ := hU (Ad k) m h b η ub e
        have nη := hUn η hη
        have nη' := near_down hc η η' hent nη
        have eb : b = up m.le_succ h * η⁻¹ := by rw [e, mul_inv_cancel_right]
        have eb' : b' = h * η'⁻¹ := by rw [e', mul_inv_cancel_right]
        have ob : IsTrivialOffPlaces S' b := ⟨by rw [eb, map_mul, map_inv, onU.1, near_inf nη]; simp,
          fun v hv => by rw [eb, map_mul, map_inv, onU.2 v hv, nη.2.1 v hv]; simp⟩
        have ob' : IsTrivialOffPlaces S' b' := ⟨by rw [eb', map_mul, map_inv, hh.1, near_inf nη']; simp,
          fun v hv => by rw [eb', map_mul, map_inv, hh.2 v hv, nη'.2.1 v hv]; simp⟩
        refine ⟨b', η', ub', ob', nη', e', ?_⟩
        rw [c1 b η hη hqb e, tyb b hqb ob, hsup]
        congr 1
        have hE : psi (algebraMap k _ c * ∑ i : Fin m, if i.val + 1 = m then η.val i.castSucc (Fin.last m) else 0) = 1 := by
          refine psi_sum hp _ _ _ fun i _ => ?_
          split_ifs
          · exact psi_ent hb hp c S' M₀ hψ η nη _ _ (Fin.castSucc_lt_last i).ne
          · rw [mul_zero, psi_zero hp]
        have := (hp k).1 (algebraMap k _ c * (sup 0 b' - ∑ i : Fin m, if i.val + 1 = m then η.val i.castSucc (Fin.last m) else 0))
          (algebraMap k _ c * ∑ i : Fin m, if i.val + 1 = m then η.val i.castSucc (Fin.last m) else 0)
        rw [← mul_add, sub_add_cancel, hE, mul_one] at this
        exact this.symm
      · left
        exact c2 fun b η hη hqb e => hex ⟨b, η, hη, hqb, e⟩
    · intro hn
      have n0 : Near (S' : Set (Pl k)) 0 M₀ h := near_le hn fun v => by
        rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v)
      have nM : Near (S' : Set (Pl k)) 0 M h := near_le hn fun v => by
        rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hMd.2.1 v)
      obtain ⟨b, η', hη', hqb, nb, e⟩ := hdec (up m.le_succ h) (near_up hm h nM) qU
      refine ⟨n0, ?_⟩
      rw [c1 b η' hη' hqb e, tyb b hqb (near_on nb), psi_sup hb hp c S' M₀ hψ b nb, one_mul]

end GeneralLinearForms.Proofs₂.CutoffNearIdentity
