import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriSet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem eI (hlevj : LevelIffLocalLevel) (heM : ClassAdmissibility.St_eM) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ < 1) :
    ∃ (ε : G k n →₀ ℂ) (a : ℂ), a ≠ 0 ∧ (∀ y ∈ ε.support, y ∈ J v n) ∧ (∀ F, Lev {v} M F → IwahoriForms.IsIwahoriFixed v (act ε F)) ∧ ∀ F, IwahoriForms.IsIwahoriFixed v F → act ε F = a • F := by
  obtain ⟨ε₀, h1, h2, h3⟩ := heM k n {v} 1 M
  rw [Finset.coe_singleton] at h1 h2 h3
  have hsup : ∀ y ∈ (ε₀.filter (· ∈ J v n)).support, y ∈ J v n := fun y hy => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hy; exact hy.2
  have hscal : ∀ F, IwahoriForms.IsIwahoriFixed v F → act (ε₀.filter (· ∈ J v n)) F = ((ε₀.filter (· ∈ J v n)).sum fun _ c => c) • F := fun F hF => by
    funext g
    simp only [act, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [(IwF_iff_right_invariant_J v F).1 hF y (hsup y hy)]
  refine ⟨ε₀.filter (· ∈ J v n), (ε₀.filter (· ∈ J v n)).sum fun _ c => c, ?_, hsup, ?_, hscal⟩
  · intro ha
    have hc : IwahoriForms.IsIwahoriFixed v (fun _ : G k n => (1 : ℂ)) := fun _ _ _ _ => rfl
    have hcM : ∀ M', Lev {v} M' (fun _ : G k n => (1 : ℂ)) := fun _ _ _ _ => rfl
    have hG := (h2 _ (truncatedTranslate_level hlevj Bs hM (hcM M) 1)).1
    have hG1 : act ε₀ (TruncatedTranslate v (fun _ => 1) 1) 1 = 0 := by
      rw [act_filter v ε₀ _ 1 1 (one_mem _), hscal _ hc, ha]; simp
    have hGy : ∀ y₀ ∈ ε₀.support, act ε₀ (TruncatedTranslate v (fun _ => 1) 1) y₀⁻¹ = 0 := fun y₀ hy₀ => by
      rw [← hG y₀ y₀⁻¹ (h1 y₀ hy₀), inv_mul_cancel, hG1]
    have hs : ε₀.support.sum (fun y => ε₀ y) = 1 := by
      have := congrFun (h3 _ (hcM 1)) 1
      simpa [act, Finsupp.sum] using this
    have hz : ε₀.support.sum (fun y => ε₀ y) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := ε₀.support) (t := ε₀.support.image fun y : G k n => (QuotientGroup.mk y : G k n ⧸ J v n)) (g := fun y : G k n => (QuotientGroup.mk y : G k n ⧸ J v n))
        (fun x hx => Finset.mem_image_of_mem _ hx) (fun y => ε₀ y)]
      refine Finset.sum_eq_zero ?_
      intro c hc'
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
      have := hGy y₀ hy₀
      simp only [act, Finsupp.sum, TruncatedTranslate, mul_ite, mul_one, mul_zero] at this
      rw [← this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e : ((QuotientGroup.mk y : G k n ⧸ J v n) = (QuotientGroup.mk y₀ : G k n ⧸ J v n)) ↔ y₀⁻¹ * y ∈ J v n := by
        rw [eq_comm, QuotientGroup.eq]
      simp only [e]
    exact zero_ne_one (hz.symm.trans hs)
  · intro F hF x hx hx' g
    have hj : finitePlaceEmbedding v x ∈ J v n := Subgroup.subset_closure ⟨x, ⟨hx, hx'⟩, rfl⟩
    have hG := (hlevj k v n 1 _).1 (h2 _ (truncatedTranslate_level hlevj Bs hM hF g)).1
    have := hG x (by simpa using mem_congruenceSubgroup_one_of_mem_integralGL Bs C hx) 1
    rw [one_mul, act_filter v ε₀ F g _ hj, act_filter v ε₀ F g 1 (one_mem _), mul_one] at this
    exact this

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
