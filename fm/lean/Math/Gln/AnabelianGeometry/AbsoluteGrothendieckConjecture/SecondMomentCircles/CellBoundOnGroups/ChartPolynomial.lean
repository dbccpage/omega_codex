import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem funLeft_pow_apply_iterate (T : F → F) :
    ∀ (n : ℕ) (f : F → ℤ_[p]) (z : F),
      ((LinearMap.funLeft ℤ_[p] ℤ_[p] T ^ n : Module.End ℤ_[p] (F → ℤ_[p])) f) z =
        f (T^[n] z)
  | 0 => fun f z => by simp
  | n + 1 => fun f z => by
    rw [pow_succ, Module.End.mul_apply, funLeft_pow_apply_iterate T n, Function.iterate_succ_apply']
    rfl

theorem iterate_mem_and_chart_iterate_eq_pow {h' : ℕ} (T : F → F) (V' : Subgroup F) (hT : Keeps T V')
    (π' : F → Lat p (Fin h')) (Φ : Module.End ℤ_[p] (Lat p (Fin h')))
    (hΦ : ∀ x ∈ V', π' (T x) = Φ (π' x)) :
    ∀ (n : ℕ), ∀ z ∈ V', T^[n] z ∈ V' ∧ π' (T^[n] z) = (Φ ^ n) (π' z)
  | 0 => fun z hz => ⟨hz, by simp⟩
  | n + 1 => fun z hz => by
    obtain ⟨h1, h2⟩ := iterate_mem_and_chart_iterate_eq_pow T V' hT π' Φ hΦ n z hz
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact (hT _).2 h1
    · rw [Function.iterate_succ_apply', hΦ _ h1, h2, pow_succ', Module.End.mul_apply]

theorem aeval_funLeft_chart_coord {h' : ℕ} (T : MulAut F) (V' : Subgroup F) (hT : Keeps (T : F → F) V')
    (π' : F → Lat p (Fin h')) (Φ : Module.End ℤ_[p] (Lat p (Fin h')))
    (hΦ : ∀ x ∈ V', π' (T x) = Φ (π' x)) (i : Fin h') (P : ℤ_[p][X]) :
    ∀ z ∈ V', (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (T : F → F) :
        Module.End ℤ_[p] (F → ℤ_[p])) P) (fun x => π' x i) z = (aeval Φ P (π' z)) i := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR =>
    intro z hz
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hP z hz, hR z hz]
  | monomial n a =>
    intro z hz
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Pi.smul_apply, Pi.smul_apply,
      funLeft_pow_apply_iterate, (iterate_mem_and_chart_iterate_eq_pow p (T : F → F) V' hT π' Φ hΦ n z hz).2]

end Group

theorem PolyP_thm : chartAnnihilatingPolynomial p := by
  intro F _ _ φ Q V h π μ V' h' π' μ' w k m c S Φ _hφ hc hc' hw hV' hkm _hKV hKV' hO hΦ
  have hV'V : V' ≤ V := by
    rw [hV', Subgroup.closure_le]
    rintro a (ha | ha)
    · rw [Set.mem_singleton_iff] at ha; rw [ha]; exact hw
    · exact ((hc.2.2.2.2.1 k a).1 ha).1
  have hNS : LevelKernelClosure p m V ≤ V' := by
    rw [LevelKernelClosure, Subgroup.closure_le, hV']
    intro a ha
    exact Subgroup.subset_closure (Or.inr (abelianisationChart_mem_NN_of_le p Q V h π μ hc hkm ha))
  apply LinearMap.ext
  intro a
  funext i
  obtain ⟨x, hx, rfl⟩ := hc'.2.1 a
  have hxV : x ∈ V := hV'V hx
  have hy : x ^ (p ^ m) ∈ NN p m V := by
    rw [hc.2.2.2.2.1]
    refine ⟨V.pow_mem hxV _, fun j => ?_⟩
    rw [abelianisationChart_pow p hc hxV, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖((p ^ m : ℕ) : ℤ_[p])‖ * ‖π x j‖ ≤ ‖((p ^ m : ℕ) : ℤ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = InvPrimePow₂ p m := by rw [mul_one, norm_natCast_prime_pow_eq_invPrimePow]
  have hyV' : x ^ (p ^ m) ∈ V' := V'.pow_mem hx _
  have hlam : IsHom p (LevelKernelClosure p m V) (fun z => π' z i) := by
    obtain ⟨hcont, hadd⟩ := hc'.2.2.1 i
    exact ⟨hcont.mono (fun _ hz => hNS hz), fun a ha b hb => hadd a (hNS ha) b (hNS hb)⟩
  have h0 := hO _ hlam _ hy
  rw [aeval_funLeft_chart_coord p _ V' hKV' π' Φ hΦ i _ _ hyV', abelianisationChart_pow p hc' hx, map_smul, Pi.smul_apply,
    smul_eq_mul] at h0
  have hp0 : ((p ^ m : ℕ) : ℤ_[p]) ≠ 0 := by
    intro h0'
    have := congrArg norm h0'
    rw [norm_natCast_prime_pow_eq_invPrimePow, norm_zero] at this
    exact (Pn_pos₂ p m).ne' this
  simpa using (mul_eq_zero.mp h0).resolve_left hp0

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
