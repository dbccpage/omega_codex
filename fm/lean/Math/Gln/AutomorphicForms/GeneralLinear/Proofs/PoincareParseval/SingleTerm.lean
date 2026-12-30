import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_one
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut

theorem ent {R : Type} [CommRing R] {n : ℕ} {y z γ : GL (Fin n) R} (hy : Uni y) (hz : Uni z) (a i : Fin n) (hi : i ≤ a)
    (h1 : ∀ c : Fin n, a < c → ∀ b ≤ c, γ.val c b = if c = b then 1 else 0) (h2 : ∀ j < i, γ.val a j = 0) :
    (y * γ * z).val a i = γ.val a i := by
  have e : ∀ j ≤ a, (y * γ).val a j = γ.val a j := fun j hj => by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hy a a le_rfl]; simp
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [hy a c h.le, if_neg hc.symm, zero_mul]
      · rw [h1 c h j (hj.trans h.le), if_neg (lt_of_le_of_lt hj h).ne', mul_zero]
    · simp
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hz i i le_rfl, e i hi]; simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [e j (h.le.trans hi), h2 j h, zero_mul]
    · rw [hz j i h.le, if_neg hj, mul_zero]
  · simp

theorem main : ConverseTheoremPreliminaries.St_base → PoincareParseval.St_one := by
  intro B k _ _ m u Ω hΩ
  have hc : IsCompact ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω)) := (hΩ.prod hΩ).image (by fun_prop)
  have hC : IsCompact (⋃ a, ⋃ b, (fun g : G k m => g.val a b) '' ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω))) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => hc.image (Units.continuous_val.matrix_elem a b)
  have hF := (B.sa k).2.2.2.2.2 _ hC
  set F := {ξ : k | algebraMap k (Ad k) ξ ∈ ⋃ a, ⋃ b, (fun g : G k m => g.val a b) '' ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω))} with hFd
  let ι := algebraMap k (u.adicCompletion k)
  have hr : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ F, ∀ e : k, e = 0 ∨ e = 1 → x ≠ e → r ≤ ‖ι (x - e)‖ := by
    have hfin : (((fun x => ‖ι (x - 0)‖) '' (F \ {0}) ∪ (fun x => ‖ι (x - 1)‖) '' (F \ {1})) ∪ {1}).Finite :=
      (((hF.diff).image _).union ((hF.diff).image _)).union (Set.finite_singleton _)
    obtain ⟨r, hr, hm⟩ := Set.exists_min_image _ id hfin ⟨1, Or.inr rfl⟩
    refine ⟨r, ?_, hm 1 (Or.inr rfl), ?_⟩
    · rcases hr with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | rfl
      · exact norm_pos_iff.2 ((map_ne_zero ι).2 (sub_ne_zero.2 hx.2))
      · exact norm_pos_iff.2 ((map_ne_zero ι).2 (sub_ne_zero.2 hx.2))
      · exact one_pos
    · rintro x hx e (rfl | rfl) hne
      · exact hm _ (Or.inl (Or.inl ⟨x, ⟨hx, hne⟩, rfl⟩))
      · exact hm _ (Or.inl (Or.inr ⟨x, ⟨hx, hne⟩, rfl⟩))
  obtain ⟨r, r0, r1, hr⟩ := hr
  obtain ⟨t, t0, ht⟩ := ex_small B u r r0
  refine ⟨t, t0, ht.trans_le r1, ?_⟩
  rintro γ h ⟨y, hy, h1⟩ ⟨y', hy', h2⟩ ⟨z, hz, h3⟩ ⟨z', hz', h4⟩
  have k1 : (y' * rat γ * y⁻¹) ∈ (fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω) := ⟨(_, _), ⟨h2, h1⟩, by simp only; group⟩
  have k2 : z' * gv u (rat γ) * z⁻¹ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ u m t := by
    have := (PrincipalCongruenceSubgroup₁₀ B u m t).mul_mem h4 ((PrincipalCongruenceSubgroup₁₀ B u m t).inv_mem h3)
    rw [map_mul] at this
    have e : z' * (gv u (rat γ) * gv u h) * (z * gv u h)⁻¹ = z' * gv u (rat γ) * z⁻¹ := by group
    rwa [e] at this
  have r1 : ∀ a b, (rat γ : G k m).val a b = algebraMap k _ (γ.val a b) := fun _ _ => rfl
  have r2 : ∀ a b, (gv u (rat γ : G k m)).val a b = ι (γ.val a b) := fun a b => ((B.bas k).alg _).2.1 u
  have key : ∀ a : Fin m, ∀ b ≤ a, γ.val a b = if a = b then 1 else 0 := by
    intro a
    induction a using WellFoundedGT.induction with
    | ind a iha =>
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ihb =>
    intro hb
    have z0 : ∀ j < b, γ.val a j = 0 := fun j hj => by rw [ihb j hj (hj.le.trans hb), if_neg (hj.trans_le hb).ne']
    have e1 := ent (γ := (rat γ : G k m)) hy' (uni_inv (B.mat _ m) hy) a b hb
      (fun c hc j hj => by rw [r1, iha c hc j hj]; split_ifs <;> simp) (fun j hj => by rw [r1, z0 j hj, map_zero])
    have e2 := ent (γ := gv u (rat γ : G k m)) hz' (uni_inv (B.mat _ m) hz) a b hb
      (fun c hc j hj => by rw [r2, iha c hc j hj]; split_ifs <;> simp) (fun j hj => by rw [r2, z0 j hj, map_zero])
    have hx : γ.val a b ∈ F := Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, _, k1, by rw [← r1]; exact e1⟩⟩
    by_contra hne
    have h5 := hr _ hx _ (by split_ifs <;> simp) hne
    have h6 := k2.2 a b
    rw [Matrix.sub_apply, e2, r2, Matrix.one_apply] at h6
    have : ι (γ.val a b - if a = b then 1 else 0) = ι (γ.val a b) - if a = b then 1 else 0 := by split_ifs <;> simp
    rw [this] at h5
    linarith
  exact key

end GeneralLinearForms.Proofs₂.PoincareParseval_one
