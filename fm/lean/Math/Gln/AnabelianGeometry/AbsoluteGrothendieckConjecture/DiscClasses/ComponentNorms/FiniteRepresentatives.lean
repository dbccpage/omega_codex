import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.ExponentialOnDiscs

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ}

theorem exists_natCast_vector_sub_eq_prime_pow_smul (k : ℕ) (a : Fin h → ℤ_[p]) : ∃ (n : Fin h → Fin (p ^ k)) (c : Fin h → ℤ_[p]),
    a - (fun l => ((n l : ℕ) : ℤ_[p])) = (p : ℤ_[p]) ^ k • c := by
  have H : ∀ l, ∃ c : ℤ_[p], c * (p : ℤ_[p]) ^ k = a l - (PadicInt.appr (a l) k : ℤ_[p]) := fun l =>
    Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k (a l))
  choose c hc using H
  refine ⟨fun l => ⟨PadicInt.appr (a l) k, PadicInt.appr_lt _ _⟩, c, ?_⟩
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hc l, mul_comm]

theorem sys_exists {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} (hR : Rg β r) :
    ∃ Ξ, Sys β r Ξ := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨k, hk⟩ := exists_p_pow_norm_lt_expConvergenceRadius hR
  have hr : ∀ i, 0 ≤ r i := fun i => (hR.gen i).1.le
  let S : Finset (Fin h → ℤ_[p]) :=
    Finset.univ.image (fun n : Fin h → Fin (p ^ k) => fun l => ((n l : ℕ) : ℤ_[p]))
  let E : Fin (m + 1) → (Fin h → ℤ_[p]) → (Fin h → ℤ_[p]) → Prop := fun i a b =>
    r i * ‖β i a - β i b‖ < expConvergenceRadius p
  have Erefl : ∀ i a, E i a a := fun i a => by simp [E, hom]
  have Esymm : ∀ i a b, E i a b → E i b a := fun i a b hab => mul_norm_sub_lt_expConvergenceRadius_symm hab
  have Etrans : ∀ i a b c, E i a b → E i b c → E i a c := fun i a b c h1 h2 => mul_norm_sub_lt_expConvergenceRadius_trans (hr i) h1 h2
  have cov : ∀ i a, ∃ s ∈ S, E i a s := fun i a => by
    obtain ⟨n, c, hc⟩ := exists_natCast_vector_sub_eq_prime_pow_smul k a
    refine ⟨_, Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩, ?_⟩
    show r i * ‖β i a - β i _‖ < expConvergenceRadius p
    rw [← thickLeaf_beta_sub hR.add, hc]
    exact hk i c
  let f : Fin (m + 1) → (Fin h → ℤ_[p]) → (Fin h → ℤ_[p]) := fun i s =>
    Classical.epsilon (fun t => t ∈ S ∧ E i t s)
  have hf : ∀ i s, s ∈ S → f i s ∈ S ∧ E i (f i s) s := fun i s hs =>
    Classical.epsilon_spec (p := fun t => t ∈ S ∧ E i t s) ⟨s, hs, Erefl i s⟩
  have hfe : ∀ i s s', E i s s' → f i s = f i s' := fun i s s' hss => by
    have : (fun t => t ∈ S ∧ E i t s) = (fun t => t ∈ S ∧ E i t s') := by
      funext t
      exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, Etrans i _ _ _ h2 hss⟩,
        fun ⟨h1, h2⟩ => ⟨h1, Etrans i _ _ _ h2 (Esymm i _ _ hss)⟩⟩
    simp only [f, this]
  refine ⟨fun i => S.image (f i), fun i a => ?_⟩
  obtain ⟨s, hs, has⟩ := cov i a
  refine ⟨f i s, ⟨Finset.mem_image.mpr ⟨s, hs, rfl⟩, Etrans i _ _ _ has (Esymm i _ _ (hf i s hs).2)⟩, ?_⟩
  rintro ξ ⟨hξ, haξ⟩
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hξ
  refine hfe i s' s ?_
  exact Etrans i _ _ _ (Esymm i _ _ (hf i s' hs').2)
    (Etrans i _ _ _ (Esymm i _ _ haξ) has)
