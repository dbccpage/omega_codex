import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part13

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (ro ro_apply_eq_sum PeriodsOfPower Cov qb disjoint_periods_ker_funLeft exists_ro_comp_injective_and_spanning not_linearIndependent_logarithms det_pi_comp_proj cov_pi comp_eq_comp_of_mem_span)
open scoped Quaternion
theorem exists_addMonoidHom_sum_apply {l : ℕ} [Fact l.Prime] {Z E : Type} [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E] (m : ℕ) (L : AddSubgroup (Z →ₗ[ℚ_[l]] E)) : ∃ B : (Fin m → L) →+ (Fin m → Z) →ₗ[ℚ_[l]] E, ∀ j v, B j v = ∑ i, (j i).1 (v i) :=
  ⟨.mk' (fun j => ∑ i, (j i).1 ∘ₗ .proj i) fun _ _ => by simp [LinearMap.add_comp, Finset.sum_add_distrib], fun _ _ => by simp⟩
set_option maxHeartbeats 1600000 in
theorem few_logarithms_of_nl_p0_up (nl : ProPGrothendieckLemmas.TorsionRankAndQuaternionAction) (p0 : ProPGrothendieckLemmas.P0) (up : ProPGrothendieckLemmas.PullbacksCommuteWithFrobenius) : ProPGrothendieckLemmas.ForallModelCharts fun l _ _ _ _ _ _ _ _ _ a ε k Λ M τ _ S X => (∃ n u u' N, PadicSections.G.LocalCurveModels.IsRationalDualBasisFamily (n := n) M k τ a u u' N) → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (m n : ℕ) (ι : Fin m → V →ₗ[ℚ_[l]] S.Z) (g : Au l → End ℚ_[l] V),
  finrank ℚ_[l] V = 2 * n → (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ i, ι i ∘ₗ g σ = S.V.g σ ∘ₗ ι i) → (∀ i v, (∃ c : ℕ, l ^ c • S.at (ι i v) 0 = 0) ∧ S.V.π (ι i v) = ((ε : ℤ) * l) ^ Λ.f • ι i v) →
  (∃ j : Fin (4 * n) → Fin m → InducedHomLattice X Λ.E, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ ι i) → (∀ j : Fin (4 * n + 1) → Fin m → InducedHomLattice X Λ.E, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ ι i) →
  ∀ z : Fin (n + 1) → Fin m → S.Z, (∀ q, (∀ i, S.V.π (z q i) = ((ε : ℤ) * l) ^ Λ.f • z q i) ∧ ∀ j : Fin m → InducedHomLattice X Λ.E, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 (z q i) = 0) → ¬ LinearIndependent ℂ_[l] fun q i => S.C.co (lg0 S (z q i)) := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X bl V _ _ _ m n ι g fr dt hι ⟨j, h1⟩ h2 z hz li
  obtain ⟨μ, ν, φ, q, Q⟩ := exists_qd_of_nl Λ nl
  obtain ⟨c1, c2⟩ := fullSpacePeriods_cov X Q up p0 bl
  have l0 {z : S.Z} {c : ℕ} (o : l ^ c • S.at z 0 = 0) : lg0 S z = 0 := log_eq_zero_of_prime_pow_torsion hN1 hN3 S.C.toCe (bundledCover_splitting_padic_condition hL3 S) S.V.L S.V.md.2.2.1 _ (z.1 0).2 c o
  by_cases e : ∀ j ∈ InducedHomLattice X Λ.E, j = 0
  · obtain ⟨T, _, J, J', u, v⟩ := c1
    refine li.ne_zero 0 (funext fun i => ?_)
    rw [(u _ ((hz 0).1 i)).trans (Finset.sum_eq_zero fun s _ => (congrArg (J' s) (LinearMap.congr_fun (e _ (v s).1) _)).trans (map_zero _)), l0 (c := 0) (one_smul _ _), map_zero]; rfl
  obtain ⟨y, e⟩ := not_forall.1 e
  replace p0 := (c2 y (of_not_imp e)).2.2 (not_of_not_imp e)
  have := exists_addMonoidHom_sum_apply m (InducedHomLattice X Λ.E)
  obtain ⟨B, hB⟩ := this
  have bi (j) : B j ∘ₗ .pi ι = ∑ i, (j i).1 ∘ₗ ι i := LinearMap.ext fun v => (hB j _).trans (LinearMap.sum_apply _ (fun i => (j i).1 ∘ₗ ι i) v).symm
  obtain ⟨β, d1, d2, d3⟩ := exists_ro_comp_injective_and_spanning Q.2.2.1 Q.2.2.2.1 Q.2.2.2.2.1 (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.1 Q.2.2.2.2.2.1 B.range
    (by rintro _ ⟨j, rfl⟩ s; exact ⟨fun i => ⟨_, (c2 _ (j i).2).1 s⟩, LinearMap.ext fun v => (hB _ v).trans ((congrArg (Λ.Y.I s) (hB j v)).trans (map_sum ..)).symm⟩) (.pi ι) ⟨fun s => ⟨_, j s, rfl⟩, by simpa only [bi] using h1⟩ fun x o => by
      choose j e using fun s => (x s).2
      exact h2 j (by simpa only [← bi, e] using o)
  obtain ⟨dj, bd, -⟩ := periods_dependent_and_equivariant_maps_factor Q (g := g) p0 (by rw [Fintype.card_fin, fr]) (fun σ o => by rw [Fintype.card_fin, (dt σ o).1]) (fun σ o v s => (congrArg (β · s) (funext fun i => LinearMap.congr_fun ((dt σ o).2 i) v)).trans (LinearMap.congr_fun
    (comp_eq_comp_of_mem_span (g := (S.V.g σ).compLeft _) (by rintro _ ⟨j, rfl⟩; exact LinearMap.ext fun v => (hB j _).trans ((Finset.sum_congr rfl fun i _ => LinearMap.congr_fun ((c2 _ (j i).2).2.1 σ o) _).trans ((congrArg (Λ.E.V.g σ) (hB j v)).trans (map_sum ..)).symm)) _
      (Submodule.span_le_restrictScalars (RationalSubfieldOfPadics l) ℚ_[l] _ (d1 s))) (LinearMap.pi ι v))) d2
  refine not_linearIndependent_logarithms (𝓕 := pkF l) (t := Λ.E.V.g) p0 (show HoldsOnOpenSubgroup₂ _ from ⟨k, commute_galois_action Q⟩) (pkT Λ) (cov_pi fun _ : Fin m => c1) ?_ d2 d3 dj bd (fun v => ⟨fun i => (hι i v).2, fun γ => (r_th _ _).trans ((hι γ.1 v).1.elim fun c o => (congrArg (po <| S.C.co ·) (l0 o) ▸ congrArg (po · γ.2) S.C.co.map_zero :))⟩) (by simp) z
    (fun s => ⟨(hz s).1, by rintro _ ⟨j, rfl⟩ o; exact (hB j _).trans ((hz s).2 j ((bi j).symm.trans o))⟩) (.of_comp (.pi fun i => .pi fun j => .pi fun t : ℤ => if t < 0 then .proj ⟨i, j, (-t - 1).toNat⟩ else 0) ?_)
  · rintro _ ⟨i, j, o, rfl⟩
    exact ⟨Pi.single i ⟨j, o⟩, LinearMap.ext fun v => (hB _ v).trans ((Finset.sum_eq_single i (fun y _ u => by rw [Pi.single_eq_of_ne u]; rfl) (by simp)).trans (by rw [Pi.single_eq_same]; rfl))⟩
  refine (congrArg (fun v : Fin (n + 1) → Fin m → LaurentCoefficientFamily r ℂ_[l] => LinearIndependent ℂ_[l] v) (funext fun s => funext fun i => funext fun j => funext fun t => ?_)).mpr li
  simp only [comp_apply, LinearMap.pi_apply]
  split_ifs with o
  · exact (r_th _ _).trans (congrArg (S.C.co _ j) (by dsimp only; omega))
  exact (((S.C.ft _).2.2.2.1 (projection_log_eq_log _)).1 j t (not_lt.1 o)).symm
end ProPGrothendieck.ProPGrothendieckLemmas.L
