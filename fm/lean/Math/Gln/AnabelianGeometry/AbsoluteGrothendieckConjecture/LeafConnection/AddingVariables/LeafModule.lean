import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.AddingVariables
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion Filter Topology
noncomputable section
open AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m m' : ℕ}
  (e : Fin (m + 1) ↪ Fin (m' + 1))

def renameFractionFieldHom : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m' CC :=
  IsFractionRing.lift (A := PS m CC) (g := (ik : PS m' CC →+* LeafSeriesFractionField m' CC).comp (rename (R := CC) e).toRingHom)
    (toFraction_injective₂.comp (rename_injective e))

theorem renameFractionFieldHom_algebraMap (f : PS m CC) : renameFractionFieldHom e (ik f) = ik (rename e f) := IsFractionRing.lift_algebraMap _ _

theorem rename_series_ne_zero {f : PS m CC} (hf : f ≠ 0) : rename e f ≠ 0 := fun h =>
  hf (rename_injective e (by rw [h, map_zero]))

theorem renameFractionFieldHom_euler (w : Fin (m' + 1) → ℤ) (x : LeafSeriesFractionField m CC) : renameFractionFieldHom e (EulerDerivationFractionField (fun i => w (e i)) x) = EulerDerivationFractionField w (renameFractionFieldHom e x) := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  rw [fractionEuler_eq_quotient_rule _ x a s hs hx, fractionEuler_eq_quotient_rule w (renameFractionFieldHom e x) (rename e a) (rename e s) (rename_series_ne_zero e hs)
    (by rw [← renameFractionFieldHom_algebraMap, ← map_mul, hx, renameFractionFieldHom_algebraMap])]
  simp only [map_div₀, map_sub, map_mul, map_pow, renameFractionFieldHom_algebraMap, rename_seriesEuler]

theorem renameFractionFieldHom_sK (h0 : e 0 = 0) : renameFractionFieldHom e (sK m CC) = sK m' CC := by
  rw [fractionCoord_eq_algebraMap_X, fractionCoord_eq_algebraMap_X, renameFractionFieldHom_algebraMap, rename_X, h0]

theorem specialize_rename {a : Fin m' → ℕ∞} (ha : ∀ i, a i = ⊤ → i.succ ∉ Set.range e) (f : PS m CC) :
    sp a (rename e f) = rename e f := by
  ext I
  change (if _ then _ else _) = _
  split_ifs with h
  · rfl
  · rcases ex_cases (CC := CC) e I with ⟨J, rfl⟩ | ⟨-, h0⟩
    · exact absurd (fun i hi => Finsupp.embDomain_of_notMem_range _ _ _ (ha i hi)) h
    · exact (h0 f).symm

variable [IsUltrametricDist CC] [CharZero CC] {h : ℕ} {β : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC}
  {r : Fin (m' + 1) → ℝ}

theorem normLe_renameFractionFieldHom_iff (h0 : e 0 = 0) (hβ : ∀ i, i ∉ Set.range e → β i = 0) (hr : ∀ i, 0 ≤ r i) (x : LeafSeriesFractionField m CC) (K : ℝ) :
    NLe β r (renameFractionFieldHom e x) K ↔ NLe (fun i => β (e i)) (fun i => r (e i)) x K := by
  refine ⟨fun ⟨a, g, hx, hg⟩ => ⟨a, killCompl e g, ?_, ?_⟩, fun ⟨a, g, hx, hg⟩ => ⟨a, rename e g, ?_, ?_⟩⟩
  · obtain ⟨f, s, hs, hf⟩ := exists_ne_zero_mul_eq_of_fractionField x
    have h1 : rename e (f * X 0 ^ a) = g * rename e s := by
      apply toFraction_injective₂
      rw [map_mul ik g, ← hx, ← renameFractionFieldHom_algebraMap, ← renameFractionFieldHom_algebraMap, ← renameFractionFieldHom_sK e h0, ← map_pow, ← map_mul, ← map_mul, map_mul ik,
        map_pow, ← hf, fractionCoord_eq_algebraMap_X]
      congr 1; ring
    have h2 := congrArg (killCompl e) h1
    rw [killCompl_rename_app, map_mul, killCompl_rename_app] at h2
    refine mul_right_cancel₀ (toFraction_ne_zero hs) ?_
    rw [← map_mul, ← h2, map_mul, map_pow, ← hf, fractionCoord_eq_algebraMap_X]; ring
  · simp only [h0]; exact holomorphicBound_killCompl e hr hg
  · rw [← renameFractionFieldHom_sK e h0, ← map_pow, ← map_mul, hx, renameFractionFieldHom_algebraMap]
  · simp only [h0] at hg; exact hle_rename e hβ hr hg

theorem a2_acts_of (M : Dat p) (io : ℂ_[p] →+* CC) {β : Fin (m' + 1) → (Fin M.h → ℤ_[p]) → CC}
    (w : Fin (m' + 1) → ℤ) (h0 : e 0 = 0) (hβ : ∀ i, i ∉ Set.range e → β i = 0) (hr : ∀ i, 0 ≤ r i)
    {a : Fin m' → ℕ∞} (ha : ∀ i, a i = ⊤ → i.succ ∉ Set.range e) {Γ : Finset CC} {μ : ℝ}
    (H : ∃ K0 : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (ψ : Fin M.R → LeafSeriesFractionField m' CC) (K : ℝ), PLe Γ μ P B →
      ψ ∈ (M.lf io β w).W1 → (∀ i, ∃ f g : PS m' CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ ψ i * ik g = ik f) →
      (M.lf io β w).Bd r ψ K → (M.lf io β w).Bd r ((M.lf io β w).pol P ψ) (K0 * B * K)) :
    (M.lf io (fun i => β (e i)) fun i => w (e i)).Acts (fun i => r (e i)) Γ μ := by
  obtain ⟨K0, H⟩ := H
  set L := M.lf io (fun i => β (e i)) fun i => w (e i) with hL
  set L' := M.lf io β w with hL'
  have hd : ∀ i, renameFractionFieldHom e (L.dK i) = L'.dK i := fun i =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (rename_leafRestriction e io β hβ _))
  have hT : ∀ i j, renameFractionFieldHom e (ik (L.T i j)) = ik (L'.T i j) := fun i j =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (rename_leafRestriction e io β hβ _))
  have hρ : ∀ k j, renameFractionFieldHom e (ik (L.ρ k j)) = ik (L'.ρ k j) := fun i j =>
    (renameFractionFieldHom_algebraMap e _).trans (congrArg ik (rename_leafRestriction e io β hβ _))
  have hB : ∀ ψ K, L'.Bd r (fun i => renameFractionFieldHom e (ψ i)) K ↔ L.Bd (fun i => r (e i)) ψ K := fun ψ K =>
    forall₂_congr fun i j => by
      rw [← hd, ← hd, ← map_mul, ← map_mul, ← map_sub]; exact normLe_renameFractionFieldHom_iff e h0 hβ hr _ K
  have hna : ∀ ψ, L'.na (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.na ψ i) := fun ψ => by
    funext i
    simp only [LeafModule₂.na, LeafModule₂.LeafThetaConnection, Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_sum, map_inv₀, renameFractionFieldHom_sK e h0, hT]
    congr 2
    exact (renameFractionFieldHom_euler e w _).symm
  have hit : ∀ k ψ, L'.na^[k] (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.na^[k] ψ i) := fun k => by
    induction k with
    | zero => intro ψ; rfl
    | succ k ih => intro ψ; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hna, ih]
  have polarization_condition : ∀ P ψ, L'.pol P (fun i => renameFractionFieldHom e (ψ i)) = fun i => renameFractionFieldHom e (L.pol P ψ i) := fun P ψ => by
    funext i
    simp only [LeafModule₂.pol, Polynomial.sum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      renameFractionFieldHom_algebraMap, rename_C, hit]
  refine ⟨K0, fun P B ψ K hP hψ hb => ?_⟩
  rw [← hB, ← polarization_condition]
  refine H P B _ K hP ((mem_W1 _ _).2 fun k => ?_) (fun i => ?_) ((hB ψ K).2 hb)
  · have := congrArg (renameFractionFieldHom e) ((mem_W1 _ _).1 hψ k)
    simpa only [map_sum, map_mul, hρ, map_zero] using this
  · obtain ⟨f, s, hs, hf⟩ := exists_ne_zero_mul_eq_of_fractionField (ψ i)
    exact ⟨rename e f, rename e s, specialize_rename e ha f, specialize_rename e ha s, rename_series_ne_zero e hs,
      by rw [← renameFractionFieldHom_algebraMap, ← map_mul, hf, renameFractionFieldHom_algebraMap]⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
