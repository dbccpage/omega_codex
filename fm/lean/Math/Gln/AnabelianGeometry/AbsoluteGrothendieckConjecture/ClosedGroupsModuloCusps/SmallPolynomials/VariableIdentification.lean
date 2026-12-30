import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.AddingVariables
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.TwistsAndScalings

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m m' h : ℕ}
  (φ : Fin (m + 1) → Fin (m' + 1))

theorem prod_pow_mapDomain {X : Type} [CommMonoid X] (r : Fin (m' + 1) → X) (I : Fin (m + 1) →₀ ℕ) :
    ∏ j, r j ^ Finsupp.mapDomain φ I j = ∏ i, r (φ i) ^ I i := by
  rw [← Finsupp.prod_fintype _ (fun j n => r j ^ n) (by simp), ← Finsupp.prod_fintype _ (fun i n => r (φ i) ^ n) (by simp)]
  exact Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])

theorem rename_Eu_comm (w : Fin (m' + 1) → ℤ) (f : PS m CC) :
    rename φ (WeightedEulerOperator (fun i => w (φ i)) f) = WeightedEulerOperator w (rename φ f) := by
  ext J
  rw [coeff_seriesEuler, coeff_rename, coeff_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI' : Finsupp.mapDomain φ I = J := by simpa using hI
  rw [coeff_seriesEuler, ← hI']
  congr 2
  have := prod_pow_mapDomain φ (fun j => Multiplicative.ofAdd (w j)) I
  apply_fun Multiplicative.toAdd at this
  simpa [mul_comm] using this.symm

theorem rename_exp_single (i : Fin (m + 1)) (c : CC) :
    rename φ (ex (Pi.single i c) : PS m CC) = ex (Pi.single (φ i) c) := by
  have key : ∀ (n : ℕ) (j : Fin (n + 1)), rename (fun _ : Fin 1 => j) (ex (fun _ => c) : PS 0 CC) =
      (ex (Pi.single j c) : PS n CC) := fun n j => by
    have := rename_exp (m := 0) (m' := n) ⟨fun _ => j, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩ (Pi.single j c)
      fun i hi => by simp [show i ≠ j from fun e => hi ⟨0, e.symm⟩]
    have e : (fun _ : Fin 1 => c) = fun _ => (Pi.single j c : Fin (n + 1) → CC) j := by simp
    rw [e]
    exact this
  rw [← key, rename_rename, ← key]
  rfl

theorem rename_exp₂ [CharZero CC] (y : Fin (m + 1) → CC) :
    rename φ (ex y : PS m CC) = ex (∑ i, Pi.single (φ i) (y i)) := by
  rw [expSeries_sum]
  conv_lhs => rw [← Finset.univ_sum_single y, expSeries_sum, map_prod]
  simp only [rename_exp_single]

theorem rename_bound_of_bound [IsUltrametricDist CC] {r : Fin (m' + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {K : ℝ}
    (hg : HasGaussNormLe (fun i => r (φ i)) g K) : HasGaussNormLe r (rename φ g) K := by
  have key : ∀ (J : Fin (m' + 1) →₀ ℕ) (ε : ℝ), 0 ≤ ε →
      (∀ I, Finsupp.mapDomain φ I = J → ‖coeff I g‖ * ∏ i, r (φ i) ^ I i ≤ ε) →
      ‖coeff J (rename φ g)‖ * ∏ i, r i ^ J i ≤ ε := fun J ε hε H => by
    rw [coeff_rename]
    refine Finset.sum_induction _ (fun x : CC => ‖x‖ * ∏ i, r i ^ J i ≤ ε) (fun a b ha hb => ?_) (by simpa using hε)
      fun I hI => ?_
    · refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max a b) (prod_pow_multiIndex_nonneg hr J)).trans ?_
      rcases le_total ‖a‖ ‖b‖ with e | e
      · rwa [max_eq_right e]
      · rwa [max_eq_left e]
    · have hI' : Finsupp.mapDomain φ I = J := by simpa using hI
      rw [← hI', prod_pow_mapDomain]
      exact H I hI'
  refine ⟨?_, fun J => key J K (Le_nonneg (fun i => hr _) hg) fun I _ => hg.2 I⟩
  have h2 := hg.1
  simp only [IsRestricted, finsupp_prod_pow_eq_prod, Metric.tendsto_nhds, Filter.eventually_cofinite] at h2 ⊢
  intro ε hε
  refine ((h2 (ε / 2) (half_pos hε)).image (Finsupp.mapDomain φ)).subset fun J hJ => ?_
  by_contra hc
  refine hJ ?_
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr J))]
  refine (key J (ε / 2) (half_pos hε).le fun I hI => ?_).trans_lt (half_lt_self hε)
  by_contra h3
  refine hc ⟨I, fun h4 => h3 ?_, hI⟩
  rw [Real.dist_0_eq_abs] at h4
  exact (le_abs_self _).trans h4.le

theorem twist_id_eq_rescale (u : Fin (m + 1) → CC) (f : PS m CC) : tw (RingHom.id CC) u f = rescale u f := by
  ext I
  rw [coeff_seriesTwist, coeff_rescale, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem map_onLeaf_of_map_exp {σ : PS m CC →+* PS m' CC} {a : Fin (m + 1) → PS m' CC} (ha : HasSubst a)
    (hσ : ∀ f, σ f = subst a f) (io : ℂ_[p] →+* CC) {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    {β' : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC} (hβ : ∀ x, σ (ex fun i => β i x) = ex fun i => β' i x)
    (f : GaussPointSenTheory.Stmt.padicComplexPowerSeries p h) : σ (onL io β f) = onL io β' f := by
  rw [hσ, onL, subst_comp_subst_apply (onL_hs _) ha, onL]
  congr 1
  funext l
  rw [← hσ, map_sub, map_one, hβ]

def scaledRenameHom (u : Fin (m + 1) → CC) : PS m CC →+* PS m' CC :=
  (rename φ : PS m CC →ₐ[CC] PS m' CC).toRingHom.comp (seriesTwistRingHom (RingHom.id CC) u)

variable (u : Fin (m + 1) → CC)
theorem scaledRenameHom_eq (f : PS m CC) : scaledRenameHom φ u f = rename φ (tw (RingHom.id CC) u f) := rfl
theorem scaledRenameHom_C (c : CC) : scaledRenameHom φ u (C c) = C c := by rw [scaledRenameHom_eq, seriesTwist_C, rename_C]; rfl
theorem scaledRenameHom_X (i : Fin (m + 1)) : scaledRenameHom φ u (X i) = C (u i) * X (φ i) := by
  rw [scaledRenameHom_eq, seriesTwist_X, map_mul, rename_C, rename_X]
theorem scaledRenameHom_Eu_comm (w : Fin (m' + 1) → ℤ) (f : PS m CC) :
    scaledRenameHom φ u (WeightedEulerOperator (fun i => w (φ i)) f) = WeightedEulerOperator w (scaledRenameHom φ u f) := by
  rw [scaledRenameHom_eq, twist_seriesEuler_comm, rename_Eu_comm, scaledRenameHom_eq]
theorem scaledRenameHom_ex [CharZero CC] (y : Fin (m + 1) → CC) :
    scaledRenameHom φ u (ex y) = ex (∑ i, Pi.single (φ i) (u i * y i)) := by
  rw [scaledRenameHom_eq, twist_expSeries, rename_exp₂]; rfl

theorem scaledRenameHom_Le [IsUltrametricDist CC] {r : Fin (m' + 1) → ℝ} {r' : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, r (φ i) * ‖u i‖ ≤ r' i) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r' g K) : HasGaussNormLe r (scaledRenameHom φ u g) K :=
  rename_bound_of_bound φ hr (nu_Le_tw (fun _ => rfl) (fun _ => rfl)
    (Le_mono_r (fun _ => mul_nonneg (hr _) (norm_nonneg _)) hu hg))

variable [CharZero CC] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {β' : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC}
  (hβ : ∀ x, (fun j => β' j x) = ∑ i, Pi.single (φ i) (u i * β i x))
include hβ

theorem scaledRenameHom_onL (io : ℂ_[p] →+* CC) (f : GaussPointSenTheory.Stmt.padicComplexPowerSeries p h) : scaledRenameHom φ u (onL io β f) = onL io β' f := by
  have h1 : seriesTwistRingHom (RingHom.id CC) u (onL io β f) = onL io (fun i x => u i * β i x) f :=
    map_onLeaf_of_map_exp (HasSubst.smul_X u) (fun f => (twist_id_eq_rescale u f).trans (rescale_eq_subst u f)) io
      (fun x => twist_expSeries _ _ _) f
  rw [scaledRenameHom_eq, ← seriesTwistRingHom_apply, h1]
  exact map_onLeaf_of_map_exp (σ := (rename φ : PS m CC →ₐ[CC] PS m' CC).toRingHom) (HasSubst.X_comp φ)
    (fun f => rename_eq_subst φ f) io (fun x => by rw [hβ]; exact rename_exp₂ φ _) f

theorem scaledRenameHom_HLe [IsUltrametricDist CC] {r : Fin (m' + 1) → ℝ} {r' : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, r (φ i) * ‖u i‖ ≤ r' i) {g : PS m CC} {K : ℝ} (hg : DLe β Set.univ r' g K) :
    HLe β' r (scaledRenameHom φ u g) K := by
  obtain ⟨T, v, -, rfl, hv⟩ := hg
  rw [map_sum]
  refine HLe_sum hr _ _ fun a ha => ?_
  rw [map_mul, br, scaledRenameHom_ex, ← hβ]
  exact HLe_ex (fun _ => a) (scaledRenameHom_Le φ u hr hu (hv a ha))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SmallPolynomials
