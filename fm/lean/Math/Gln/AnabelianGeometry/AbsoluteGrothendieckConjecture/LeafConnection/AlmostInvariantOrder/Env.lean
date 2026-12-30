import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.LogarithmicDerivative

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g}
open AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries

theorem almostInvariantOrder_lemma2 {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ}
    (hr : ∀ i, 0 ≤ r i) (f : MvPolynomial (Fin (m + 1)) CC) : ∃ K, HasGaussNormLe r (f : PS m CC) K := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨_, by rw [MvPolynomial.coe_C]; exact gaussLe_C a⟩
  | add f g hf hg =>
    obtain ⟨K, hK⟩ := hf
    obtain ⟨L, hL⟩ := hg
    exact ⟨_, by rw [MvPolynomial.coe_add]; exact gaussLe_add hr hK hL⟩
  | mul_X f i hf =>
    obtain ⟨K, hK⟩ := hf
    exact ⟨_, by rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact gaussLe_mul hr hK (gaussLe_X hr i)⟩

theorem almostInvariantOrder_lemma1 {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0) (w : Fin (m + 1) → ℤ) (σ : Y.Γ)
    (f : MvPolynomial (Fin (m + 1)) G.CC) : ((galoisTwistPolynomial Y w σ f : MvPolynomial (Fin (m + 1)) G.CC) : PS m G.CC) =
      Y.act w σ (f : PS m G.CC) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C, galois_act_C]; simp [galoisTwistPolynomial]
  | add f g hf hg =>
    rw [MvPolynomial.coe_add, ← galoisActRingHom_apply, map_add, galoisActRingHom_apply, galoisActRingHom_apply, ← hf, ← hg]
    simp [galoisTwistPolynomial]
  | mul_X f i hf =>
    rw [MvPolynomial.coe_mul, ← galoisActRingHom_apply, map_mul, galoisActRingHom_apply, galoisActRingHom_apply, ← hf, MvPolynomial.coe_X,
      galois_act_X]
    simp [galoisTwistPolynomial]

theorem almostInvariantOrder_lemma6 {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ}
    (hr : ∀ i, 0 ≤ r i) (F : Subfield CC) {f : PS m CC} (hf : IsRestricted r f) (hF : ∀ I, coeff I f ∈ F)
    {η : ℝ} (hη : 0 < η) : ∃ P : MvPolynomial (Fin (m + 1)) F,
      HasGaussNormLe r (f - ((MvPolynomial.map F.subtype P : MvPolynomial (Fin (m + 1)) CC) : PS m CC)) η := by
  classical
  have h1 := hf
  unfold MvPowerSeries.IsRestricted at h1
  simp only [finsupp_prod_pow_eq_prod] at h1
  have h2 := Filter.eventually_cofinite.1 (h1.eventually (gt_mem_nhds hη))
  refine ⟨∑ I ∈ h2.toFinset, MvPolynomial.monomial I ⟨coeff I f, hF I⟩, ?_, fun I => ?_⟩
  · obtain ⟨K, -, hK⟩ := Le_of_restr hf
    obtain ⟨L, hL⟩ := almostInvariantOrder_lemma2 hr (MvPolynomial.map F.subtype
      (∑ I ∈ h2.toFinset, MvPolynomial.monomial I (⟨coeff I f, hF I⟩ : F)))
    exact (gaussLe_sub hr hK hL).1
  · rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · simpa using hη.le
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hI
      simpa using hI.le

structure rr_Env (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ) where
  E : Type
  [i1 : NontriviallyNormedField E]
  [i2 : IsUltrametricDist E]
  [i3 : CompleteSpace E]
  R : Subring (PS m G.CC)
  j : R →+* E
  ψ : Y.Γ → E →+* E
  pR : MvPolynomial (Fin (m + 1)) G.CC →+* R
  almostInvariantOrderField2 : ∀ f, (pR f : PS m G.CC) = f
  AlmostInvariantOrderField1 : ∀ F, GroupRingImage₂ B.β F Set.univ ≤ R
  norm_j : ∀ f, ‖j f‖ = ν f
  inj : ∀ f, j f = 0 → f = 0
  le : ∀ a u K, HasGaussNormLe r u K → ν (br B.β a * u) ≤ K
  gs : ∀ f : MvPolynomial (Fin (m + 1)) G.CC, ν f = polyGaussNorm₂ r f
  nbr : ∀ a, ν (br B.β a) = 1
  iso : ∀ σ z, ‖ψ σ z‖ = ‖z‖
  ψ_j : ∀ (σ : Y.Γ) (f f' : R), (f' : PS m G.CC) = Y.act B.wt σ f → ψ σ (j f) = j f'

attribute [instance] rr_Env.i1 rr_Env.i2 rr_Env.i3

theorem rr_env (hI : IsNormProperties p) (hP : FractionFieldNormCompletion) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (r : Fin (m + 1) → ℝ)
    (ν : PS m G.CC → ℝ) (hG : Gen B.β r) (hN : IsMultiplicativeSpectralNorm B.β r ν) : Nonempty (rr_Env B Y r ν) := by
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  obtain ⟨-, hg, hb, hz, ht, -⟩ := hI G.CC G.io m B.h B.β r ν (beta_isLinear B) hG hN
  let R : Subring (PS m G.CC) := characterSumSubring₂ hr (beta_map_add B) ⊤
  have hR : ∀ f, f ∈ R ↔ f ∈ CharacterSumFunctions B.β Set.univ r := fun f => Iff.rfl
  have hle : ∀ a u K, HasGaussNormLe r u K → ν (br B.β a * u) ≤ K := fun a u K h =>
    hN.2.1 _ _ (Le_nonneg hr h) (DLe_bracket_mul (Set.mem_univ _) h)
  have hact : ∀ (σ : Y.Γ), ∀ f ∈ R, Y.act B.wt σ f ∈ R ∧ ν (Y.act B.wt σ f) = ν f := fun σ f hf =>
    ht (MulSemiringAction.toRingEquiv Y.Γ G.CC σ) (fun i => Y.ch σ (B.wt i))
      (B.ρ ⟨Y.res σ, Y.res_mem σ⟩).toEquiv (Y.isom σ) (fun i => norm_gal_ch_eq_one Y σ _)
      (fun i a => beta_ac B Y σ i a) f hf
  have h0 : ν 0 = 0 := le_antisymm (hN.2.1 0 0 le_rfl DLe_zero_series) (hN.1 0 R.zero_mem).1
  have hC : ∀ c : G.CC, (C c : PS m G.CC) ∈ R := fun c => C_mem_characterSumFunctions₂ (beta_0 B) (Set.mem_univ _) c
  obtain ⟨E, i1, i2, i3, j, hj, -, hψ⟩ := hP R (fun f => ν f) (fun f g => ((hN.1 f f.2).2 g g.2).1)
    (fun f g => ((hN.1 f f.2).2 g g.2).2) (fun f => (hN.1 f f.2).1)
    (fun f => ⟨fun h => Subtype.ext (hz f f.2 h), fun h => by subst h; exact h0⟩)
    ⟨⟨C (p : G.CC), hC _⟩, fun h => by
      have h1 := congrArg constantCoeff (hz _ (hC _) h)
      rw [constantCoeff_C, map_zero] at h1
      exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h1), by
      have h1 := hle 0 _ _ (gaussLe_C (p : G.CC))
      rw [bracket_zero_eq_one (beta_0 B), one_mul, G.norm_p] at h1
      exact (h1.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).ne⟩
  have hψ' := fun σ : Y.Γ => hψ ((galoisActRingHom Y B.wt σ).restrict R R fun f hf => (hact σ f hf).1)
    fun f => (hact σ f f.2).2
  choose ψ hiso hψj using hψ'
  have hp : ∀ f : MvPolynomial (Fin (m + 1)) G.CC, (f : PS m G.CC) ∈ R := fun f => by
    obtain ⟨K, hK⟩ := almostInvariantOrder_lemma2 hr f
    exact ⟨K, DLe_of_Le_of_zero_mem (beta_0 B) (Set.mem_univ _) hK⟩
  exact ⟨{ E := E, R := R, j := j, ψ := ψ
           pR := (MvPolynomial.coeToMvPowerSeries.ringHom).codRestrict R hp
           almostInvariantOrderField2 := fun f => rfl
           AlmostInvariantOrderField1 := fun F => groupRing_le_characterSumSubring hr (beta_map_add B) ⊤ F
           norm_j := hj
           inj := fun f h => Subtype.ext (hz f f.2 (by rw [← hj, h, norm_zero]))
           le := hle
           gs := fun f => hg _ (almostInvariantOrder_lemma2 hr f).choose_spec.1
           nbr := hb
           iso := hiso
           ψ_j := fun σ f f' h => by rw [hψj]; exact congrArg j (Subtype.ext h.symm) }⟩

theorem almostInvariantOrder_lemma3 {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {CC : Type} [NormedField CC]
    [IsUltrametricDist CC] (f : Γ → CC → CC) (hm : ∀ σ τ x, f (σ * τ) x = f σ (f τ x)) (h1 : ∀ x, f 1 x = x)
    (hi : ∀ σ x y, dist (f σ x) (f σ y) = dist x y) (x : CC) (hc : Continuous fun σ => f σ x) :
    Tendsto (fun σ => f σ x) (openSubgroupFilter Γ) (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Subgroup Γ :=
    { carrier := {σ | dist (f σ x) x < ε}
      one_mem' := by simpa [h1] using hε
      mul_mem' := fun {a b} ha hb => by
        change dist (f (a * b) x) x < ε
        refine (IsUltrametricDist.dist_triangle_max _ (f a x) _).trans_lt (max_lt ?_ ha)
        rw [hm, hi]; exact hb
      inv_mem' := fun {a} ha => by
        change dist (f a⁻¹ x) x < ε
        rw [← hi a, ← hm, mul_inv_cancel, h1, dist_comm]; exact ha }
  exact ⟨U, isOpen_lt (hc.dist continuous_const) continuous_const, subset_rfl⟩

theorem almostInvariantOrder_lemma5 {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0) (c : G.CC) :
    Tendsto (fun σ : Y.Γ => σ • c) (openSubgroupFilter Y.Γ) (𝓝 c) :=
  almostInvariantOrder_lemma3 (fun (σ : Y.Γ) x => σ • x) mul_smul (one_smul _)
    (fun σ x y => by rw [dist_eq_norm, dist_eq_norm, ← smul_sub, Y.isom]) c (Y.orbit c)

theorem almostInvariantOrder_lemma4 {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0) (w : ℤ) :
    Tendsto (fun σ : Y.Γ => Y.ch σ w) (openSubgroupFilter Y.Γ) (𝓝 1) := by
  have := almostInvariantOrder_lemma3 (fun (σ : Y.Γ) x => Y.ch σ w * x)
    (fun σ τ x => by simp only [Gal.ch, map_mul, Subgroup.coe_mul, padicComplex_chi_mul, mul_zpow, mul_assoc])
    (fun x => by simp only [Gal.ch, map_one, OneMemClass.coe_one, padicComplex_chi_one, one_zpow, one_mul])
    (fun σ x y => by rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_gal_ch_eq_one, one_mul]) 1 (by
      simp only [mul_one, ch_eq_io_chi_zpow]
      exact (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).continuous.comp
        ((continuous_chi_zpow w).comp (continuous_subtype_val.comp Y.res_cont)))
  simpa only [mul_one] using this

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
