import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugatePeriodRatio.CoefficientDescent
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
noncomputable section
namespace ArtinAllFieldsProofs.ConjugateCharacterPeriod
open PadicHodge PadicHodge.W ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂ PadicPeriodWeights ClassFieldsTheory.LA Filter Topology
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]

theorem ga_ga_eq_ga_mul (g k : Γ p) (x : BdRScalarExtension p) : ga g (ga k x) = ga (g * k) x :=
  component_ext fun s => by simp only [component_galoisAction, mul_assoc]

theorem exists_period {χ : Γ p → (Qp p)ˣ} {c : Qp p} (root : EichlerShimuraIwahori.HasFrobeniusMatrix (H p) (dgL fun _ : Fin 1 => χ) 2 (Matrix.scalar (Fin 1) c))
    (s : Γ p) :
    ∃ x : BdRScalarExtension p, x ∈ ee p ∧ x ≠ 0 ∧ ∀ g ∈ H p, ga g x = ((χ g * (χ (s⁻¹ * g * s))⁻¹ : (Qp p)ˣ) : Qp p) • x := by
  obtain ⟨w, w1, w2⟩ := EichlerShimuraIwahori.CyclotomicPeriodFrobenius.hasFrobeniusMatrix_scalar_iff.1 root
  obtain ⟨ξ, hξ⟩ := exists_root p
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_teichmuller_element_bcris hξ
  let φ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) φB
  let J : EichlerShimuraIwahori.BQ p →ₐ[Qp p] BdRScalarExtension p := coeffTensorMap (Qp p) (Cris.incl p)
  have inj : Function.Injective J := by
    have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
    have : Module.Flat ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
    exact Module.Flat.lTensor_preserves_injective_linearMap (Cris.incl p).toLinearMap Cris.incl_injective
  have Jg : ∀ g x, J (algClosureTensorMap (σB g) x) = ga g (J x) := fun g x => Cris.cmap_tmap_comm (Cris.incl_σ g) x
  have φσ : ∀ g x, φ (algClosureTensorMap (σB g) x) = algClosureTensorMap (σB g) (φ x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a z => exact congrArg (a ⊗ₜ ·) (galois_frobenius_comm_bcris g z).symm
    | add x y u v => simp only [map_add, u, v]
  have φw : φ (φ w.val) = w.val * algebraMap _ _ c := w2
  have φi : φ (φ ↑w⁻¹) * algebraMap _ _ c = ↑w⁻¹ := by
    have := congrArg φ (congrArg φ w.mul_inv)
    rw [map_mul, map_mul, φw, map_one, map_one] at this
    calc φ (φ ↑w⁻¹) * algebraMap _ _ c = ↑w⁻¹ * (↑w * algebraMap _ _ c * φ (φ ↑w⁻¹)) := by
          rw [← mul_assoc, ← mul_assoc, w.inv_mul, one_mul, mul_comm]
      _ = ↑w⁻¹ := by rw [this, mul_one]
  let u : EichlerShimuraIwahori.BQ p := algClosureTensorMap (σB s) w.val * ↑w⁻¹
  have uu : IsUnit u := (w.isUnit.map _).mul w⁻¹.isUnit
  have φu : φ (φ u) = u := by
    simp only [u, map_mul, φσ, φw]
    rw [AlgHom.commutes, mul_assoc, mul_comm (algebraMap _ _ c), φi]
  let e : EichlerShimuraIwahori.BQ p := 1 ⊗ₜ b
  have φe : φ e = 1 ⊗ₜ (b ^ p) := congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) b1
  have φφe : φ (φ e) = e := congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) b2
  have eg : ∀ g ∈ H p, algClosureTensorMap (σB g) e = e := fun g hg => congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) (b4 g hg)
  have ne : φ e ≠ e := fun h => root_ne hξ <| by
    rw [φe] at h
    have k := congrArg (fun z => cp 1 (J z)) h
    simp only [J, e, coeffTensorMap, Algebra.TensorProduct.map_tmul, component_tmul, map_one, one_mul, map_pow, b3] at k
    simp only [← map_pow, galois_al, AlgEquiv.one_apply] at k
    exact al.injective k
  have ug : ∀ g ∈ H p, ga g (J u) = ((χ g * (χ (s⁻¹ * g * s))⁻¹ : (Qp p)ˣ) : Qp p) • J u := fun g hg => by
    have W : ∀ k ∈ H p, (χ k : Qp p) • ga k (J w.val) = J w.val := fun k hk => by
      have := w1 k hk
      simp only [dgL, Matrix.diagonal_apply_eq] at this
      rw [← Jg, ← map_smul, Algebra.smul_def]
      exact congrArg J this
    have a : ga g (J w.val) = (χ g : Qp p)⁻¹ • J w.val := by
      conv_rhs => rw [← W g hg, inv_smul_smul₀ (Units.ne_zero _)]
    have a' : ga g (J ↑w⁻¹) = (χ g : Qp p) • J ↑w⁻¹ := by
      have h := congrArg (fun z => ga g (J z)) w.inv_mul
      simp only [map_mul, a, map_one] at h
      calc ga g (J ↑w⁻¹) = (χ g : Qp p) • (ga g (J ↑w⁻¹) * (χ g : Qp p)⁻¹ • J ↑w * J ↑w⁻¹) := by
            rw [mul_smul_comm, smul_mul_assoc, smul_inv_smul₀ (Units.ne_zero _), mul_assoc, ← map_mul, w.mul_inv, map_one, mul_one]
        _ = _ := by rw [h, one_mul]
    have k := conj_mem (s := s) hg
    have b : ga g (J (algClosureTensorMap (σB s) w.val)) = (χ (s⁻¹ * g * s) : Qp p)⁻¹ • J (algClosureTensorMap (σB s) w.val) := by
      rw [Jg, ga_ga_eq_ga_mul, show g * s = s * (s⁻¹ * g * s) by group, ← ga_ga_eq_ga_mul, ← map_smul (ga s)]
      conv_rhs => rw [← W _ k, inv_smul_smul₀ (Units.ne_zero _)]
    simp only [u, map_mul, a', b, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [smul_mul_smul_comm, mul_comm]
  have key : ∀ v : EichlerShimuraIwahori.BQ p, φ (φ v) = v → φ v ≠ -v → (∀ g ∈ H p, ga g (J v) = ((χ g * (χ (s⁻¹ * g * s))⁻¹ : (Qp p)ˣ) : Qp p) • J v) →
      ∃ x : BdRScalarExtension p, x ∈ ee p ∧ x ≠ 0 ∧ ∀ g ∈ H p, ga g x = ((χ g * (χ (s⁻¹ * g * s))⁻¹ : (Qp p)ˣ) : Qp p) • x := fun v v2 vn vg => by
    refine ⟨J (v + φ v), ?_, ?_, fun g hg => ?_⟩
    · have f : algClosureTensorMap φB (v + φ v) = v + φ v := by
        change φ (v + φ v) = v + φ v
        rw [map_add, v2, add_comm]
      have hB : IsDomain (Bcris p) := (Cris.regular (⊥ : PadicCoeffField p)).dom
      refine Cris.fixed_induction ?_ (v + φ v) ((Subalgebra.toSubmodule (ee p)).comap J.toLinearMap) fun z hz => ?_
      · intro h
        have := congrArg (Cris.incl p) h
        rw [map_natCast, map_zero, ← map_natCast (al (p := p)), map_eq_zero] at this
        exact hp.1.ne_zero (by exact_mod_cast this)
      · exact tmul_mem_ee _ (Cris.mem_bcrisFrobeniusInvariants_iff.2 ⟨z, hz φB f, rfl⟩)
    · intro h
      exact vn (eq_neg_of_add_eq_zero_right (inj (h.trans J.map_zero.symm)))
    · have hv : algClosureTensorMap (σB g) v = ((χ g * (χ (s⁻¹ * g * s))⁻¹ : (Qp p)ˣ) : Qp p) • v :=
        inj (by rw [Jg, vg g hg, map_smul])
      rw [← Jg, map_add, ← φσ, hv, map_smul, ← smul_add, map_smul]
  by_cases n : φ u = -u
  · refine key (e * u) (by rw [map_mul, map_mul, φu, φφe]) (fun h => ne (uu.mul_right_cancel ?_)) fun g hg => ?_
    · rw [map_mul, n, mul_neg, neg_inj] at h
      exact h
    · rw [map_mul, map_mul, ug g hg, ← Jg, eg g hg, mul_smul_comm]
  · exact key u φu n ug

theorem isChar_of_crys {χ : Γ p → (Qp p)ˣ} (h : Crys (H p) (dgL fun _ : Fin 1 => χ)) : IsChar (H p) χ := by
  obtain ⟨-, m, c⟩ := h.1
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (m a ha b hb)
    simpa [dgL, Matrix.mul_apply] using this
  · exact ((continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).comp_continuousOn c).congr fun g _ => by simp [dgL]

theorem main {χ : Γ p → (Qp p)ˣ} {c : Qp p} (crys : Crys (H p) (dgL fun _ : Fin 1 => χ))
    (root : EichlerShimuraIwahori.HasFrobeniusMatrix (H p) (dgL fun _ : Fin 1 => χ) 2 (Matrix.scalar (Fin 1) c))
    (ht0 : ∀ γ ∈ H p, HasHT (H p) (dgL fun _ : Fin 1 => χ) γ {-1})
    (ht1 : ∀ γ ∉ H p, HasHT (H p) (dgL fun _ : Fin 1 => χ) γ {0})
    (val : ∀ g ∈ H p, (χ g : Qp p) ∈ K p) {s₁ : Γ p} (hs₁ : s₁ ∉ H p) :
    ∃ τ τ' : ArtinSoluble.P.BdRScalarExtension p, τ ∈ ee p ∧ τ' ∈ ee p ∧ τ * τ' = 1 ∧ HasQuadraticFieldCoefficients τ ∧ HasQuadraticFieldCoefficients τ' ∧
      (∀ g ∈ H p, ga g τ = ((χ g * (χ (s₁⁻¹ * g * s₁))⁻¹ : (Qp p)ˣ) : Qp p) • τ) ∧
      (∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ 1 (cp 1 τ) Ω) ∧
      ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ (-1) (cp s₁ τ) Ω := by
  have ho : IsOpen (H p : Set (Γ p)) := crys.1.1
  have hχ := isChar_of_crys crys
  let χc : Γ p → (Qp p)ˣ := fun g => χ (s₁⁻¹ * g * s₁)
  let μ : Γ p → (Qp p)ˣ := fun g => χ g * (χc g)⁻¹
  have hc : IsChar (H p) χc := by
    refine ⟨fun a ha b hb => ?_, hχ.2.comp (by fun_prop) fun g hg => conj_mem hg⟩
    simp only [χc]
    rw [← hχ.1 _ (conj_mem ha) _ (conj_mem hb)]
    exact congrArg χ (by group)
  have hμ : IsChar (H p) μ := char_mul hχ (char_inv hc)
  have valμ : ∀ g ∈ H p, (μ g : Qp p) ∈ K p := fun g hg => by
    simpa [μ, χc] using mul_mem (val g hg) (inv_mem (val _ (conj_mem (s := s₁) hg)))
  obtain ⟨x, xe, x0, xg⟩ := exists_period root s₁
  have cob0 : ∀ x : BdRScalarExtension p, (∀ g ∈ H p, ga g x = (μ g : Qp p) • x) → ∀ g ∈ H p, cob μ⁻¹ g x = 0 := fun x xg g hg => by
    rw [cob_apply, xg g hg, Pi.inv_apply, Units.val_inv_eq_inv_val, inv_smul_smul₀ (Units.ne_zero _), sub_self]
  obtain ⟨y, -, yx⟩ := exists_inv_mem_ee_of_cob_eq_zero ho (char_inv hμ) xe x0 (cob0 x xg)
  obtain ⟨π, π1⟩ := exists_proj p
  obtain ⟨a, ha⟩ := exists_coefficientProjection_smul_ne_zero π π1 yx
  let τ := pr π (a • x)
  have τe : τ ∈ ee p := coefficientProjection_mem_of_mem π (Subalgebra.smul_mem _ xe a)
  have τg : ∀ g ∈ H p, ga g τ = (μ g : Qp p) • τ := fun g hg => by
    simp only [τ]
    rw [← pr_ga_comm, map_smul, xg g hg, smul_comm, coefficientProjection_smul π (valμ g hg)]
  obtain ⟨z, ze, zτ⟩ := exists_inv_mem_ee_of_cob_eq_zero ho (char_inv hμ) τe ha (cob0 τ τg)
  refine ⟨τ, pr π z, τe, coefficientProjection_mem_of_mem π ze, ?_, proj_mem₂ π _, proj_mem₂ π _, τg, ?_⟩
  · rw [mul_comm, ← coefficientProjection_mul_of_hasQuadraticFieldCoefficients π (proj_mem₂ π _), zτ, coefficientProjection_one π π1]
  have W : ∀ t, ∃ n : ℤ, ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ n (cp t τ) Ω ∧ ArtinSoluble.P.wt μ t = (n : Qp p) := fun t => by
    obtain ⟨n, Ω, l, Ω0⟩ := exists_hasLeadingTerm_ne_zero (x := cp t τ) fun h => ha (eq_zero_of_mem_ee_of_component_eq_zero τe h)
    have i : InvMod μ⁻¹ t (n + 1) (cp t τ) := by
      filter_upwards [ev_open ho, eventually_dd_component_eq_component_cob μ⁻¹ t τ] with g hg h
      rw [h, cob0 τ τg g hg, map_zero]
      exact zero_mem _
    have := i.wt ho (char_inv hμ) l Ω0 (by omega)
    rw [wt_inv ho hμ, neg_inj] at this
    exact ⟨n, Ω, Ω0, l, this⟩
  have e00 : ∀ g ∈ H p, ((dgL fun _ : Fin 1 => χ) g).val 0 0 = χ g := fun g _ => by simp [dgL]
  have cw : ∀ t, ArtinSoluble.P.wt μ t = ArtinSoluble.P.wt χ t - ArtinSoluble.P.wt χ (t * s₁) := fun t => by
    have : ArtinSoluble.P.wt μ t = ArtinSoluble.P.wt χ t + ArtinSoluble.P.wt χc⁻¹ t := wt_mul ho hχ (char_inv hc)
    rw [this, wt_inv ho hc, sub_eq_add_neg]
    exact congrArg (fun v => _ + -v) (wtHom_conj (l := fun g => padicLogarithm (χ g : Qp p)) s₁)
  have w0 : ∀ t ∈ H p, ArtinSoluble.P.wt χ t = 1 := fun t ht => by
    simpa using weight_eq_neg_of_hodgeTateWeight ho hχ e00 (ht0 t ht)
  have w1 : ∀ t ∉ H p, ArtinSoluble.P.wt χ t = 0 := fun t ht => by
    simpa using weight_eq_neg_of_hodgeTateWeight ho hχ e00 (ht1 t ht)
  obtain ⟨n, Ω, Ω0, l, hn⟩ := W 1
  obtain ⟨m, Ω', Ω0', l', hm⟩ := W s₁
  rw [cw, one_mul, w0 1 (one_mem _), w1 _ hs₁, sub_zero] at hn
  rw [cw, w1 _ hs₁, w0 _ (sq_mem hs₁), zero_sub] at hm
  have n1 : n = 1 := by exact_mod_cast hn.symm
  have m1 : m = -1 := by exact_mod_cast hm.symm
  subst n1 m1
  exact ⟨⟨Ω, Ω0, l⟩, Ω', Ω0', l'⟩

end ArtinAllFieldsProofs.ConjugateCharacterPeriod
