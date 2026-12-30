import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.ForMathlib.Compatibility.ShortNames
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.FiniteVectorDecomposition
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π) {𝕜 : Type} [RCLike 𝕜]
def Decomp (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (A : URep (GL (Fin n) 𝕜)) : Prop :=
  ∀ x, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → ∃ (m : ℕ) (ι : Fin m → A.E →L[ℂ] D.E.E) (u : Fin m → KFiniteVectorSpace A),
    x = ∑ i, ι i (u i).1 ∧ ∀ i, (∀ g y, ι i (A.ρ g y) = D.E.ρ (j g) (ι i y)) ∧
      ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (ι i v.1)
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem decomp (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
    ∃ A, Decomp D ((MonoidHom.inl _ _).comp j0) A := by
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    obtain ⟨E, ip, hE, P⟩ := D.pk (flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (archimedeanMatrixGroup K n).cpt (adm_of (archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (NumberFieldFlath.ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
        ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
          by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
    refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
    have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
    rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    refine s2 (this.resolve_left fun h => ?_)
    simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨(Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  refine ⟨A, fun x kx => ?_⟩
  set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ U := kx
  let L : U →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) A (LinearMap.range L)
  let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
  have ad : ∀ b g y, adjoint (Φ b).1 (D.E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
  have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
    show ⟪_, U.starProjection _⟫_ℂ = _
    rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show D.E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, jK _ k.2, rfl⟩)]))
  have WV : W0 ≤ KFiniteVectorSpace A := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact kx.map (π' := ur A) (adjoint (Φ b).1).toLinearMap fun k hk => ⟨_, jK k hk, (ad b k x).symm⟩)
  let u := stdOrthonormalBasis ℂ W0
  have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  let β : A.E → B.E →L[ℂ] D.E.E := fun a => LinearMap.mkContinuous
    { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
  have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
    obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
    refine sub_eq_zero.1 (total D.E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
    · rintro g _ ⟨b, a, rfl⟩
      refine Submodule.subset_span ⟨B.ρ ⟨_, dec g⟩ b, A.ρ (p g.1) a, ?_⟩
      rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
    · rintro _ ⟨b, a, rfl⟩
      have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
        adjoint_inner_right] at this
      rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
  refine ⟨_, fun i => (Φ (adjoint (β (u i).1) x)).1, fun i => ⟨_, WV (u i).2⟩, ex, fun i => ⟨(Φ _).2, ?_⟩⟩
  have kc : IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (adjoint (β (u i).1) x) := kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
    fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  beta_reduce
  generalize adjoint (β (u i).1) x = c at kc
  have kf : ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ((Φ c).1 v.1) := fun v => by
    set Z := Submodule.span ℂ ((fun k => B.ρ k c) '' {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n})
    have : FiniteDimensional ℂ Z := kc
    have : FiniteDimensional ℂ (sp A v.1) := v.2
    let b2 : Z →ₗ[ℂ] sp A v.1 →ₗ[ℂ] D.E.E := LinearMap.mk₂ ℂ (fun b a => (Φ b.1).1 a.1) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift b2)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := k2 _ (mem_KA'.1 hk).1
    refine ⟨(⟨_, Submodule.subset_span ⟨⟨_, dec k⟩, mul_mem (inv_mem (jK _ m)) hk, rfl⟩⟩ : Z) ⊗ₜ
      ⟨_, kSpan_invariant A _ _ m _ (mem_kSpan_self A _)⟩, ?_⟩
    show (Φ (B.ρ _ c)).1 (A.ρ _ v.1) = D.E.ρ k _
    rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
  exact kf
theorem chi {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} (jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) {e : ℝ}
    (he : ∀ g, tG (j g) = e * Real.log ‖g.val.det‖) : Ch fun g => Complex.exp (D.s * tG (j g)) :=
  ⟨⟨fun x => Complex.exp (D.s * (e * Real.log ‖(of x).det‖ : ℝ)), fun x hx =>
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm 𝕜 hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (he g)⟩,
    fun a b => by simp only [map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [tG_eq_zero_of_mem_KA (jK k hk)]⟩
def Good (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) : Prop := Continuous j ∧
  (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ k' ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, j k = (k', 1)) ∧ (Ch fun g => Complex.exp (D.s * tG (j g))) ∧ ∃ A, Decomp D j A
set_option backward.isDefEq.respectTransparency false in
theorem good_of (j0 : GL (Fin n) 𝕜 →* NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {e : ℝ}
    (he : ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖) : Good D ((MonoidHom.inl _ _).comp j0) :=
  ⟨(Continuous.prodMk_left 1).comp cj, fun k hk => ⟨_, k1 k hk, rfl⟩,
    chi D (fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩) he, decomp D tp j0 p cj cp pj cm k1 k2⟩
theorem good_jR (w) : Good D (jR w) := by
  classical
  refine good_of D ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) (continuous_fst.comp (continuous_realPlaceEmbedding₂ w))
    ((continuous_apply w).comp continuous_fst) (by simp)
    (fun a b h => Prod.ext (funext fun u => ?_) (by simp)) (fun k hk => ⟨fun u _ => ?_, one_mem _⟩)
    (fun k hk => hk.1 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹) fun g => ?_
  · by_cases e : u = w
    · subst e; simp [show b.1 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one]
theorem good_jC₂ (w) : Good D (jC w) := by
  classical
  refine good_of D ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
    ((continuous_apply w).comp continuous_snd) (by simp)
    (fun a b h => Prod.ext (by simp) (funext fun u => ?_)) (fun k hk => ⟨one_mem _, fun u _ => ?_⟩)
    (fun k hk => hk.2 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) fun g => ?_
  · by_cases e : u = w
    · subst e; simp [show b.2 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
theorem fac_bd (σ : URep (GL (Fin n) 𝕜)) (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) :
    ∃ R : ℝ, 0 < R ∧ ∀ m : ℕ, ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * R ^ m * m ! := by
  obtain ⟨N, hN, hu⟩ := gr_ex σ u
  obtain ⟨c0, c00, hc⟩ := gr_step σ
  obtain ⟨R, hR, hb⟩ := gr_bd σ X
  have k : ∀ m : ℕ, Gr σ (N + m * c0) ((DL σ X ^ m) u) ∧ ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + c0)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using hc _ (by positivity) _ ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * c0) ≤ (1 + N + c0) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + c0) * (m + 1)) * (‖u‖ * (R * (1 + N + c0)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  exact ⟨_, by positivity, fun m => (k m).2⟩
theorem orth_sum (σ : URep (GL (Fin n) 𝕜)) (X : Mx 𝕜 n) {r : ℕ} (u : Fin r → KFiniteVectorSpace σ) (v : Fin r → σ.E)
    (h : ∀ m, ∑ i, ⟪v i, ((DL σ X ^ m) (u i)).1⟫_ℂ = 0) : ∑ i, ⟪v i, σ.ρ (matrixExpGL X 1) (u i).1⟫_ℂ = 0 := by
  choose R R0 hR using fun i => fac_bd σ X (u i)
  have S0 : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => (R0 i).le
  have le : ∀ i, R i ≤ 1 + ∑ i, R i := fun i =>
    (Finset.single_le_sum (f := R) (fun i _ => (R0 i).le) (Finset.mem_univ i)).trans (by linarith)
  refine eq_zero_of_factorial_deriv_bound (f := fun m t => ∑ i, ⟪v i, σ.ρ (matrixExpGL X t) ((DL σ X ^ m) (u i)).1⟫_ℂ) (C := ∑ i, ‖v i‖ * ‖u i‖)
    (R := 1 + ∑ i, R i) (fun m t => ?_) (by positivity) (fun m t => (norm_sum_le _ _).trans ?_) fun m => by
      simpa [expG_zero] using h m
  · refine HasDerivAt.fun_sum fun i _ => ?_
    simpa [pow_succ'] using (hasDerivAt_const t (v i)).inner ℂ (hasDerivAt_rho_expG σ X ((DL σ X ^ m) (u i)) t)
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, ← mul_assoc ‖u i‖]
    refine mul_le_mul_of_nonneg_left ((hR i m).trans ?_) (norm_nonneg _)
    have := R0 i
    have := le i
    gcongr
end AutomorphicRepComparison.FiniteVectorDecomposition
