import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Decomposition
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.FiniteVectorDecomposition
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
theorem inner_mv {H : Type} [Group H] [TopologicalSpace H] (σ : URep H) (g) (x y : σ.E) :
    ⟪σ.ρ g x, y⟫_ℂ = ⟪x, σ.ρ g⁻¹ y⟫_ℂ := by
  rw [← (σ.ρ g).inner_map_map x, ← (ur σ).mul, mul_inv_cancel, (ur σ).one]
def stab {H : Type} [Group H] [TopologicalSpace H] (σ : URep H) (R : Submodule ℂ σ.E) : Subgroup H where
  carrier := {g | ∀ v ∈ Rᗮ, σ.ρ g v ∈ Rᗮ ∧ σ.ρ g⁻¹ v ∈ Rᗮ}
  one_mem' := fun v hv => by simpa [(ur σ).one] using hv
  mul_mem' := fun {a b} ha hb v hv => ⟨by rw [(ur σ).mul]; exact (ha _ (hb v hv).1).1,
    by rw [_root_.mul_inv_rev, (ur σ).mul]; exact (hb _ (ha v hv).2).2⟩
  inv_mem' := fun {a} ha v hv => ⟨(ha v hv).2, by rw [inv_inv]; exact (ha v hv).1⟩
theorem stab_of {H G : Type} [Group H] [TopologicalSpace H] [Group G] (σ : URep H) (R : Submodule ℂ σ.E) (j : G →* H)
    (h : ∀ g, ∀ v ∈ Rᗮ, σ.ρ (j g)⁻¹ v ∈ Rᗮ) (g) : j g ∈ stab σ R :=
  fun v hv => ⟨by simpa using h g⁻¹ v hv, h g v hv⟩
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π) {𝕜 : Type} [RCLike 𝕜]
theorem rho_inv_mem_orthogonal_of_rt_mem {Q : Submodule ℂ π.1} {g} (h : ∀ φ ∈ Q, (⟨rt g φ.1, π.rinv g _ φ.2⟩ : π.1) ∈ Q) :
    ∀ v ∈ (Q.map D.i)ᗮ, D.E.ρ g⁻¹ v ∈ (Q.map D.i)ᗮ := fun v hv => (Submodule.mem_orthogonal _ _).2 (by
  rintro _ ⟨φ, hφ, rfl⟩
  have := hv _ ⟨_, h φ hφ, rfl⟩
  rw [D.eqv, inner_smul_left, mul_eq_zero, map_eq_zero] at this
  rw [← inner_mv]
  exact this.resolve_left (Complex.exp_ne_zero _))
theorem lie_step {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} (cj : Continuous j)
    (hχ : Ch fun g => Complex.exp (D.s * tG (j g))) {A : URep (GL (Fin n) 𝕜)} {Q : Submodule ℂ π.1} (X : Mx 𝕜 n)
    (hD : ∀ φ ∈ Q, ∀ ψ : π.1, ψ.1 = lieDerivativeAlong j X φ.1 → ψ ∈ Q) {r : ℕ} (ι : Fin r → A.E →L[ℂ] D.E.E)
    (h1 : ∀ i g y, ι i (A.ρ g y) = D.E.ρ (j g) (ι i y)) (h2 : ∀ i (v : KFiniteVectorSpace A), IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (ι i v.1))
    (u : Fin r → KFiniteVectorSpace A) (hu : ∑ i, ι i (u i).1 ∈ Q.map D.i) : ∑ i, ι i (DL A X (u i)).1 ∈ Q.map D.i := by
  obtain ⟨φ, hφ, e⟩ := hu
  set c := lD X (fun g => Complex.exp (D.s * tG (j g))) 1
  have kf : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (∑ i, ι i (DL A X (u i) + c • u i).1) :=
    (KFiniteSubmodule (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)).sum_mem fun i _ => h2 i _
  have e2 := D.inclusion_representative_of_kFinite tp kf
  have m := hD φ hφ (D.rp (∑ i, ι i (DL A X (u i) + c • u i).1)) (funext fun g => (HasDerivAt.deriv
    (D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (cj.comp (continuous_expG X)) (by simp [expG_zero]) (fun t => by
      rw [e, e2]
      simp only [map_sum, Finset.smul_sum]
      exact HasDerivAt.fun_sum fun i _ => der A hχ (ι i) (fun g => D.E.ρ (j g)) (h1 i) X (u i) t) g)).symm)
  have : ∑ i, ι i (DL A X (u i)).1 = D.i (D.rp (∑ i, ι i (DL A X (u i) + c • u i).1) - c • φ) := by
    rw [map_sub, map_smul, e, e2]
    simp [Finset.sum_add_distrib, Finset.smul_sum]
  exact ⟨_, sub_mem m (Q.smul_mem _ hφ), this.symm⟩
theorem orth_arch {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} (hj : Good D j) {Q : Submodule ℂ π.1}
    (hf : ∀ φ ∈ Q, φ.1 ∈ π.fin)
    (hK : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, ∀ φ ∈ Q, (⟨rt ((k, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) φ.1, π.rinv _ _ φ.2⟩ : π.1) ∈ Q)
    (hD : ∀ X, ∀ φ ∈ Q, ∀ ψ : π.1, ψ.1 = lieDerivativeAlong j X φ.1 → ψ ∈ Q) (g) : j g ∈ stab D.E (Q.map D.i) := by
  obtain ⟨cj, jK, hχ, A, hA⟩ := hj
  refine stab_of _ _ j (gl_gen (fun k hk => ?_) (fun X v hv => (Submodule.mem_orthogonal _ _).2 ?_)
    fun a b ha hb v hv => by rw [map_mul, _root_.mul_inv_rev, (ur D.E).mul]; exact hb _ (ha v hv)) g
  · obtain ⟨k', hk', e⟩ := jK k hk
    rw [e]; exact rho_inv_mem_orthogonal_of_rt_mem D (hK k' hk')
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨r, ι, u, e, h⟩ := hA _ ((D.fin_iff φ).1 (hf φ hφ))
    have k : ∀ m : ℕ, ∑ i, ι i ((DL A X ^ m) (u i)).1 ∈ Q.map D.i := fun m => by
      induction m with
      | zero => exact ⟨φ, hφ, e⟩
      | succ m ih =>
        rw [pow_succ']
        exact lie_step D cj hχ X (hD X) ι (fun i => (h i).1) (fun i => (h i).2) _ ih
    have := orth_sum A X u (fun i => adjoint (ι i) v) fun m => by
      simp only [adjoint_inner_left]
      rw [← inner_sum]; exact inner_eq_zero_symm.1 (hv _ (k m))
    rw [← inner_mv, inner_eq_zero_symm, e, map_sum, inner_sum, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [adjoint_inner_left, (h i).1]
theorem gen_all {S : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n))} (hR : ∀ w g, jR w g ∈ S) (hC : ∀ w g, jC w g ∈ S)
    (hF : ∀ h, ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n)) ∈ S) (g) : g ∈ S := by
  classical
  obtain ⟨⟨a, b⟩, h⟩ := g
  have e : (((a, b), h) : AutomorphicRepresentationsGL.GA K (Fin n)) = ((a, 1), 1) * ((1, b), 1) * (1, h) := by simp
  rw [e]
  refine mul_mem (mul_mem ?_ ?_) (hF h)
  · exact Subgroup.pi_mem_of_mulSingle_mem (H := S.comap ((MonoidHom.inl (NumberFieldFlath.ArchimedeanGeneralLinear K n) (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))).comp
      (MonoidHom.inl (AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) (CP K → GL (Fin n) ℂ)))) a
      fun w => hR w (a w)
  · exact Subgroup.pi_mem_of_mulSingle_mem (H := S.comap ((MonoidHom.inl (NumberFieldFlath.ArchimedeanGeneralLinear K n) (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))).comp
      (MonoidHom.inr (AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) (CP K → GL (Fin n) ℂ)))) b
      fun w => hC w (b w)
set_option maxHeartbeats 800000 in
theorem mem_dense {R : Submodule ℂ D.E.E} (hR : Dense (R : Set D.E.E)) (hK : ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ∀ r ∈ R, D.E.ρ k r ∈ R)
    (hf : ∀ r ∈ R, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) r) {x} (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : x ∈ R := by
  have T : Tp K n := tp
  obtain ⟨E, ip, -, P⟩ := D.pk (flI T)
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (NumberFieldFlath.ArchimedeanGeneralLinear K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have k1 : ∀ b ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨hb, one_mem _⟩
  obtain ⟨J, Jo, -, hJ⟩ := T.1 _ (inter_mem (D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 hx) (T.2.mem_nhds (one_mem _)))
  obtain ⟨m, e, -, -, -, h⟩ := P.basis J Jo
  choose W w1 w2 using fun b => exists_finiteDimensional_commutant_orbit (archimedeanMatrixGroup K n) E (u := adjoint (e b).1 x) (hx.map (π' := ur E)
    (adjoint (e b).1).toLinearMap fun k hk => ⟨_, k1 k hk, (adj_tw _ _ _ ((e b).2.1 k) _).symm⟩)
  have := isCompact_iff_compactSpace.1 (isCompact_adelicMaximalCompact₄ (K := K) (n := n))
  refine mem_of D.E isCompact_adelicMaximalCompact₄ (normalizedHaar _ univ) (R := R) hR ?_ hx
    (W := ⨆ a, ⨆ b, (W b).map (e a).1.toLinearMap) fun c hc => ?_
  · intro α hα r hr
    set U := Submodule.span ℂ ((fun k => D.E.ρ k r) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
    have : FiniteDimensional ℂ U := hf r hr
    have le : U ≤ R := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hK k hk r hr)
    refine le ((U.restrictScalars ℝ).convex.integral_mem U.closed_of_finiteDimensional
      (.of_forall fun k => U.smul_mem _ (Submodule.subset_span ⟨_, k.2, rfl⟩)) ?_)
    exact (hα.smul ((D.E.cont r).comp continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · rw [← h (c x) fun k hk => by rw [← hc _ (k2 _ (hJ hk).2), (hJ hk).1]]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← h x fun k hk => (hJ hk).1, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
      ⟨_, w2 b (adjoint (e a).1 ∘L c ∘L (e b).1) fun k hk y => ?_, rfl⟩)
    show adjoint (e a).1 (c ((e b).1 _)) = _
    rw [(e b).2.1, hc _ (k1 k hk), adj_tw _ _ _ ((e a).2.1 k)]; rfl
theorem core (π : Cusp K (Fin n)) (Q : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)) (hf : ∀ φ ∈ Q, φ ∈ π.fin) (h0 : Q ≠ ⊥)
    (hR : ∀ φ ∈ Q, ∀ w X, lieDerivativeAlong (jR w) X φ ∈ Q) (hC : ∀ φ ∈ Q, ∀ w X, lieDerivativeAlong (jC w) X φ ∈ Q)
    (hK : ∀ φ ∈ Q, ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, rt ((k, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) φ ∈ Q)
    (hF : ∀ φ ∈ Q, ∀ h, rt ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n)) φ ∈ Q) {ψ} (hψ : ψ ∈ π.fin) : ψ ∈ Q := by
  obtain ⟨D⟩ := dat π
  let Q0 : Submodule ℂ π.1 := Q.comap π.1.subtype
  have f0 : ∀ φ ∈ Q0, φ.1 ∈ π.fin := fun φ h => hf _ h
  have K0 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, ∀ φ ∈ Q0, (⟨rt ((k, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) φ.1, π.rinv _ _ φ.2⟩ : π.1) ∈ Q0 :=
    fun k hk φ h => hK _ h k hk
  have st : ∀ g, g ∈ stab D.E (Q0.map D.i) := gen_all
    (fun w => orth_arch D (good_jR D w) f0 K0 fun X φ h θ e => show θ.1 ∈ Q from e ▸ hR _ h w X)
    (fun w => orth_arch D (good_jC₂ D w) f0 K0 fun X φ h θ e => show θ.1 ∈ Q from e ▸ hC _ h w X)
    (stab_of D.E _ (MonoidHom.inr _ _) fun h => rho_inv_mem_orthogonal_of_rt_mem D fun φ hφ => hF _ hφ h)
  have o : (Q0.map D.i)ᗮ = ⊥ := (D.E.irr _ (Submodule.isClosed_orthogonal _) fun g v hv => (st g v hv).1).resolve_right
    fun e => h0 (eq_bot_iff.2 fun φ hφ => by
      have : D.i ⟨φ, (hf φ hφ).1⟩ = 0 :=
        inner_self_eq_zero.1 ((e.ge (Submodule.mem_top (x := D.i ⟨φ, (hf φ hφ).1⟩))) _ ⟨_, hφ, rfl⟩)
      exact congrArg Subtype.val (D.inj (this.trans (map_zero _).symm)))
  have dn : Dense ((Q0.map D.i : Submodule ℂ D.E.E) : Set D.E.E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (Submodule.topologicalClosure_eq_top_iff.2 o)
  obtain ⟨θ, hθ, e⟩ := mem_dense D dn (by
      rintro k hk _ ⟨φ, hφ, rfl⟩
      refine ⟨_, ?_, D.i_K hk φ⟩
      have : rt k φ.1 = rt ((k.1, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) (rt ((1, k.2) : AutomorphicRepresentationsGL.GA K (Fin n)) φ.1) :=
        funext fun g => by simp [rt, mul_assoc]
      show rt k φ.1 ∈ Q
      rw [this]
      exact hK _ (hF _ hφ _) _ (mem_KA'.1 hk).1)
    (by rintro _ ⟨φ, hφ, rfl⟩; exact (D.fin_iff φ).1 (f0 φ hφ)) ((D.fin_iff ⟨ψ, hψ.1⟩).1 hψ)
  rw [D.inj e] at hθ
  exact hθ
end AutomorphicRepComparison.FiniteVectorDecomposition
