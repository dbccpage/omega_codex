import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.LinearityAndLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {ι : K →ₙ+* Ad k} {π : Ad k →+* K}
  {S : Finset (Pl k)} {n : ℕ}

theorem Zt_mul_jFin (hG : Gl Kp Ts ι π S) (e : G k n → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (v : Pl k) (hv : v ∉ S)
    (x : GL (Fin n) (v.adicCompletion k)) (g : G k n) :
    LocalGodementJacquetZeta μ (emb ι) Ψ e s (g * finitePlaceEmbedding v x) = LocalGodementJacquetZeta μ (emb ι) Ψ (fun h => e (h * finitePlaceEmbedding v x)) s g :=
  (ZetaRelationTranslation.localGodementJacquetZeta_mul_right_of_commute μ _ _ _ _ _ _ (comm hG _ (hG.off n v hv x))).symm

theorem hecke_Z (hG : Gl Kp Ts ι π S) (e : G k n → ℂ) (he : HasModerateGrowthOfOrder 0 e) (Ψ : Mx n K → ℂ) (s : ℂ) (hl : ZetaLinearInForm μ (emb ι) Ψ s)
    (v : Pl k) (hv : v ∉ S) (t : GL (Fin n) (v.adicCompletion k)) (hf : (MulAction.orbit (KO v n) (t : _ ⧸ KO v n)).Finite)
    (C : ℂ) (h : ∀ g, hecke v t e g = C * e g) (g : G k n) :
    hecke v t (LocalGodementJacquetZeta μ (emb ι) Ψ e s) g = C * LocalGodementJacquetZeta μ (emb ι) Ψ e s g := by
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  simp only [Zt_mul_jFin hG e Ψ s v hv]
  have e1 := lin_sum hl hf.toFinset (fun _ => 1) (fun r g' => e (g' * finitePlaceEmbedding v r.out)) (fun r => hasModerateGrowthOfOrder_zero_mul_right he _)
  have e2 : (∑ r ∈ hf.toFinset, (1 : ℂ) • fun g' => e (g' * finitePlaceEmbedding v r.out)) = C • e + 0 := by
    funext g'
    have := h g'
    unfold hecke at this
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
    simp only [one_smul, Finset.sum_apply, add_zero, Pi.smul_apply, smul_eq_mul]
    exact this
  rw [e2, hl _ he _ _ hasModerateGrowthOfOrder_zero_zero, localGodementJacquetZeta_zero₂, add_zero] at e1
  have := congrFun e1 g
  simp only [one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

theorem sat_Z (hcos : St_cos) (hG : Gl Kp Ts ι π S) (e : G k n → ℂ) (he : HasModerateGrowthOfOrder 0 e) (Ψ : Mx n K → ℂ) (s : ℂ)
    (hl : ZetaLinearInForm μ (emb ι) Ψ s) (v : Pl k) (hv : v ∉ S) (a : Multiset ℂ) (h : Sat v e a) : Sat v (LocalGodementJacquetZeta μ (emb ι) Ψ e s) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [Zt_mul_jFin hG e Ψ s v hv]
    congr 1
    funext h'
    exact h.2.1 κ hκ h'
  · exact hecke_Z hG e he Ψ s hl v hv _ (orbit_finite hcos hi hϖ) _ (h.2.2 ϖ hϖ i hi) g

theorem Cu_Zt_of_ct_comm [AdeleTopologyProperties k] (j : GL (Fin n) K →* G k n) (e : G k n → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (h : IsCuspidalFunction₂ e)
    (hct : ∀ i, ct i (LocalGodementJacquetZeta μ j Ψ e s) = LocalGodementJacquetZeta μ j Ψ (ct i e) s) : IsCuspidalFunction₂ (LocalGodementJacquetZeta μ j Ψ e s) := by
  refine ⟨fun γ g hγ => ?_, fun i h0 hi g => ?_⟩
  · have := localGodementJacquetZeta_mul_left_of_eigen (μ := μ) j Ψ e s (rat γ) 1 (fun g => by rw [h.1 γ g hγ, one_mul]) g
    rwa [one_mul] at this
  · have e0 : ct i e = 0 := funext fun g => h.2 i h0 hi g
    have := congrFun (hct i) g
    rw [e0, localGodementJacquetZeta_zero₂] at this
    exact this

theorem fin_Z (hf1 : St_fin1) (hlin : St_lin) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S) (hc : AdelicGLComponentProperties k n)
    (e : G k n → ℂ) (he : HasModerateGrowthOfOrder 0 e)
    (hfe : FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => e (g * jE o)}))
    (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) (s : ℂ) (hl : ∀ Ψ ∈ Ts n, ZetaLinearInForm μ (emb ι) Ψ s)
    (hi : ∀ Ψ ∈ Ts n, ∀ Φ, HasModerateGrowthOfOrder 0 Φ → ∀ g, Integrable (ZetaIntegrand (emb ι) Ψ Φ s g) (muM μ n n)) :
    FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => LocalGodementJacquetZeta μ (emb ι) Ψ e s (g * jE o)}) := by
  have hd := hL.dec n Ψ hΨ
  have r1 : Set.range (fun (κ : Kp n) (x : Mx n K) => lt κ.1 Ψ x) = {Ψ' | ∃ κ ∈ Kp n, Ψ' = lt κ Ψ} := by
    ext f
    constructor
    · rintro ⟨κ, rfl⟩; exact ⟨κ.1, κ.2, rfl⟩
    · rintro ⟨κ, hκ, rfl⟩; exact ⟨⟨κ, hκ⟩, rfl⟩
  have r2 : Set.range (fun (o : {o : GL (Fin n) (EE k) // transposeInverse₃ o = o}) (g : G k n) => e (g * jE o.1)) =
      {ψ : G k n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => e (g * jE o)} := by
    ext f
    constructor
    · rintro ⟨o, rfl⟩; exact ⟨o.1, o.2, rfl⟩
    · rintro ⟨o, ho, rfl⟩; exact ⟨⟨o, ho⟩, rfl⟩
  obtain ⟨N, κ, c, -, hc1⟩ := hf1 (Kp n) (Mx n K) (fun κ x => lt κ.1 Ψ x) (by rw [r1]; exact hd.2.2.2.2)
  obtain ⟨N', o, c', -, hc2⟩ := hf1 {o : GL (Fin n) (EE k) // transposeInverse₃ o = o} (G k n) (fun o g => e (g * jE o.1))
    (by rw [r2]; exact hfe)
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : Fin N × Fin N' =>
      LocalGodementJacquetZeta μ (emb ι) (lt (κ p.1).1 Ψ) (fun g => e (g * jE (o p.2).1)) s)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ Submodule.span ℂ (Set.range fun p : Fin N × Fin N' =>
      LocalGodementJacquetZeta μ (emb ι) (lt (κ p.1).1 Ψ) (fun g => e (g * jE (o p.2).1)) s))
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨u', hu', e1⟩ := hG.orth n u hu
  have hK : InAdelicMaximalCompact (jE u : G k n) := ⟨by rw [(hc.jE u).1]; exact hu, fun v => by rw [(hc.jE u).2 v]; exact one_mem _⟩
  have hκ := (hG.kk n).2 _ hK
  have h1 : GeneralLinearGroup.map π (jE u' : G k n) = 1 := by
    have := congrArg (GeneralLinearGroup.map π) e1
    rw [map_mul, (hG.pr.2 n _).1] at this
    exact mul_eq_left.1 this.symm
  have hT : lt (GeneralLinearGroup.map π (jE u : G k n))⁻¹ Ψ ∈ Ts n := hd.2.2.2.1 _ (inv_mem hκ)
  have a1 : (fun h => e (h * jE u')) = ∑ r ∈ Finset.univ, c' r ⟨u', hu'⟩ • fun h => e (h * jE (o r).1) := by
    funext h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hc2 ⟨u', hu'⟩ h
  have a2 : lt (GeneralLinearGroup.map π (jE u : G k n))⁻¹ Ψ =
      fun x => ∑ r, c r ⟨_, inv_mem hκ⟩ * lt (κ r).1 Ψ x := by
    funext x
    exact hc1 ⟨_, inv_mem hκ⟩ x
  have a3 : (fun g => LocalGodementJacquetZeta μ (emb ι) Ψ e s (g * jE u)) = ∑ r' ∈ Finset.univ, c' r' ⟨u', hu'⟩ •
      LocalGodementJacquetZeta μ (emb ι) (lt (GeneralLinearGroup.map π (jE u : G k n))⁻¹ Ψ) (fun h => e (h * jE (o r').1)) s := by
    rw [← lin_sum (hl _ hT) _ _ _ (fun r => hasModerateGrowthOfOrder_zero_mul_right he _), ← a1]
    funext g
    rw [← tr hlin hL hG _ hκ _ h1, ← e1]
  have a4 : ∀ r', LocalGodementJacquetZeta μ (emb ι) (lt (GeneralLinearGroup.map π (jE u : G k n))⁻¹ Ψ) (fun h => e (h * jE (o r').1)) s =
      ∑ r, c r ⟨_, inv_mem hκ⟩ • LocalGodementJacquetZeta μ (emb ι) (lt (κ r).1 Ψ) (fun h => e (h * jE (o r').1)) s := by
    intro r'
    funext g
    rw [a2, localGodementJacquetZeta_sum_testFunction _ _ _ _ _ _ _ fun r => hi _ (hd.2.2.2.1 _ (κ r).2) _ (hasModerateGrowthOfOrder_zero_mul_right he _) g]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [SetLike.mem_coe, a3]
  refine Submodule.sum_mem _ fun r' _ => Submodule.smul_mem _ _ ?_
  rw [a4]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, r'), rfl⟩)
end

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_fin1 → St_lin → ZetaIntegrandIntegrable → ZetaIntegralModerateGrowth → RapidlyDecreasingZetaIntegral := by
  intro hb hwl _ hf1 hlin hzi hzmg k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hG n S' b ω e hS he
  obtain ⟨-, σ₁, h1⟩ := hzmg k K μ Kp Ts ι π S hL hG n n 0 (emb ι) (hG.hm n)
  obtain ⟨σ₂, h2⟩ := exists_integrable_zetaIntegrand (H := G k n) (n := n) hzi hL
  refine ⟨max σ₁ σ₂, fun Ψ hΨ s hs hrd => ?_⟩
  have hs1 : σ₁ < s.re := (le_max_left _ _).trans_lt hs
  have hs2 : σ₂ < s.re := (le_max_right _ _).trans_lt hs
  have hl : ∀ Ψ ∈ Ts n, ZetaLinearInForm μ (emb ι : GL (Fin n) K →* G k n) Ψ s :=
    fun Ψ hΨ Φ hΦ c Φ' hΦ' => (h1 s hs1 Ψ hΨ Φ hΦ).2.2 c Φ' hΦ'
  have hi : ∀ Ψ ∈ Ts n, ∀ Φ : G k n → ℂ, HasModerateGrowthOfOrder 0 Φ → ∀ g, Integrable (ZetaIntegrand (emb ι) Ψ Φ s g) (muM μ n n) := by
    intro Ψ hΨ Φ hΦ g
    obtain ⟨C, hC⟩ := bounded_of_MG_zero hΦ
    exact h2 (emb ι) Φ C g (hΦ.1.comp (continuous_const.mul (hG.hm n).1)) hC Ψ hΨ s hs2
  have h0 := h1 s hs1 Ψ hΨ e he.mg
  exact
    { mg := h0.1
      sp := ⟨Cu_Zt_of_ct_comm _ e Ψ s he.sp.1 h0.2.1, fun z g => localGodementJacquetZeta_mul_left_of_eigen _ Ψ e s _ _ (he.sp.2.1 z) g,
        fun v hv => sat_Z hb.cos hG e he.mg Ψ s (hl Ψ hΨ) v (fun h => hv (Finset.mem_coe.2 (hS h))) _ (he.sp.2.2 v hv)⟩
      lev := lev_Z hwl hlin hL hG e he.lev Ψ hΨ s
      fin := fin_Z hf1 hlin hL hG (hb.cmp k n) e he.mg he.fin Ψ hΨ s hl hi
      rd := hrd }

end GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
