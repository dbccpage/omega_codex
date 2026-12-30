import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.Statements.CMFields.EllipticCurveModularity
import Gln.Functoriality.SmallRank.Statements.CMFields.EllipticCurveModularityClassical
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
section
open scoped Classical
open NumberField IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace ModularityOverCMFields.U
namespace LevelPreservingTransfer

def UpL : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : AutomorphicRepresentationsGL.UC K), π.1.1 = 2 → ∃ f : RamanujanSelberg.Form K, f.n = π.1.1 ∧
  (∀ v, (π.1.2.loc v).Sph → RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π.1.2 v)) ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ (π.1.2.inf τ)) ∧
  ∀ v : HeightOneSpectrum (𝓞 K), IsOpen {k | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = f.φ g}

theorem upL : UpL := by
  intro K _ _ π h2
  obtain ⟨⟨n, p⟩, hn, hU⟩ := π
  obtain rfl : n = 2 := h2
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV K 2 p
  have hcb := RamanujanSelberg.bdd K 2 p hn hU ψ hψ h0
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K 2
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K 2 e he
  refine ⟨⟨2, hn, fun g => ψ (e g), RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K 2 e ψ he hcb⟩, rfl, ?_, ?_, ?_⟩
  · intro v hs
    obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K 2 v
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K 2 p v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have : RamanujanSelberg.Sat v (fun g => ψ (e g)) (RamanujanSelberg.satR p v) := by
      refine And.intro ?_ (And.intro ?_ ?_)
      · rw [hsat α hα]; simp
      · intro k hk' g
        show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
        rw [map_mul, hjF]
        exact congrFun (hk v hs k (hK ▸ hk')) (e g)
      · intro ϖ hϖ i hi g
        have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K 2 p v α hα ψ hψ (hk v hs) ϖ hϖ i hi (e g)
        rw [hsat α hα]
        simp only [RamanujanSelberg.hecke, map_mul, hjF]
        exact h
    exact this
  · intro τ
    exact (RamanujanSelberg.infE RamanujanSelberg.isoB K 2 e ψ τ _ he).2 (RamanujanSelberg.fin_inf K 2 p ψ hψ τ)
  · intro v
    have hE : GT.IsE e := he
    have hl := (TotallyRealModularity.Up.lev_open hE hψ).preimage (TotallyRealModularity.ModularityStatementComparison.continuous_kk v)
    have hs : {k : GL (Fin 2) (v.adicCompletion K) | ∀ g, ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)} =
        TotallyRealModularity.ModularityStatementComparison.kk v ⁻¹' {k | ∀ g, (fun g => ψ (e g)) (g * GT.jAf k) = (fun g => ψ (e g)) g} := by
      ext k
      show (∀ g, ψ (e (g * GT.jFin v k)) = ψ (e g)) ↔ ∀ g, ψ (e (g * TotallyRealEllipticStatement.jAf (TotallyRealModularity.ModularityStatementComparison.kk v k))) = ψ (e g)
      rw [TotallyRealModularity.ModularityStatementComparison.jFin_eq]
    show IsOpen {k : GL (Fin 2) (v.adicCompletion K) | ∀ g, ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)}
    rw [hs]; exact hl
end LevelPreservingTransfer
end ModularityOverCMFields.U
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace EllipticModularityTranslation
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F LocalCoefficients.BaseChangeRankOne
variable {K : Type} [Field K] [NumberField K]

theorem sat_loc (χ : Hecke K) (v : Pl K) (a : ℂ) (hs : (χ.cusp.loc v).Sph) (ha : RamanujanSelberg.satR χ.cusp v = {a}) :
    χ.Unr v ∧ ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = a := by
  have o := one_loc χ v
  have c := χ.loc_cont v
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K 1 χ.cusp v
  obtain ⟨α, hα⟩ := hsph.1 hs
  obtain ⟨u, e⟩ := (o.hecke c α).1 hα
  refine ⟨u, ?_⟩
  have h2 := hsat α hα
  rw [ha] at h2
  have : a = α 0 := by simpa [ms] using h2
  rw [this, e]

theorem loc_pow (χ : Hecke K) (v : Pl K) (u : χ.Unr v) (x : (Fv K v)ˣ) (n : ℕ)
    (h : ‖x.val‖ = SymplecticTransfer.qv v ^ (-(n : ℤ))) : χ.loc v x = χ.loc v (SymplecticTransfer.unif v) ^ n := by
  have q0 : SymplecticTransfer.qv v ≠ 0 := (SymplecticTransfer.residueCard_pos₃ v).ne'
  have e : ‖(x * (SymplecticTransfer.unif v ^ (n : ℤ))⁻¹).val‖ = 1 := by
    have := SymplecticTransfer.norm_unif_zpow (v := v) (n : ℤ)
    rw [Units.val_mul, norm_mul, h, Units.val_inv_eq_inv_val, norm_inv, this]
    exact mul_inv_cancel₀ (zpow_ne_zero _ q0)
  have := u _ e
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  simpa using this

theorem cond (χ : Hecke K) (v : Pl K) : ∃ n : ℕ, ∀ b : (Fv K v)ˣ,
    ‖b.val - 1‖ ≤ SymplecticTransfer.qv v ^ (-(n : ℤ)) → χ.loc v b = 1 := by
  have h := loc_nhds χ v
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨s, hs, hb⟩ := h
  rw [Units.val_one, Metric.mem_nhds_iff] at hs
  obtain ⟨ε, e0, hγ⟩ := hs
  have q1 : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (inv_lt_one_of_one_lt₀ q1)
  refine ⟨n, fun b hb' => hb (hγ ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt hb' ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]

theorem arch_prod (χ : Hecke K) [IsEmpty (RP K)] (x : (RP K → ℝˣ) × (CP K → ℂˣ)) :
    χ.χ (x, 1) = ∏ w, χ.co w (x.2 w) := by
  let H : (CP K → ℂˣ) →* ℂˣ := χ.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))
  have e : ((x, 1) : IdeleGroup₃ K) = ((1, x.2), 1) := by
    refine Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
  have : H x.2 = ∏ w, H (Pi.mulSingle w (x.2 w)) := by
    rw [← map_prod, Finset.univ_prod_mulSingle]
  rw [e]
  exact this

theorem co_inv (k : ℤ) (hk : k = 1 ∨ k = -1) (z : ℂ) (z0 : z ≠ 0) :
    ((‖z‖ : ℝ) : ℂ) * (chC k 0 z)⁻¹ = if k = -1 then z else star z := by
  have n0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using z0
  have nn : z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rcases hk with rfl | rfl
  · simp only [chC, mul_zero, Complex.cpow_zero, mul_one, zpow_one, if_neg (by norm_num : (1 : ℤ) ≠ -1)]
    field_simp
    exact (mul_comm _ _).trans nn |>.symm ▸ by ring
  · simp only [chC, mul_zero, Complex.cpow_zero, mul_one, if_true]
    simp only [zpow_neg, zpow_one, inv_inv]
    field_simp
end EllipticModularityTranslation
end ModularityOverCMFields
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace EllipticModularityTranslation
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F LocalCoefficients.BaseChangeRankOne
variable {K : Type} [Field K] [NumberField K]

def ex (v : Pl K) (I : Ideal (𝓞 K)) : ℕ := (Associates.mk v.asIdeal).count (Associates.mk I).factors

theorem ex_fin {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : {v : Pl K | ex v I ≠ 0}.Finite := by
  have := Associates.finite_factors (R := 𝓞 K) h
  refine (Filter.eventually_cofinite.1 this).subset fun v hv => ?_
  simpa [ex] using hv

theorem ex_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (v : Pl K) : ex v (I * J) = ex v I + ex v J := by
  unfold ex
  rw [← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.2 hI) (Associates.mk_ne_zero.2 hJ) v.associates_irreducible

theorem ex_self (v : Pl K) : ex v v.asIdeal = 1 := Associates.count_self v.associates_irreducible

theorem ex_ne {v w : Pl K} (h : w ≠ v) : ex w v.asIdeal = 0 :=
  Associates.count_eq_zero_of_ne w.associates_irreducible v.associates_irreducible fun e =>
    h (HeightOneSpectrum.ext (associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 e)))

def be (χ : Hecke K) (v : Pl K) : ℂ := ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)
def bb (χ : Hecke K) (I : Ideal (𝓞 K)) : ℂ := ∏ᶠ v : Pl K, be χ v ^ ex v I
def ps (χ : Hecke K) (I : Ideal (𝓞 K)) : ℂ := ((√(Ideal.absNorm I : ℝ) : ℝ) : ℂ) * bb χ I

theorem heckeLocalValue_ne_zero (χ : Hecke K) (v : Pl K) : be χ v ≠ 0 := Units.ne_zero _

theorem heckeIdealValue_eq_prod (χ : Hecke K) {I : Ideal (𝓞 K)} (h : I ≠ ⊥) :
    bb χ I = ∏ v ∈ (ex_fin h).toFinset, be χ v ^ ex v I :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    rw [Set.Finite.coe_toFinset]
    intro e
    exact hv (show be χ v ^ ex v I = 1 by rw [e, pow_zero])

theorem heckeIdealValue_ne_zero (χ : Hecke K) {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : bb χ I ≠ 0 := by
  rw [heckeIdealValue_eq_prod χ h]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (heckeLocalValue_ne_zero χ v)

theorem heckeIdealValue_mul (χ : Hecke K) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : bb χ (I * J) = bb χ I * bb χ J := by
  unfold bb
  simp only [ex_mul hI hJ, pow_add]
  refine finprod_mul_distrib ((ex_fin hI).subset fun v hv e => hv ?_) ((ex_fin hJ).subset fun v hv e => hv ?_)
  · simp [e]
  · simp [e]

theorem bb_asIdeal_eq_be (χ : Hecke K) (v : Pl K) : bb χ v.asIdeal = be χ v := by
  unfold bb
  rw [finprod_eq_single _ v fun w hw => by rw [ex_ne hw, pow_zero], ex_self, pow_one]

theorem ps_ne (χ : Hecke K) {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : ps χ I ≠ 0 := by
  refine mul_ne_zero ?_ (heckeIdealValue_ne_zero χ h)
  have : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  exact_mod_cast (Real.sqrt_pos.2 this).ne'

theorem ps_mul (χ : Hecke K) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : ps χ (I * J) = ps χ I * ps χ J := by
  unfold ps
  rw [heckeIdealValue_mul χ hI hJ, map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

theorem ps_self (χ : Hecke K) (v : Pl K) : ps χ v.asIdeal = ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * be χ v := by
  rw [ps, bb_asIdeal_eq_be]; rfl

theorem nrm (v : Pl K) (a : 𝓞 K) (a0 : a ≠ 0) :
    ‖toV v (a : K)‖ = SymplecticTransfer.qv v ^ (-(ex v (Ideal.span {a}) : ℤ)) := by
  refine SymplecticTransfer.norm_of_val v ?_
  have : Valued.v (toV v (a : K)) = v.valuation K (a : K) := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  rw [this]
  have h2 := HeightOneSpectrum.valuation_of_algebraMap (K := K) v a
  refine h2.trans ?_
  rw [HeightOneSpectrum.intValuation_def, if_neg a0]; rfl

theorem nrm_le (v : Pl K) (a : 𝓞 K) (n : ℕ) (h : a ∈ v.asIdeal ^ n) : ‖toV v (a : K)‖ ≤ SymplecticTransfer.qv v ^ (-(n : ℤ)) := by
  by_cases a0 : a = 0
  · subst a0
    have := SymplecticTransfer.residueCard_pos₃ v
    simp only [map_zero, norm_zero]
    positivity
  · rw [nrm v a a0]
    refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le ?_
    have := (HeightOneSpectrum.intValuation_le_pow_iff_mem v a n).2 h
    rw [HeightOneSpectrum.intValuation_def, if_neg a0, WithZero.exp_le_exp] at this
    exact this

theorem ex_mem (v : Pl K) (a : 𝓞 K) (a0 : a ≠ 0) (h : ex v (Ideal.span {a}) ≠ 0) : a ∈ v.asIdeal := by
  have := (HeightOneSpectrum.intValuation_le_pow_iff_mem v a 1).1 (by
    rw [HeightOneSpectrum.intValuation_def, if_neg a0, WithZero.exp_le_exp]
    have : 1 ≤ ex v (Ideal.span {a}) := Nat.pos_of_ne_zero h
    have e : ((1 : ℕ) : ℤ) ≤ (ex v (Ideal.span {a}) : ℤ) := by exact_mod_cast this
    exact neg_le_neg e)
  simpa using this

def md (S : Finset (Pl K)) (n : ℕ) : Ideal (𝓞 K) := (∏ v ∈ S, v.asIdeal) ^ n

theorem modulusIdeal_ne_bot (S : Finset (Pl K)) (n : ℕ) : md S n ≠ ⊥ :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot)

theorem isCoprime_asIdeal_md {S : Finset (Pl K)} (n : ℕ) {v : Pl K} (h : v ∉ S) : IsCoprime v.asIdeal (md S n) := by
  refine IsCoprime.pow_right (IsCoprime.prod_right fun u hu => ?_)
  refine Ideal.isCoprime_iff_sup_eq.2 (v.isMaximal.coprime_of_ne u.isMaximal fun e => h ?_)
  have : v = u := HeightOneSpectrum.ext e
  exact this ▸ hu

theorem modulusIdeal_le_pow {S : Finset (Pl K)} (n : ℕ) {v : Pl K} (h : v ∈ S) : md S n ≤ v.asIdeal ^ n :=
  Ideal.pow_right_mono (Ideal.prod_le_inf.trans (Finset.inf_le h)) n

theorem key_fin (χ : Hecke K) (S : Finset (Pl K)) (n : ℕ) (n1 : 1 ≤ n) (hS : ∀ v ∉ S, χ.Unr v)
    (hc : ∀ v ∈ S, ∀ b : (Fv K v)ˣ, ‖b.val - 1‖ ≤ SymplecticTransfer.qv v ^ (-(n : ℤ)) → χ.loc v b = 1)
    (a : 𝓞 K) (a0 : a ≠ 0) (ha : a - 1 ∈ md S n) (u : Kˣ) (hu : (u : K) = a) :
    ((χ.χ (1, (principalIdele₂ K u).2) : ℂˣ) : ℂ) = bb χ (Ideal.span {a}) := by
  have I0 : Ideal.span {a} ≠ ⊥ := by simpa using a0
  have xv : ∀ v : Pl K, (evI v (principalIdele₂ K u)).val = toV v (a : K) := fun v => by
    rw [← hu]; rfl
  have loc : ∀ v : Pl K, ((χ.loc v (evI v (principalIdele₂ K u)) : ℂˣ) : ℂ) = be χ v ^ ex v (Ideal.span {a}) := fun v => by
    by_cases hv : v ∈ S
    · have m := modulusIdeal_le_pow n hv ha
      have e0 : ex v (Ideal.span {a}) = 0 := by
        by_contra c
        have m1 : a ∈ v.asIdeal := ex_mem v a a0 c
        have m2 : a - 1 ∈ v.asIdeal := Ideal.pow_le_self (by omega) m
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem m1 m2))
      have := hc v hv (evI v (principalIdele₂ K u)) (by
        rw [xv]
        have := nrm_le v (a - 1) n m
        simpa [map_sub] using this)
      rw [this, e0]; simp
    · rw [loc_pow χ v (hS v hv) _ (ex v (Ideal.span {a})) (by rw [xv]; exact nrm v a a0)]
      simp [be]
  have fp := fin_prod χ (ex_fin I0).toFinset (principalIdele₂ K u) fun v hv => Units.ext (by
    have : ex v (Ideal.span {a}) = 0 := by
      by_contra c
      exact hv ((Set.Finite.mem_toFinset _).2 c)
    rw [loc, this]; simp)
  rw [fp, Units.coe_prod, heckeIdealValue_eq_prod χ I0]
  exact Finset.prod_congr rfl fun v _ => loc v

theorem sqrt_nrm [IsEmpty (RP K)] (a : 𝓞 K) :
    √(Ideal.absNorm (Ideal.span {a}) : ℝ) = ∏ w : CP K, ‖coE w (a : K)‖ := by
  have hc : ∀ w : InfinitePlace K, w.IsComplex := fun w =>
    InfinitePlace.not_isReal_iff_isComplex.1 fun h => IsEmpty.false (⟨w, h⟩ : RP K)
  have e1 : (Ideal.absNorm (Ideal.span {a}) : ℝ) = (∏ w : CP K, ‖coE w (a : K)‖) ^ 2 := by
    have h1 := InfinitePlace.prod_eq_abs_norm (a : K)
    have h2 : ∏ w : InfinitePlace K, w (a : K) ^ w.mult = (∏ w : CP K, ‖coE w (a : K)‖) ^ 2 := by
      rw [← Finset.prod_pow]
      refine (Fintype.prod_equiv (Equiv.subtypeUnivEquiv hc) _ _ fun w => ?_).symm
      show _ = w.1 (a : K) ^ w.1.mult
      rw [InfinitePlace.mult, if_neg (InfinitePlace.not_isReal_iff_isComplex.2 w.2)]
      rw [coE, InfinitePlace.norm_embedding_eq]
    rw [← h2, h1, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  rw [e1, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]

theorem key (χ : Hecke K) [IsEmpty (RP K)] (S : Finset (Pl K)) (n : ℕ) (n1 : 1 ≤ n) (hS : ∀ v ∉ S, χ.Unr v)
    (hc : ∀ v ∈ S, ∀ b : (Fv K v)ˣ, ‖b.val - 1‖ ≤ SymplecticTransfer.qv v ^ (-(n : ℤ)) → χ.loc v b = 1)
    (k : CP K → ℤ) (hk : ∀ w, k w = 1 ∨ k w = -1) (hco : ∀ w (z : ℂˣ), ((χ.co w z : ℂˣ) : ℂ) = chC (k w) 0 z)
    (a : 𝓞 K) (a0 : a ≠ 0) (ha : a - 1 ∈ md S n) :
    ps χ (Ideal.span {a}) = ∏ w : CP K, if k w = -1 then coE w (a : K) else star (coE w (a : K)) := by
  have b0 : (a : K) ≠ 0 := by simpa using a0
  let u : Kˣ := Units.mk0 _ b0
  have h1 := key_fin χ S n n1 hS hc a a0 ha u rfl
  have h2 := split χ (principalIdele₂ K u)
  rw [χ.triv u, arch_prod] at h2
  have h3 : (χ.χ (1, (principalIdele₂ K u).2) : ℂˣ) = (∏ w, χ.co w ((principalIdele₂ K u).1.2 w))⁻¹ := eq_inv_of_mul_eq_one_right h2.symm
  rw [ps, ← h1, h3, sqrt_nrm, Units.val_inv_eq_inv_val, Units.coe_prod]
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [hco]
  exact co_inv (k w) (hk w) _ (by simpa [coE] using b0)
end EllipticModularityTranslation
end ModularityOverCMFields
end
end
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace EllipticModularityTranslation
open AutomorphicRepresentationsGL (Cusp Hecke)
variable {K : Type} [Field K] [NumberField K]

theorem up2 (π : Cusp K (Fin 2)) (hU : π.Unitary) (hC : π.IsCC (Hecke.one K)) :
    ∃ φ : RamanujanSelberg.G K 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal 2 z * g) = φ g) ∧
      (∀ v : RamanujanSelberg.Pl K, IsOpen {k | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g}) ∧
      (∀ v : RamanujanSelberg.Pl K, (π.loc v).Sph → RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v)) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (π.inf τ) := by
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV K 2 π
  have hcb := RamanujanSelberg.bdd K 2 π (by norm_num) hU ψ hψ h0
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K 2
  obtain ⟨-, hjF, -, -, -, hz⟩ := RamanujanSelberg.isoB K 2 e he
  refine ⟨fun g => ψ (e g), RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K 2 e ψ he hcb, ?_, ?_, ?_, ?_⟩
  · intro z g
    obtain ⟨z', hz'⟩ := hz z
    show ψ (e (RamanujanSelberg.blockScalarDiagonal 2 z * g)) = ψ (e g)
    rw [map_mul, hz', hC ψ hψ.1 z' (e g)]
    simp [Hecke.one]
  · intro v
    obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
    obtain ⟨U, hU', hf⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, hψ.1⟩) hψ
    let f : GL (Fin 2) (v.adicCompletion K) →* GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := (MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v)
    have cf : Continuous f := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
    let S : Subgroup (GL (Fin 2) (v.adicCompletion K)) :=
      { carrier := {k | ∀ g, ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)}
        one_mem' := fun g => by simp
        mul_mem' := fun {a b} ha hb g => by rw [(RamanujanSelberg.finitePlaceEmbedding v).map_mul, ← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha g => by
          have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
          rw [mul_assoc, ← (RamanujanSelberg.finitePlaceEmbedding v).map_mul, inv_mul_cancel, (RamanujanSelberg.finitePlaceEmbedding v).map_one, mul_one] at this
          exact this.symm }
    exact Subgroup.isOpen_mono (H₁ := U.comap f) (H₂ := S) (fun k hk g => by
      show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact hf _ hk _) (hU'.preimage cf)
  · intro v hs
    obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K 2 v
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K 2 π v
    obtain ⟨α, hα⟩ := hsph.1 hs
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [hsat α hα]; simp
    · intro k hk' g
      show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k (hK ▸ hk')) (e g)
    · intro ϖ hϖ i hi g
      have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K 2 π v α hα ψ hψ (hk v hs) ϖ hϖ i hi (e g)
      rw [hsat α hα]
      simp only [RamanujanSelberg.hecke, map_mul, hjF]
      exact h
  · intro τ
    exact (RamanujanSelberg.infE RamanujanSelberg.isoB K 2 e ψ τ _ he).2 (RamanujanSelberg.fin_inf K 2 π ψ hψ τ)
end EllipticModularityTranslation
end ModularityOverCMFields
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace EllipticModularityTranslation
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F LocalCoefficients.BaseChangeRankOne
variable {K : Type} [Field K] [NumberField K]

def tw (k : CP K → ℤ) (w : CP K) : K →+* ℂ :=
  if k w = -1 then coE w else ComplexEmbedding.conjugate (coE w)

theorem mk_tw (k : CP K → ℤ) (w : CP K) : InfinitePlace.mk (tw k w) = w.1 := by
  unfold tw
  split_ifs
  · exact InfinitePlace.mk_embedding _
  · rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding _

theorem tw_ne (k : CP K → ℤ) (w : CP K) : ComplexEmbedding.conjugate (tw k w) ≠ tw k w := by
  intro e
  have h : ComplexEmbedding.IsReal (tw k w) := ComplexEmbedding.isReal_iff.2 e
  have := InfinitePlace.isReal_mk_iff.2 h
  rw [mk_tw] at this
  exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 this

theorem tw_inj (k : CP K → ℤ) : Function.Injective (tw k) := fun w w' e =>
  Subtype.ext ((mk_tw k w).symm.trans ((congrArg _ e).trans (mk_tw k w')))

theorem cm_type [IsEmpty (RP K)] (k : CP K → ℤ) : EllipticModularityCMField.IsCMTypeOf (Finset.univ.image (tw k)) := fun τ => by
  have hc : (InfinitePlace.mk τ).IsComplex :=
    InfinitePlace.not_isReal_iff_isComplex.1 fun h => IsEmpty.false (⟨_, h⟩ : RP K)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩ ⟨w', e⟩
    have : w' = w := Subtype.ext (by rw [← mk_tw k w', e, InfinitePlace.mk_conjugate_eq, mk_tw])
    subst this
    exact tw_ne k w' e.symm
  · intro h
    have e : InfinitePlace.mk (tw k ⟨_, hc⟩) = InfinitePlace.mk τ := mk_tw k _
    rcases InfinitePlace.mk_eq_iff.1 e with e | e
    · exact ⟨_, e⟩
    · exact absurd ⟨⟨_, hc⟩, (star_star (tw k ⟨_, hc⟩)).symm.trans (congrArg star e)⟩ h

theorem prod_tw (k : CP K → ℤ) (x : K) : ∏ τ ∈ Finset.univ.image (tw k), τ x =
    ∏ w : CP K, if k w = -1 then coE w x else star (coE w x) := by
  rw [Finset.prod_image fun a _ b _ e => tw_inj k e]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold tw
  split_ifs
  · rfl
  · rfl

theorem inf_emb {n : ℕ} (π : Cusp K (Fin n)) (w : CP K) : π.inf (coE w) = pz (π.parC w) := by
  have e : InfinitePlace.mk (coE w) = w.1 := InfinitePlace.mk_embedding _
  have h1 : ¬ (InfinitePlace.mk (coE w)).IsReal := by
    rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have h2 : coE w = (InfinitePlace.mk (coE w)).embedding := by rw [e]; rfl
  unfold Cusp.inf
  rw [dif_neg h1, if_pos h2]
  congr 2
  exact Subtype.ext e

theorem par_one (χ : Hecke K) (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) (w : CP K) (k : ℤ) (u s : ℂ)
    (hp : χ.cusp.parC w = {(k, u)}) (hc : ∀ z : ℂˣ, ((χ.co w z : ℂˣ) : ℂ) = chC k u z)
    (hs : χ.cusp.inf (coE w) = {s}) (hs' : s = 1 / 2 ∨ s = -1 / 2) : u = 0 ∧ (k = 1 ∨ k = -1) := by
  rw [inf_emb, hp] at hs
  have e : u + (k : ℂ) / 2 = s := by simpa [pz] using hs
  have l : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have r0 : u.re = 0 := by
    have := (congrArg Norm.norm (hc (Units.mk0 2 two_ne_zero))).symm.trans (hu _)
    rw [chC, Units.val_mk0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)] at this
    have : (2 : ℝ) ^ (2 * u.re) = 1 := by simpa using this
    have := congrArg Real.log this
    rw [Real.log_rpow two_pos, Real.log_one, mul_eq_zero, or_iff_left l] at this
    linarith
  have i0 : u.im = 0 := by
    have := congrArg Complex.im e
    rcases hs' with rfl | rfl <;> simpa using this
  have u0 : u = 0 := Complex.ext r0 i0
  refine ⟨u0, ?_⟩
  subst u0
  rw [zero_add] at e
  rcases hs' with rfl | rfl
  · left
    have : (k : ℂ) = 1 := by linear_combination 2 * e
    exact_mod_cast this
  · right
    have : (k : ℂ) = -1 := by linear_combination 2 * e
    exact_mod_cast this

variable {W : WeierstrassCurve K}

theorem two [IsEmpty (RP K)] (hD : RamanujanSelberg.Dn) (hg : ∀ᶠ v in cofinite, TotallyRealModularity.Good W v) : TwoChars W → EllipticModularityCMField.HasCMCharacter W := by
  rintro ⟨⟨n, pos, φ, cu⟩, f', hf, hf', hinf, hgd⟩
  dsimp only at hf
  subst hf
  obtain ⟨⟨⟨m, p⟩, hm, hU⟩, h1, hsat, hI, -, -⟩ := hD K ⟨1, pos, φ, cu⟩
  dsimp only at h1
  subst h1
  obtain ⟨χ, rfl⟩ := exists_hecke p
  have hu := (Hecke.unitary_iff χ).1 hU
  have hl : ∀ v, TotallyRealModularity.Good W v → χ.Unr v ∧ ∃ β : ℂ, be χ v * β = 1 ∧
      ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * (be χ v + β) = TotallyRealModularity.a W v := fun v hv => by
    obtain ⟨α, β, s1, -, ab, e⟩ := hgd v hv
    obtain ⟨h2, h3⟩ := hsat v _ s1
    obtain ⟨h4, h5⟩ := sat_loc χ v α h2 h3
    exact ⟨h4, β, by rw [be, h5, ab], by rw [be, h5]; exact e⟩
  let S := (Filter.eventually_cofinite.1 hg).toFinset
  have hS : ∀ v ∉ S, TotallyRealModularity.Good W v := fun v hv => by
    by_contra c
    exact hv ((Set.Finite.mem_toFinset _).2 c)
  choose N hN using cond χ
  have hc : ∀ v ∈ S, ∀ b : (Fv K v)ˣ, ‖b.val - 1‖ ≤ SymplecticTransfer.qv v ^ (-((S.sup N + 1 : ℕ) : ℤ)) → χ.loc v b = 1 :=
    fun v hv b h => hN v b (h.trans (zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le (by
      have : N v ≤ S.sup N := Finset.le_sup hv
      omega)))
  choose k u hpar hchar using χ.exists_complexParam_cusp LocalHarmonicAnalysis.locAll.2.1
  have ha : ∀ w, u w = 0 ∧ (k w = 1 ∨ k w = -1) := fun w => by
    obtain ⟨s, t, i1, -, e⟩ := hinf (coE w)
    have hs : s = 1 / 2 ∨ s = -1 / 2 := by
      have : s ∈ ({s, t} : Multiset ℂ) := by simp
      rw [e] at this
      simpa using this
    exact par_one χ hu w _ _ s (hpar w) (hchar w) (hI _ _ i1) hs
  have hco : ∀ w (z : ℂˣ), ((χ.co w z : ℂˣ) : ℂ) = chC (k w) 0 z := fun w z => by
    rw [hchar, (ha w).1]
  refine ⟨md S (S.sup N + 1), Finset.univ.image (tw k), ps χ, cm_type k,
    ⟨modulusIdeal_ne_bot _ _, fun I h _ => ps_ne χ h, fun I J h h' _ _ => ps_mul χ h h', fun a a0 h => ?_⟩, fun v hv => ?_⟩
  · rw [prod_tw]
    exact key χ S _ (by omega) (fun v hv => (hl v (hS v hv)).1) hc k (fun w => (ha w).2) hco a a0 h
  · have hvS : v ∉ S := fun c => (Set.Finite.mem_toFinset _).1 c hv
    refine ⟨isCoprime_asIdeal_md _ hvS, ?_⟩
    obtain ⟨-, β, e1, e2⟩ := hl v hv
    have nb : ‖be χ v‖ = 1 := by rw [be, χ.loc_apply]; exact hu _
    have sb : star (be χ v) = β := by
      have h1 : star (be χ v) * be χ v = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, nb]; simp
      calc star (be χ v) = star (be χ v) * (be χ v * β) := by rw [e1, mul_one]
        _ = β := by rw [← mul_assoc, h1, one_mul]
    rw [ps_self, ← e2, star_mul', sb]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring

theorem cusp_of (hD : RamanujanSelberg.Dn) (hg : ∀ᶠ v in cofinite, TotallyRealModularity.Good W v) : IsCuspModular W → EllipticModularityCMField.IsCuspidalModular W := by
  rintro ⟨⟨n, pos, φ, cu⟩, hn, hinf, hgd⟩
  dsimp only at hn
  subst hn
  obtain ⟨⟨⟨m, p⟩, hm, hU⟩, h1, hsat, hI, -, -⟩ := hD K ⟨2, pos, φ, cu⟩
  dsimp only at h1
  subst h1
  have hC : p.IsCC (Hecke.one K) := TotallyRealModularity.cc K 2 p (by norm_num) hU (hg.mono fun v hv => by
    obtain ⟨α, β, s1, ab, -⟩ := hgd v hv
    have := (hsat v _ s1).2
    show (RamanujanSelberg.satR p v).prod = 1
    rw [show RamanujanSelberg.satR p v = {α, β} from this]
    simpa using ab)
  obtain ⟨ψ, c, z, o, s, i⟩ := up2 p hU hC
  refine ⟨ψ, ⟨c, z, o, fun τ => ?_⟩, fun v hv => ?_⟩
  · have := i τ
    rwa [show p.inf τ = _ from hI τ _ (hinf τ)] at this
  · obtain ⟨α, β, s1, -, e⟩ := hgd v hv
    obtain ⟨h2, h3⟩ := hsat v _ s1
    have := s v h2
    rw [show RamanujanSelberg.satR p v = {α, β} from h3] at this
    exact ⟨α, β, this, e.symm⟩
end EllipticModularityTranslation

theorem ellipticModularityCMField_of_main (hD : RamanujanSelberg.Dn) (hG : TotallyRealModularity.GoodModelsExist) : Main → EllipticModularityCMField.Main := fun h K _ _ _ W _ => by
  have hg := (hG K W).2
  have : IsEmpty (AutomorphicRepresentationsGL.RP K) := ⟨fun w =>
    InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨a, b, c⟩ := h K W
  exact ⟨a.imp (EllipticModularityTranslation.cusp_of hD hg) (EllipticModularityTranslation.two hD hg), b, fun x y => c x (mt (EllipticModularityTranslation.two hD hg) y)⟩
end ModularityOverCMFields
end
end
