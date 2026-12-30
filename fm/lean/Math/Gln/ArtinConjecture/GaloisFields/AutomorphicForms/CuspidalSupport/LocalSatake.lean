import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.Assembly
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.FixedVectors
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.HeckeEigenvalues
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionCuspidalSupport
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem sum_m_eq {n : ℕ} (l : UnitaryConverseTheorem.Lev n) : ∑ i, l.m i = n := by
  have h1 : ∀ i, l.m i = Fintype.card (l.β.B i) := fun i => by
    rw [Fintype.card_congr (l.e i).toEquiv, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv l.β.blk),
    Fintype.card_fin]

theorem m_pos {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : 0 < l.m i := by
  obtain ⟨a, ha⟩ := l.β.surj i
  exact (l.e i ⟨a, ha⟩).pos

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ex_eig {S : Finset (RamanujanSelberg.Pl K)} {t : RamanujanSelberg.Pl K → Fin n → ℂ} {V : Submodule ℂ (UnitaryConverseTheorem.GLAdeles K n → ℂ)} {l : UnitaryConverseTheorem.Lev n}
    {B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 K l)} {H : (UnitaryConverseTheorem.GLAdeles K n → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles K n → B.E)} (hU : IsModerateGrowthHeckeModule S t V) (hH : IsEquivariantMapToSections V B H) :
    ∃ φ ∈ V, EigU S t φ ∧ H φ ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, hne⟩ := hH.1
  refine hne (Submodule.span_induction (p := fun x _ => H x = 0) ?_ (map_zero H) (fun _ _ _ _ a b => by
    rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [map_smul, a, smul_zero]) (hU.2.2 hφ))
  rintro _ ⟨φ', hφ', he, g, rfl⟩
  rw [(hH.2 φ' hφ').2.2.1 g, hc φ' hφ' he]
  rfl

end

section
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}

theorem eq_of_isArchimedeanSplitCentral₂ {l : UnitaryConverseTheorem.Lev n} {t : Fin l.β.r → ℝ} {p : AutomorphicRepresentationsGL.GA K (Fin n)} (h : TwistedTraceFormula.S.IsArchimedeanSplitCentral l t p) :
    p = UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd t) := by
  have h' := UnitaryTraceFormula.InducedLocalComponent.isArchimedeanSplitCentral_levi (K := K) l t
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => (h.1 w a b).trans (h'.1 w a b).symm))
    (funext fun w => Units.ext (Matrix.ext fun a b => (h.2.1 w a b).trans (h'.2.1 w a b).symm))) (h.2.2.trans h'.2.2.symm)

theorem one_prod_eq_finiteEmbedding_of_trivial_off (v : RamanujanSelberg.Pl K) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hu : ∀ u, u ≠ v → Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) :
    ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n)) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h) := by
  refine Prod.ext rfl (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)
  by_cases e : u = v
  · subst e; rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd]
  · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact hu u e

end

section
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
open Polynomial in
theorem multiset_eq_of_esymm_eq₈ {a b : Multiset ℂ} (hc : Multiset.card a = Multiset.card b)
    (h : ∀ k, 1 ≤ k → k ≤ Multiset.card a → a.esymm k = b.esymm k) : a = b := by
  have hp : (a.map fun r => X - C r).prod = (b.map fun r => X - C r).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [h j hj0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem heckeElement_eq_diagonal_uniformizer (v : RamanujanSelberg.Pl K) (k : ℕ) : UnitaryTraceFormula.tk v n k = RamanujanSelberg.blockScalarDiagonal k (SymplecticTransfer.unif v) := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  by_cases h : (i : ℕ) < k <;> simp [h]

theorem sq_cast (v : RamanujanSelberg.Pl K) (N : ℕ) :
    ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((N : ℂ) / 2) = ((√(RamanujanSelberg.q v) ^ N : ℝ) : ℂ) := by
  have hq : (0 : ℝ) ≤ SymplecticTransfer.qv v := by unfold SymplecticTransfer.qv; positivity
  rw [Complex.ofReal_pow, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by exact hq), div_eq_mul_one_div,
    Complex.cpow_nat_mul]
  push_cast
  rfl

theorem satakeEigenvalue_heckeElement_eq_esymm (v : RamanujanSelberg.Pl K) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    sphericalHeckeEigenvalue₂ v t (UnitaryTraceFormula.tk v n k) = ((√(RamanujanSelberg.q v) ^ (k * (n - k)) : ℝ) : ℂ) * (Finset.univ.val.map t).esymm k := by
  obtain ⟨k1, k2, J, h1, h2, e, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif k hk
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1 h2 hJ
  rw [heckeElement_eq_diagonal_uniformizer, e, ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t _ (ArtinGaloisProofs.a12_satake.reps_congr h1 h2 rfl hJ)]
  have : NeZero n := ⟨hn.ne'⟩
  have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := v) ht).2 k hk J hJ 1
  simp only [one_mul] at this
  rw [this, LocalHarmonicAnalysis.Sph.iwasawaSphericalFunction_of_integral (one_mem _), mul_one, ArtinGaloisProofs.a12_satake.cc, Finset.esymm_map_val, RamanujanSelberg.HeckeCosetSatake.delta k hk]
end

theorem cuspidalSupportLocal_holds : CuspidalSupportLocal := by
  intro hIn hSat K _ n S t V l ρ R H s hn ht0 hU hH hInfB hexp
  obtain ⟨φ0, hφ0, hE, hH0⟩ := ex_eig hU hH
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hH0
  obtain ⟨hc, heq, hrt, -⟩ := hH.2 φ0 hφ0
  have hd : (Module.finrank ℚ K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  let z : Fin l.β.r → ℂ := fun i => s i / ((Module.finrank ℚ K : ℂ) * l.m i) - TwistedTraceFormula.S.halfModulusExponent₃ l i
  have hInd : TwistedTraceFormula.S.IsInducedRepresentationElement l z R (H φ0) := by
    refine ⟨hc, ⟨a0, ha0⟩, heq, fun t' p a hp => ?_⟩
    rw [eq_of_isArchimedeanSplitCentral₂ hp, hexp φ0 hφ0 t' a]
    have e : TwistedTraceFormula.S.eA K l z t' = ∑ i, s i * t' i := Finset.sum_congr rfl fun i _ => by
      have h2 : ((Module.finrank ℚ K : ℂ) * l.m i) ≠ 0 := mul_ne_zero hd (Nat.cast_ne_zero.2 (m_pos l i).ne')
      have hm : (l.m i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (m_pos l i).ne'
      simp only [z]
      field_simp
      ring
    rw [e]
  have hK : ∀ v ∉ S, ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, H φ0 (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = H φ0 a := by
    intro v hv h h1 h2 a
    rw [one_prod_eq_finiteEmbedding_of_trivial_off v h h2]
    have e1 : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h)) φ0 = φ0 :=
      funext fun g => (hE v hv).1 _ (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact h1) g
    have := congrFun (hrt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h))) a
    rw [e1] at this
    exact this.symm
  have hHk : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 n, ∀ (ℓ : R.B.E →L[ℂ] ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)),
      TwistedTraceFormula.S.hR v k (fun x => ℓ (H φ0 (a.1, x))) a.2 = sphericalHeckeEigenvalue₂ v (t v) (UnitaryTraceFormula.tk v n k) * ℓ (H φ0 a) := by
    intro v hv k hk ℓ a
    rw [UnitaryTraceFormula.InducedLocalComponent.hR_eq_sum_cosets]
    have hE2 := (hE v hv).2 (UnitaryTraceFormula.tk v n k)
    rw! [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hE2
    have horb : MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ((UnitaryTraceFormula.tk v n k : GL (Fin n) (AdelicSymplecticBasics.Fv K v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) =
        UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (UnitaryTraceFormula.tk v n k) := by
      ext c
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
    have heig : ∀ g, ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, φ0 (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v d.out) =
        sphericalHeckeEigenvalue₂ v (t v) (UnitaryTraceFormula.tk v n k) * φ0 g := fun g => by
      rw [← hE2 g, horb, finsum_mem_eq_finite_toFinset_sum]
    have e2 : ∀ d : GL (Fin n) (AdelicSymplecticBasics.Fv K v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n),
        ((a.1, a.2 * UnitaryTraceFormula.inc v d.out) : AutomorphicRepresentationsGL.GA K (Fin n)) = a * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v d.out := fun d => by
      rw [← UnitaryTraceFormula.InducedLocalComponent.one_inc_eq_finitePlace_embedding]; exact Prod.ext (mul_one _).symm rfl
    simp only [e2]
    rw [← map_sum]
    have e3 : ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, H φ0 (a * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v d.out) =
        H (∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v d.out) φ0) a := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hrt]; rfl
    have e4 : ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v d.out) φ0 =
        sphericalHeckeEigenvalue₂ v (t v) (UnitaryTraceFormula.tk v n k) • φ0 := funext fun g => by
      rw [Finset.sum_apply]
      exact heig g
    rw [e3, e4, map_smul, Pi.smul_apply, map_smul, smul_eq_mul]
  refine ⟨z, fun v hv => ⟨fun i => TwistedTraceFormula.S.sphericalOfConstantTerm_holds K n l ρ z R (H φ0) v hInd (hK v hv) i, ?_⟩⟩
  have hsat := TwistedTraceFormula.S.satakeOfConstantTerm_holds K n l ρ z R (H φ0) v (fun k => sphericalHeckeEigenvalue₂ v (t v) (UnitaryTraceFormula.tk v n k)) hInd (hK v hv) (hHk v hv)
  have hcard : ∀ i, Multiset.card (RamanujanSelberg.satR (ρ i) v) = l.m i := fun i => by
    obtain ⟨-, -, hs1, hs2⟩ := hIn.dic.satU K (l.m i) (ρ i) v
    obtain ⟨α, hα⟩ := hs1.1 (TwistedTraceFormula.S.sphericalOfConstantTerm_holds K n l ρ z R (H φ0) v hInd (hK v hv) i)
    rw [hs2 α hα]
    simp
  apply multiset_eq_of_esymm_eq₈
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_sum]
    simp only [Multiset.card_map, hcard]
    exact (sum_m_eq l).symm
  · intro k hk1 hkn
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hkn
    have h1 := hsat k (Finset.mem_Icc.2 ⟨hk1, hkn⟩)
    rw [satakeEigenvalue_heckeElement_eq_esymm v (t v) (ht0 v) (by omega) hkn, UnitaryTraceFormula.ev, sq_cast] at h1
    have hne : ((√(RamanujanSelberg.q v) ^ (k * (n - k)) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < RamanujanSelberg.q v := by
        unfold RamanujanSelberg.q
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
      exact_mod_cast (pow_pos (Real.sqrt_pos.2 this) _).ne'
    exact mul_left_cancel₀ hne h1
end ArtinGaloisProofs.EigenfunctionCuspidalSupport
