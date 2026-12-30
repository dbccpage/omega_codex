import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.Main
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.EigenfunctionCuspidalSupport

def CuspidalSupportLocalExponent : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → SatakeG → ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (S : Finset (RamanujanSelberg.Pl K))
  (t : RamanujanSelberg.Pl K → Fin n → ℂ) (V : Submodule ℂ (UnitaryConverseTheorem.GLAdeles K n → ℂ)) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) H (s : Fin l.β.r → ℂ), (∀ v i, t v i ≠ 0) → IsModerateGrowthHeckeModule S t V → IsEquivariantMapToSections V R.B H →
  (∀ φ ∈ V, ∀ x g, H φ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd x) * g) = exp (∑ i, s i * x i) • H φ g) →
  ∀ v ∉ S, (∀ i, ((ρ i).loc v).Sph) ∧ Finset.univ.val.map (t v) = ∑ i, (RamanujanSelberg.satR (ρ i) v).map fun a =>
    a * (RamanujanSelberg.q v : ℂ) ^ (-(s i / ((Module.finrank ℚ K : ℂ) * l.m i) - TwistedTraceFormula.S.halfModulusExponent₃ l i))

theorem cuspidalSupportLocalExponent_holds : CuspidalSupportLocalExponent := by
  intro hIn hSat K _ n S t V l ρ R H s ht0 hU hH hexp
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
  intro v hv
  refine ⟨fun i => TwistedTraceFormula.S.sphericalOfConstantTerm_holds K n l ρ z R (H φ0) v hInd (hK v hv) i, ?_⟩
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
end ArtinGaloisProofs.GlobalParameterIdentity
