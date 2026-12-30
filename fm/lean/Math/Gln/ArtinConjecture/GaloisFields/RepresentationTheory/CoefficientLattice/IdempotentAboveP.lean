import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.LatticeIsomorphism
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.LocalIdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
open AutomorphicRepresentationsGL (ev)
open ArtinGaloisProofs.LocalIdeleConjugation (sg)

variable {K : Type} [Field K] [NumberField K]

open Classical in
def epsP (p : ℕ) (K : Type) [Field K] [NumberField K] : AutomorphicRepresentationsGL.FiniteAdeles₄ K :=
  ⟨fun v => if (p : 𝓞 K) ∈ v.asIdeal then 1 else 0, Filter.Eventually.of_forall fun v => by
    dsimp only
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩

open Classical in
theorem eval_idempotentAboveP (p : ℕ) (u : RamanujanSelberg.Pl K) : ev u (epsP p K) = if (p : 𝓞 K) ∈ u.asIdeal then 1 else 0 := rfl

open Classical in
theorem ev_sg1 (u v : RamanujanSelberg.Pl K) : ev u (sg v 1) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h; rw [if_pos rfl, ArtinGaloisProofs.LocalIdeleConjugation.eval_finiteAdeleSingle_self]
  · rw [if_neg h, ArtinGaloisProofs.LocalIdeleConjugation.eval_finiteAdeleSingle_of_ne h]

theorem map_sg_one_eq_zero_of_notMem {p : ℕ} [Fact p.Prime] (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]) (hc : Continuous φ) (v : RamanujanSelberg.Pl K)
    (hv : (p : 𝓞 K) ∉ v.asIdeal) : φ (sg v 1) = 0 := by
  obtain ⟨l, hl, hlv⟩ := ArtinGaloisProofs.LocalIdeleConjugation.exists_prime_mem v
  have hlp : l ≠ p := by rintro rfl; exact hv hlv
  refine ArtinGaloisProofs.LocalIdeleConjugation.map_finiteAdeleSingle_one_eq_zero φ hc hlv ?_
  have e : algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) ((l : 𝓞 K) : K) = (l : AutomorphicRepresentationsGL.FiniteAdeles₄ K) := by simp
  rw [e, map_natCast, ArtinGaloisProofs.LocalIdeleConjugation.norm_nat hl hlp]

theorem map_idempotentAboveP {p : ℕ} [Fact p.Prime] (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]) (hc : Continuous φ) : φ (epsP p K) = 1 := by
  classical
  let a : Finset (RamanujanSelberg.Pl K) → AutomorphicRepresentationsGL.FiniteAdeles₄ K := fun T => 1 - ∑ v ∈ T, sg v 1
  have ha : ∀ T u, ev u (a T) = if u ∈ T then ev u 0 else 1 := by
    intro T u
    simp only [a, map_sub, map_one, map_sum, ev_sg1, map_zero, Finset.sum_ite_eq]
    split_ifs <;> simp
  have t : Tendsto (fun T => φ (a T)) atTop (𝓝 0) := by
    have := (hc.tendsto 0).comp (ArtinGaloisProofs.LocalIdeleConjugation.tendsto_finiteAdele_truncation 0 a ha)
    simpa [Function.comp_def] using this
  have key : ∀ T, φ (1 - epsP p K) * φ (a T) = φ (1 - epsP p K) := by
    intro T
    rw [← map_mul]
    have e : (1 - epsP p K) * a T = (1 - epsP p K) - ∑ v ∈ T, (1 - epsP p K) * sg v 1 := by
      simp only [a, mul_sub, mul_one, Finset.mul_sum]
    rw [e, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro v _
    by_cases hv : (p : 𝓞 K) ∈ v.asIdeal
    · have : (1 - epsP p K) * sg v 1 = 0 := AutomorphicRepresentationsGL.ext_ev fun u => by
        rw [map_mul, map_sub, map_one, eval_idempotentAboveP, ev_sg1, map_zero]
        by_cases h : u = v
        · subst h; simp [hv]
        · simp [h]
      rw [this, map_zero]
    · rw [map_mul, map_sg_one_eq_zero_of_notMem φ hc v hv, mul_zero]
  have t2 : Tendsto (fun T => φ (1 - epsP p K) * φ (a T)) atTop (𝓝 (φ (1 - epsP p K) * 0)) := t.const_mul _
  simp only [key, mul_zero] at t2
  have h0 : φ (1 - epsP p K) = 0 := tendsto_nhds_unique tendsto_const_nhds t2
  rw [map_sub, map_one] at h0
  exact (sub_eq_zero.1 h0).symm

section pts
open scoped Classical
variable {N : ℕ} (p : ℕ)

def hO (y : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N) (Fin N) (𝓞 K) := 1 + (p : 𝓞 K) • y
def hKm (y : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N) (Fin N) K := (hO p y).map (algebraMap (𝓞 K) K)
def hIm (y : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N) (Fin N) K := (hKm p y).det⁻¹ • (hKm p y).adjugate

theorem det_hO_notMem (y : Matrix (Fin N) (Fin N) (𝓞 K)) (v : RamanujanSelberg.Pl K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    (hO p y).det ∉ v.asIdeal := by
  intro h
  have hp : ((p : 𝓞 K ⧸ v.asIdeal)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hv
  have e : (Ideal.Quotient.mk v.asIdeal).mapMatrix (hO p y) = 1 := by
    ext i j
    simp [hO, Matrix.one_apply, hp, apply_ite]
  have e2 : Ideal.Quotient.mk v.asIdeal (hO p y).det = Ideal.Quotient.mk v.asIdeal 1 := by
    rw [RingHom.map_det, e, det_one, map_one]
  have hs := Ideal.Quotient.eq.1 e2
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by simpa using v.asIdeal.sub_mem h hs
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem det_hKm (y : Matrix (Fin N) (Fin N) (𝓞 K)) : (hKm p y).det = algebraMap (𝓞 K) K (hO p y).det := by
  rw [hKm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem hIm_mul (y : Matrix (Fin N) (Fin N) (𝓞 K)) (v : RamanujanSelberg.Pl K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    hIm p y * hKm p y = 1 ∧ hKm p y * hIm p y = 1 := by
  have hd : (hKm p y).det ≠ 0 := by
    rw [det_hKm]
    intro h0
    exact det_hO_notMem p y v hv ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).1 h0 ▸ v.asIdeal.zero_mem)
  constructor
  · rw [hIm, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [hIm, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem hKm_mul' (y : Matrix (Fin N) (Fin N) (𝓞 K)) (v : RamanujanSelberg.Pl K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    hKm p y * hIm p y = 1 := (hIm_mul p y v hv).2

theorem int_mem (w : RamanujanSelberg.Pl K) (x : 𝓞 K) :
    algebraMap K (w.adicCompletion K) (x : K) ∈ w.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (x : K)
  rw [show ((x : K) : w.adicCompletion K) = algebraMap K (w.adicCompletion K) (x : K) from rfl] at this
  rw [this, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one _ _

theorem inv_mem (w : RamanujanSelberg.Pl K) (x : 𝓞 K) (hx : x ∉ w.asIdeal) :
    (algebraMap K (w.adicCompletion K) (x : K))⁻¹ ∈ w.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀]
  have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (x : K)
  rw [show ((x : K) : w.adicCompletion K) = algebraMap K (w.adicCompletion K) (x : K) from rfl] at this
  rw [this, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 hx, inv_one]

theorem hKm_mem (y : Matrix (Fin N) (Fin N) (𝓞 K)) (w : RamanujanSelberg.Pl K) (i j : Fin N) :
    algebraMap K (w.adicCompletion K) (hKm p y i j) ∈ w.adicCompletionIntegers K :=
  int_mem w _

theorem hIm_mem (y : Matrix (Fin N) (Fin N) (𝓞 K)) (w : RamanujanSelberg.Pl K) (hw : (p : 𝓞 K) ∈ w.asIdeal) (i j : Fin N) :
    algebraMap K (w.adicCompletion K) (hIm p y i j) ∈ w.adicCompletionIntegers K := by
  have e : hIm p y i j = ((hO p y).det : K)⁻¹ * (((hO p y).adjugate i j : 𝓞 K) : K) := by
    rw [hIm, Matrix.smul_apply, smul_eq_mul, det_hKm, hKm, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  rw [e, map_mul, map_inv₀]
  exact mul_mem (inv_mem w _ (det_hO_notMem p y w hw)) (int_mem w _)

theorem ev_alg (u : RamanujanSelberg.Pl K) (x : K) : ev u (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x) = algebraMap K (u.adicCompletion K) x := rfl

def gMat (M : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) :=
  epsP p K • M.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) + (1 - epsP p K) • 1

theorem gMat_ev (M : Matrix (Fin N) (Fin N) K) (u : RamanujanSelberg.Pl K) :
    (gMat p M).map (ev u) = if (p : 𝓞 K) ∈ u.asIdeal then M.map (algebraMap K (u.adicCompletion K)) else 1 := by
  ext i j
  simp only [gMat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub,
    map_one, eval_idempotentAboveP, ev_alg]
  split_ifs with h
  · simp
  · simp [Matrix.one_apply, apply_ite]

theorem mat_ext {M M' : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} (h : ∀ u, M.map (ev u) = M'.map (ev u)) : M = M' := by
  exact Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => congrFun (congrFun (h u) i) j

theorem gMat_mul (M M' : Matrix (Fin N) (Fin N) K) (hMM : ∀ u : RamanujanSelberg.Pl K, (p : 𝓞 K) ∈ u.asIdeal → M * M' = 1) :
    gMat p M * gMat p M' = 1 := by
  refine mat_ext fun u => ?_
  rw [Matrix.map_mul, gMat_ev, gMat_ev, Matrix.map_one _ (map_zero _) (map_one _)]
  split_ifs with h
  · rw [← Matrix.map_mul, hMM u h, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [mul_one]

def gPt (y : Matrix (Fin N) (Fin N) (𝓞 K)) : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N :=
  ⟨gMat p (hIm p y), gMat p (hKm p y), gMat_mul p _ _ fun u h => (hIm_mul p y u h).1,
    gMat_mul p _ _ fun u h => (hKm_mul' p y u h)⟩

theorem gPt_inv [Fact p.Prime] (y : Matrix (Fin N) (Fin N) (𝓞 K)) (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]) (hc : Continuous φ)
    (i j : Fin N) : φ (((gPt p y)⁻¹ : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N).val i j) = φ (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (hKm p y i j)) := by
  show φ (gMat p (hKm p y) i j) = _
  simp [gMat, map_idempotentAboveP φ hc]

theorem component_point_mem_maximalCompact (y : Matrix (Fin N) (Fin N) (𝓞 K)) (w : RamanujanSelberg.Pl K) : ArtinGalois.Z.cpt w (gPt p y) ∈ RamanujanSelberg.KO w N := by
  by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
  · let A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K) := Matrix.of fun i j => ⟨_, hIm_mem p y w hw i j⟩
    let A' : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K) := Matrix.of fun i j => ⟨_, hKm_mem p y w i j⟩
    have hA : A.map (w.adicCompletionIntegers K).subtype = (hIm p y).map (algebraMap K _) := rfl
    have hA' : A'.map (w.adicCompletionIntegers K).subtype = (hKm p y).map (algebraMap K _) := rfl
    have h1 : A * A' = 1 := Matrix.map_injective (f := (w.adicCompletionIntegers K).subtype) Subtype.val_injective (by
      beta_reduce
      rw [Matrix.map_mul, hA, hA', ← Matrix.map_mul, (hIm_mul p y w hw).1, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)])
    have h2 : A' * A = 1 := Matrix.map_injective (f := (w.adicCompletionIntegers K).subtype) Subtype.val_injective (by
      beta_reduce
      rw [Matrix.map_mul, hA', hA, ← Matrix.map_mul, (hIm_mul p y w hw).2, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)])
    refine ⟨⟨A, A', h1, h2⟩, Units.ext ?_⟩
    show A.map (w.adicCompletionIntegers K).subtype = (gMat p (hIm p y)).map (ev w)
    rw [hA]
    have := gMat_ev p (hIm p y) w
    rw [if_pos hw] at this
    exact this.symm
  · have : ArtinGalois.Z.cpt w (gPt p y) = 1 := Units.ext (by
      show (gMat p (hIm p y)).map (ev w) = 1
      have := gMat_ev p (hIm p y) w
      rw [if_neg hw] at this
      exact this)
    rw [this]; exact one_mem _

end pts

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
