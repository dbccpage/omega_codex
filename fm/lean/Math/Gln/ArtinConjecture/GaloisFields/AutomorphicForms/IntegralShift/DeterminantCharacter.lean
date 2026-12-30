import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormDetTwistShift
variable (L : NumberFieldOddRank)

def detNormPowerCharacter (e : ℤ) : FiniteAdelicGL₁₂ L →* ℂˣ where
  toFun g := Units.mk0 (((AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det g) : ℝ) : ℂ) ^ e)
    (zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _).ne'))
  map_one' := Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one])
  map_mul' a b := Units.ext (by simp [AutomorphicRepresentationsGL.finiteIdelicNorm_mul, mul_zpow])

theorem detNormPowerCharacter_val (e : ℤ) (g : FiniteAdelicGL₁₂ L) :
    (detNormPowerCharacter L e g : ℂ) = ((AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det g) : ℝ) : ℂ) ^ e := rfl

theorem det_at (g : FiniteAdelicGL₁₂ L) (w : RamanujanSelberg.Pl L.K) :
    AutomorphicRepresentationsGL.ev w ((Matrix.GeneralLinearGroup.det g : (FiniteAdeleRing (𝓞 L.K) L.K)ˣ) : FiniteAdeleRing (𝓞 L.K) L.K) = (comp L g w).det :=
  RingHom.map_det (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl L.K => u.adicCompletion L.K) w) g.val

theorem detCharacter_eq_one_of_mem_level (e : ℤ) {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))}
    (hU : IsProd L U Uw) (hc : ∀ w, IsCompact (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K)))) {u : FiniteAdelicGL₁₂ L} (hu : u ∈ U) :
    detNormPowerCharacter L e u = 1 := by
  refine Units.ext ?_
  rw [detNormPowerCharacter_val]
  suffices h : AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det u) = 1 by simp [h]
  refine finprod_eq_one_of_forall_eq_one fun w => ?_
  obtain ⟨h, hh, he⟩ := (hU.1 u).1 hu w
  rw [det_at, ← he]
  obtain ⟨M, hM⟩ := ((hc w).image (f := fun k : GL (Fin L.N) (w.adicCompletion L.K) => ‖k.val.det‖)
    (Units.continuous_val.matrix_det.norm)).bddAbove
  have le : ∀ v ∈ Uw w, ‖v.val.det‖ ≤ 1 := fun v hv => by
    by_contra hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 hlt)
    refine absurd (hM ⟨v ^ n, (Uw w).pow_mem hv n, ?_⟩) (not_le.2 hn)
    show ‖(v ^ n).val.det‖ = _
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow]
  refine le_antisymm (le h hh) ?_
  have h1 : ‖h.val.det‖ * ‖(h⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  nlinarith [le _ ((Uw w).inv_mem hh), norm_nonneg h.val.det]

theorem detCharacter_rational_eq_abs_norm_zpow (e : ℤ) (γ : GL (Fin L.N) L.K) :
    (detNormPowerCharacter L e (iK L γ) : ℂ) = ((|Algebra.norm ℚ γ.val.det| : ℚ) : ℂ) ^ (-e) := by
  rw [detNormPowerCharacter_val]
  have h : AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det (iK L γ)) = ((|Algebra.norm ℚ γ.val.det| : ℚ) : ℝ)⁻¹ := by
    rw [← Rat.cast_inv, ← FinitePlace.prod_eq_inv_abs_norm (Matrix.GeneralLinearGroup.det_ne_zero γ),
      ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun w => ?_
    rw [det_at, show comp L (iK L γ) w = (algebraMap L.K (w.adicCompletion L.K)).mapMatrix γ.val from rfl,
      ← RingHom.map_det, FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  rw [h, Complex.ofReal_inv, Complex.ofReal_ratCast, inv_zpow, zpow_neg]

theorem norm_uniformiser (w : RamanujanSelberg.Pl L.K) {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    ‖(ϖ : w.adicCompletion L.K)‖ = (RamanujanSelberg.q w)⁻¹ := by
  have h : Valued.v (ϖ : w.adicCompletion L.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [RamanujanSelberg.q, WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg_one, NNReal.coe_inv, NNReal.coe_natCast]

theorem q_pos (w : RamanujanSelberg.Pl L.K) : 0 < RamanujanSelberg.q w := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem detCharacter_of_isLoc (e : ℤ) (w : RamanujanSelberg.Pl L.K) (j : ℕ) (hj : j ≤ L.N) {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {t : FiniteAdelicGL₁₂ L}
    (ht : IsLoc L w j ϖ t) : (detNormPowerCharacter L e t : ℂ) = (((RamanujanSelberg.q w)⁻¹ ^ j : ℝ) : ℂ) ^ e := by
  rw [detNormPowerCharacter_val]
  congr 2
  have hd : ∀ w', (comp L t w').det = ∏ a : Fin L.N, (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion L.K) else 1) := by
    intro w'
    rw [show comp L t w' = Matrix.diagonal fun a : Fin L.N =>
        (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion L.K) else 1) from
      Matrix.ext fun a b => by rw [ht, Matrix.diagonal_apply], Matrix.det_diagonal]
  refine (finprod_eq_single _ w fun w' hw' => ?_).trans ?_
  · rw [det_at, hd, Finset.prod_eq_one (fun a _ => by rw [dif_neg (fun h => hw' h.1)]), norm_one]
  · rw [det_at, hd, norm_prod]
    refine Eq.trans (Finset.prod_congr rfl (g := fun a : Fin L.N => if a.val < j then (RamanujanSelberg.q w)⁻¹ else 1) fun a _ => ?_) ?_
    · by_cases h : a.val < j
      · rw [dif_pos ⟨rfl, h⟩, if_pos h]; exact norm_uniformiser L w hϖ
      · rw [dif_neg (fun h' => h h'.2), if_neg h, norm_one]
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt]
      congr 1
      omega

end ArtinGaloisProofs.NormDetTwistShift
