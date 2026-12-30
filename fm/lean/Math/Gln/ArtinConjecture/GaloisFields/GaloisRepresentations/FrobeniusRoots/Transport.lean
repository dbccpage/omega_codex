import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.DirectAndDual
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DegreeOneRoots
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.a12_b41 (InertiaInvariantFrobeniusRoots RF_eq_of_iso RF_eq_of_isRes dualWeilDeligne₃ isDual_dualWeilDeligne)

def extOf {x y : LocalCorrespondence.LF} (e : x.K ≃+* y.K) (hc : Continuous e) : LocalCorrespondence.Ext x y where
  f := e.toRingHom
  cont := hc
  b := IsAlgClosure.equivOfEquiv x.Kb y.Kb e
  comm a := IsAlgClosure.equivOfEquiv_algebraMap x.Kb y.Kb e a

theorem extOf_deg {x y : LocalCorrespondence.LF} (e : x.K ≃+* y.K) (hc : Continuous e) : (extOf e hc).deg = 1 := by
  unfold LocalCorrespondence.Ext.deg
  let _ : Algebra x.K y.K := e.toRingHom.toAlgebra
  let l : x.K ≃ₗ[x.K] y.K :=
    { e.toAddEquiv with
      map_smul' := fun c a => by
        show e (c * a) = e.toRingHom c * e a
        rw [map_mul]; rfl }
  exact l.finrank_eq.symm.trans (Module.finrank_self x.K)

theorem ginv {z : LocalCorrespondence.LF} (g : z.W) (v : z.Kb) : (g⁻¹ : z.W).1.1 ((g : z.W).1.1 v) = v := by
  rw [InvMemClass.coe_inv, Prod.fst_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem weil_apply_inv_apply {z : LocalCorrespondence.LF} (g : z.W) (v : z.Kb) : (g : z.W).1.1 ((g⁻¹ : z.W).1.1 v) = v := by
  rw [InvMemClass.coe_inv, Prod.fst_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem im_inv {x y : LocalCorrespondence.LF} {E : LocalCorrespondence.Ext x y} {w' : y.W} {w : x.W} (h : E.Im w' w) : E.Im w'⁻¹ w⁻¹ := by
  intro z
  have := h ((w⁻¹ : x.W).1.1 z)
  rw [weil_apply_inv_apply] at this
  rw [this, ginv]

theorem res_dual {x y : LocalCorrespondence.LF} {n : ℕ} {E : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : LocalCorrespondence.WD.IsRes E V U) :
    LocalCorrespondence.WD.IsRes E (dualWeilDeligne₃ V) (dualWeilDeligne₃ U) := by
  obtain ⟨X, hN, hρ⟩ := h
  have hXi : X.val * (X⁻¹).val = 1 := by simp
  have hiX : (X⁻¹).val * X.val = 1 := by simp
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B →
      A.transpose * (X⁻¹).val.transpose = (X⁻¹).val.transpose * B.transpose := fun A B e => by
    have e2 : (X⁻¹).val * A = B * (X⁻¹).val := by
      calc (X⁻¹).val * A = (X⁻¹).val * A * (X.val * (X⁻¹).val) := by rw [hXi, Matrix.mul_one]
        _ = (X⁻¹).val * (A * X.val) * (X⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = (X⁻¹).val * (X.val * B) * (X⁻¹).val := by rw [e]
        _ = B * (X⁻¹).val := by rw [← Matrix.mul_assoc, hiX, Matrix.one_mul]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, e2]
  let Y : GL (Fin n) ℂ := ⟨(X⁻¹).val.transpose, X.val.transpose,
    by rw [← Matrix.transpose_mul, hXi, Matrix.transpose_one], by rw [← Matrix.transpose_mul, hiX, Matrix.transpose_one]⟩
  refine ⟨Y, ?_, fun w' w hw => ?_⟩
  · show (-(U.N.transpose)) * (X⁻¹).val.transpose = (X⁻¹).val.transpose * (-(V.N.transpose))
    rw [Matrix.neg_mul, Matrix.mul_neg, key _ _ hN]
  · show (U.ρ w'⁻¹).transpose * (X⁻¹).val.transpose = (X⁻¹).val.transpose * (V.ρ w⁻¹).transpose
    exact key _ _ (hρ _ _ (im_inv hw))

section pt
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K]
  [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem clause2 (X2 : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hD : ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.DualRootsB)
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r} {t : Fin c.1 → ℝ}
    {S : RamanujanSelberg.RealIsobaricSum k} (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (w : RamanujanSelberg.Pl k) (σb : LocalCorrespondence.Irr (lf (ArtinGalois.PW.conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (lf w) r)
    (hσb : ArtinGalois.Aut.IsobaricHasFiniteParameter rr (ArtinGalois.PW.conjOf w) S (rr _ r σb)) (htr : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb σ₂)
    (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (∀ X : ℂ, LocalCorrespondence.detOn (1 - X • (rr (lf w) r σ₂).ρ Φ) (rr (lf w) r σ₂).inertiaInvariantsKerMonodromy = ∏ b,
      ((ArtinGalois.PW.roots (c.2.1 b).out.1 (ArtinGalois.PW.conjOf w)).map fun α =>
        1 - α * ((RamanujanSelberg.q (ArtinGalois.PW.conjOf w) : ℝ) : ℂ) ^ (-(t b * I)) * X).prod) ∧
    ∀ Vd : LocalCorrespondence.WD (lf w) r, (rr (lf w) r σ₂).IsDual Vd → ∀ X : ℂ, LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy =
      ∏ b, ((ArtinGalois.PW.roots ((ArtinGalois.PW.base T).star (c.2.1 b)).out.1 (ArtinGalois.PW.conjOf (ArtinGalois.PW.conjOf w))).map fun α =>
        1 - α * ((RamanujanSelberg.q (ArtinGalois.PW.conjOf w) : ℝ) : ℂ) ^ (t b * I) * X).prod := by
  obtain ⟨Φ', hΦ'⟩ := (X2.1.2.1.1 (lf (ArtinGalois.PW.conjOf w))).2.2
  obtain ⟨h1, h2⟩ := clause1 X2 L2 hD hP hr (ArtinGalois.PW.conjOf w) σb hσb Φ' hΦ'
  obtain ⟨e, Tr, hc, -, h3⟩ := htr
  have hd := extOf_deg e hc
  have hq : (lf w).q = (lf (ArtinGalois.PW.conjOf w)).q := (ArtinGaloisProofs.g1true.absNorm_conjOf w).symm
  have hres : LocalCorrespondence.WD.IsRes (extOf e hc) (rr _ r σb) (rr _ r σ₂) :=
    (((X2.1.2.2.2.2.2.2 a ε rr hr).2 _ _ (extOf e hc)).2 hd).2 r σb σ₂ Tr h3
  constructor
  · intro X
    rw [detOn_one_sub_frobenius_eq_prod_roots, RF_eq_of_isRes X2.1 (extOf e hc) hd hq hres hΦ' hΦ, ← detOn_one_sub_frobenius_eq_prod_roots]
    exact h1 X
  · intro Vd hVd X
    have hVi := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_unique hVd (isDual_dualWeilDeligne _)
    rw [detOn_one_sub_frobenius_eq_prod_roots, RF_eq_of_iso hVi, RF_eq_of_isRes X2.1 (extOf e hc) hd hq (res_dual hres) hΦ' hΦ, ← detOn_one_sub_frobenius_eq_prod_roots]
    exact h2 _ (isDual_dualWeilDeligne _) X

end pt

end ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
