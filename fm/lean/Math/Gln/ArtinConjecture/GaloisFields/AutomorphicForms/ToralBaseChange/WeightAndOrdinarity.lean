import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.LocalDegrees
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.CuspidalStatement
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Fld Qb Ql)
open ArtinGalois.Fam
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

theorem dual_symm {x : LF} {n : ℕ} {V V' : WD x n} (h : WD.IsDual V V') : WD.IsDual V' V := by
  obtain ⟨M, hN, hM⟩ := h
  obtain ⟨M', hM'⟩ := (Matrix.isUnit_transpose (A := M.val)).2 M.isUnit
  refine ⟨M', ?_, fun w => ?_⟩
  · rw [hM', ← Matrix.transpose_mul]
    have := congrArg Matrix.transpose hN
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg] at this
    rw [this, neg_neg]
  · rw [hM']
    have := congrArg Matrix.transpose (hM w)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at this
    exact this

theorem weilDeligneCharInv_im {x y : LF} {e : Ext x y} {U : WD x 1} {U' : WD y 1}
    (h : ∀ g' g, e.Im g' g → U'.ρ g' 0 0 = U.ρ g 0 0) :
    ∀ g' g, e.Im g' g → (weilDeligneCharInv U').ρ g' 0 0 = (weilDeligneCharInv U).ρ g 0 0 := fun g' g hg => by
  rw [weilDeligneCharInv_apply, weilDeligneCharInv_apply, h g' g hg]

theorem unr_im (hC : LocalCorrespondence.LLC) {x y : LF} (e : Ext x y) {U : WD x 1} {U' : WD y 1}
    (h : ∀ g' g, e.Im g' g → U'.ρ g' 0 0 = U.ρ g 0 0) (hU : U.Unr) : U'.Unr := by
  refine ⟨monodromy_eq_zero_of_dim_one U', ArtinGaloisProofs.DegreeOneTowerBaseChange.inv_top fun g' hg' => ?_⟩
  obtain ⟨g, hg, -⟩ := hC.2.1.2.1 x y e g'
  rw [one_mat (U'.ρ g'), h g' g hg, ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hU.2 (ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hC e hg hg')]
  simp

theorem parE_of_hasWt {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hw : HasWt lam φ)
    (e0 : D.K →+* ℂ) (τ : D.F →+* Ql B.p) (ha : D.Above ((B.iC.symm : ℂ →+* Ql B.p).comp e0) τ) :
    HasEmbeddingParameter e0 φ (parOf lam τ) := by
  intro w hwc
  refine ⟨fun h => (hw w hwc τ).1 (h ▸ ha), fun h => (hw w hwc τ).2 (h ▸ ha)⟩

set_option maxHeartbeats 800000 in
theorem clause_one (hL : L3a) (hI : BaseChangeIsobaricSum) (hJ : BaseChangeLocallyExact) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC)
    (B : Base) (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K') (hT : CycTower D.K K')
    [IsTotallyComplex D.K]
    (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ) (hf : IsForm n χ φ) (ht : TorAll φ)
    (hb : IsCuspidalWeakBaseChange₂ D K' hK φ φ') :
    (∃ φ'' : RamanujanSelberg.G K' D.N → ℂ, ∃ hn : 0 < D.N, WChain D.N hn D.K φ K' φ'' ∧ SameSatakeParametersAE φ'' φ' ∧ IsAlmostSphericalCuspForm φ) ∧
    TorAll φ' ∧ HasWtK D K' hK (lamOf χ) φ' ∧
      ∀ (v : D.P) (w : RamanujanSelberg.Pl K'), PlaceLiesAbove w v.1 → IsOrdinaryOverExtension D K' hK (lamOf χ) v.1 (χ.χ v) w φ' := by
  have hn : 0 < D.N := by have := B.h7; unfold Datum.N; omega
  obtain ⟨h1, h2, hw⟩ := hb
  have hbc : IsCuspidalBaseChange₃ φ φ' := baseChange_of_weakBaseChange hK hn h1 h2 (sph_of_weak hK hn h1 h2 hw) hw
  have hφ : IsAlmostSphericalCuspForm φ := ⟨h1, hbc.2.2.1⟩
  obtain ⟨φ'', hc, hP⟩ := chain_ex hI hs hB hC hn (tower_refine hT) hbc
  refine ⟨⟨φ'', hn, hc, hP, hφ⟩, hP.torAll (torAll_chain hL hC.2.1 hc ht), ?_, ?_⟩
  · intro w hwc τ
    have key : ∀ e' : K' →+* ℂ, AboveK D K' hK ((B.iC.symm : ℂ →+* Ql B.p).comp e') τ →
        HasEmbeddingParameter e' φ' (parOf (lamOf χ) τ) := fun e' he => by
      refine hP.parE_of_sameSatakeParametersAE ((par_chain hJ hc hK e' _).1 (parE_of_hasWt hf.2.2.1 _ τ ⟨?_, ?_⟩))
      · exact (RingHom.ext fun _ => rfl).trans he.1
      · exact (RingHom.ext fun _ => rfl).trans he.2
    exact ⟨fun h => (key _ h w hwc).1 rfl, fun h => (key _ h w hwc).2 rfl⟩
  · intro v w how
    letI : Algebra D.F K' := (IntermediateField.inclusion (D.hFK.trans hK)).toRingHom.toAlgebra
    intro a ε r hA V V' hV hab hnab
    obtain ⟨u0, e, V0, hou, he, hV0, hU⟩ := below_chain hL hC hs hφ ht hc hA w V (hP.symm.parF_of_sameSatakeParametersAE hV)
    obtain ⟨u1, e1, d, hou1, he1, hnp, hsum⟩ := deg_chain (p := B.p) hC hc w hK
    obtain rfl : u1 = u0 := place_below_unique₂ hK hou1 hou
    have huv : PlaceLiesAbove u1 v.1 := by
      obtain ⟨v', f, hv'⟩ := exists_liesOverWithResidueDegree D.hFK u1
      obtain rfl : v' = v.1 := place_below_unique₂ (D.hFK.trans hK) (place_over_trans₃ D.hFK hv'.1 hou) how
      exact hv'.1
    have hiff : LiesAboveFixedPrime (B := B) K' w ↔ D.AbP u1 := by
      constructor
      · rintro ⟨q, hq, hqi⟩
        obtain ⟨q', f, hq'⟩ := exists_liesOverWithResidueDegree D.hEK u1
        obtain rfl : q' = q := place_below_unique₂ (D.hEK.trans hK) (place_over_trans₃ D.hEK hq'.1 hou) hq
        exact ⟨q', hq'.1, hqi⟩
      · rintro ⟨q, hq, hqi⟩
        exact ⟨q, place_over_trans₃ D.hEK hq hou, hqi⟩
    obtain ⟨T, hT, -⟩ := ht u1 a ε r hA V0 hV0
    obtain ⟨V0', hd1, hd2⟩ : ∃ V0', (D.AbP u1 → V0' = V0) ∧ (¬ D.AbP u1 → WD.IsDual V0 V0') := by
      by_cases hA' : D.AbP u1
      · exact ⟨V0, fun _ => rfl, fun h => absurd hA' h⟩
      · obtain ⟨V1, hd0⟩ := dual_ex hT
        exact ⟨V1, fun h => absurd h hA', fun _ => hd0⟩
    obtain ⟨U, hs', hUn, hUc, hUp⟩ := hf.2.2.2.2.2.1 v u1 huv a ε r hA V0 V0' hV0 hd1 hd2
    obtain ⟨U', hsumU, hrel⟩ : ∃ U' : Fin D.N → WD (LocalCorrespondence.lf w) 1,
        WD.IsSum U' 0 V' ∧ ∀ i g' g, e.Im g' g → (U' i).ρ g' 0 0 = (U i).ρ g 0 0 := by
      by_cases hA' : D.AbP u1
      · rw [hd1 hA'] at hs'
        obtain ⟨U', hU', hr⟩ := hU U hs'
        exact ⟨U', (hab (hiff.2 hA')).symm ▸ hU', hr⟩
      · obtain ⟨U', hU', hr⟩ := hU _ (sum_dual (hd2 hA') hs')
        refine ⟨fun i => weilDeligneCharInv (U' i), sum_dual (dual_symm (hnab fun h => hA' (hiff.1 h))) hU', fun i g' g hg => ?_⟩
        rw [weilDeligneCharInv_apply, hr i g' g hg, weilDeligneCharInv_apply, inv_inv]
    refine ⟨U', hsumU, fun i hi => unr_im hC e (hrel i) (hUn i hi), ?_, ?_⟩
    · intro eT heT x u hx g hg
      obtain ⟨g0, hg0, -⟩ := hC.2.1.2.1 _ _ e g
      let _ : Algebra D.F D.K := (IntermediateField.inclusion D.hFK).toRingHom.toAlgebra
      obtain ⟨e01, overlapIso_one_tmul⟩ : ∃ e01 : Ext (LocalCorrespondence.lf v.1) (LocalCorrespondence.lf u1), e01.Over := by
        have hv : u1.under (𝓞 D.F) = v.1 := under_of_over₂ D.hFK huv
        rw [← hv]
        exact hC.2.1.2.2 D.F D.K u1
      have hf' : eT.f = (extComp e01 e).f :=
        extension_eq_on_completion (D.hFK.trans hK) (extOver_of_over _ eT heT) (eOv_extComp D.hFK (extOver_of_over D.hFK e01 overlapIso_one_tmul) he)
      rw [hrel _ g g0 hg0]
      refine hUc e01 overlapIso_one_tmul x _ ?_ g0 rfl
      rw [artin_eq_nm_of_im hC hA e hg0, hg, ← hx, extensionNorm_congr hf', nm_extComp hC e01 e u.ne_zero]
    · intro x z hxp hz
      obtain ⟨g, hg⟩ := (hA.1 (LocalCorrespondence.lf w)).1 x
      obtain ⟨g0, hg0, -⟩ := hC.2.1.2.1 _ _ e g
      let _ : Algebra D.F D.K := (IntermediateField.inclusion D.hFK).toRingHom.toAlgebra
      obtain ⟨e01, overlapIso_one_tmul⟩ : ∃ e01 : Ext (LocalCorrespondence.lf v.1) (LocalCorrespondence.lf u1), e01.Over := by
        have hv : u1.under (𝓞 D.F) = v.1 := under_of_over₂ D.hFK huv
        rw [← hv]
        exact hC.2.1.2.2 D.F D.K u1
      have h1u : ∀ g1, a (LocalCorrespondence.lf u1) g1 = 1 → (U (lastIndex₂ D)).ρ g1 0 0 = 1 := fun g1 hg1 => by
        have := hUc e01 overlapIso_one_tmul 1 1 (by
          letI := e01.f.toAlgebra
          show Algebra.norm _ ((1 : (LocalCorrespondence.lf u1).Kˣ) : (LocalCorrespondence.lf u1).K) = _
          simp) g1 hg1
        simpa using this
      have : CharZero (LocalCorrespondence.lf u1).K := charZero_of_injective_algebraMap (algebraMap D.K (LocalCorrespondence.lf u1).K).injective
      obtain ⟨gp, hgp⟩ := (hA.1 (LocalCorrespondence.lf u1)).1 (Units.mk0 (B.p : (LocalCorrespondence.lf u1).K) (Nat.cast_ne_zero.2 B.fp.out.ne_zero))
      have hcv : ChV a (U (lastIndex₂ D)) (Units.mk0 (B.p : (LocalCorrespondence.lf u1).K) (Nat.cast_ne_zero.2 B.fp.out.ne_zero))
          ((U (lastIndex₂ D)).ρ gp 0 0) := fun g1 hg1 => by
        have h := h1u (gp⁻¹ * g1) (by rw [map_mul, map_inv, hg1, hgp, inv_mul_cancel])
        have h2 := character_entry_mul (U (lastIndex₂ D)) gp (gp⁻¹ * g1)
        rwa [mul_inv_cancel_left, h, mul_one] at h2
      have hnorm := hUp _ _ rfl hcv
      have hag : a (LocalCorrespondence.lf u1) g0 = a (LocalCorrespondence.lf u1) (gp ^ d) := by
        rw [map_pow, hgp]
        refine Units.ext ?_
        rw [artin_eq_nm_of_im hC hA e hg0, hg, hxp, extensionNorm_congr (extension_eq_on_completion hK he he1), hnp]
        simp
      have hz' : z = ((U (lastIndex₂ D)).ρ gp 0 0) ^ d := by
        rw [← hz g hg, hrel _ g g0 hg0]
        have h := h1u ((gp ^ d)⁻¹ * g0) (by rw [map_mul, map_inv, hag, inv_mul_cancel])
        have h2 := character_entry_mul (U (lastIndex₂ D)) (gp ^ d) ((gp ^ d)⁻¹ * g0)
        rw [mul_inv_cancel_left, h, mul_one] at h2
        rw [h2]
        clear h h2 hag hz hnorm hnp hsum
        induction d with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, character_entry_mul, ih]
      rw [hz', map_pow, norm_pow, hnorm, ← zpow_natCast, ← zpow_mul, mul_comm, ← hsum fun ι => (lamOf χ).a (rs D.hFK ι) (lastIndex₂ D)]
      rfl

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
