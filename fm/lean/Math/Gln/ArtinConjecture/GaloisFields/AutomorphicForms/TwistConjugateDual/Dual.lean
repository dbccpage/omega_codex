import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.DualParameters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (IsContragredientForm IsAlmostSphericalCuspForm Lies HasEmbeddingParameter)

variable {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ}

theorem exists_dual_cuspForm (h : IsAlmostSphericalCuspForm φ) : ∃ φ', IsAlmostSphericalCuspForm φ' ∧ IsContragredientForm φ φ' := ⟨mv th 1 φ, good_dualForm.cu h, good_dualForm.sat φ⟩

theorem map_neg_rev_eq_map_neg (a : Fin n → ℤ × ℂ) : (Finset.univ.val.map fun i : Fin n => ((-(a i.rev).1, -(a i.rev).2) : ℤ × ℂ)) =
    (Finset.univ.val.map a).map fun x => (-x.1, -x.2) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Finset.map_univ_equiv (Fin.revPerm : Equiv.Perm (Fin n)), Finset.map_val, Multiset.map_map]
  rfl

theorem parC_neg_of_dual (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsContragredientForm φ φ') (w : InfinitePlace K) (hw : w.IsComplex)
    (Q : Multiset (ℤ × ℂ)) (hQ : ArtinGalois.Aut.HasComplexLocalParameter w hw φ Q) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ' (Q.map fun x => (-x.1, -x.2)) := by
  obtain ⟨a, ha, rfl, hm⟩ := hQ
  rw [← map_neg_rev_eq_map_neg]
  refine good_dualForm.complexParameter_transfer h.2 t h'.1.ne (θ := th) (d := dX) (fun x => th_jInf w _ x) (fun _ => rfl) (infinite_transfer_invTranspose a)
    (fun g hg => ?_) (fun i k hik => by simpa using ha (Fin.rev_le_rev.2 hik)) hm
  have := (infinite_transfer_invTranspose fun i => (-(a i.rev).1, -(a i.rev).2)).principalSeriesCompMemSpan
  simp only [Fin.rev_rev, neg_neg] at this
  have e : Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) ≤
      (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (-(a i.rev).1) (-(a i.rev).2))).comap (LinearMap.funLeft ℂ ℂ th) :=
    Submodule.span_le.2 this
  exact e hg

theorem parE_neg_of_dual (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsContragredientForm φ φ') (e : K →+* ℂ) (P : Multiset (ℤ × ℂ)) (hP : HasEmbeddingParameter e φ P) :
    HasEmbeddingParameter e φ' (P.map fun x => (-x.1, -x.2)) := fun w hw =>
  ⟨fun he => parC_neg_of_dual h h' t w hw _ ((hP w hw).1 he), fun he => by
    have := parC_neg_of_dual h h' t w hw _ ((hP w hw).2 he)
    rw [Multiset.map_map] at this ⊢
    exact this⟩

def dualIrr {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (lf w) n) : LocalCorrespondence.Irr (lf w) n where
  V := σ.V
  π := σ.π.comp th
  smooth a := (σ.smooth a).preimage SymplecticTransfer.starGL_cont
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by simpa [th_th] using S.apply_mem_toSubmodule (th g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (th g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

theorem dual_iso {x : LocalCorrespondence.LF} {V A B : LocalCorrespondence.WD x n} (hV : A.Iso V) (h : A.IsDual B) : V.IsDual B := by
  obtain ⟨X, hX1, hX2⟩ := hV
  obtain ⟨C, hC1, hC2⟩ := h
  have hN : V.N = X.val * A.N * (X⁻¹).val := (Units.eq_mul_inv_iff_mul_eq X).2 hX1
  have hρ : ∀ u, V.ρ u = X.val * A.ρ u * (X⁻¹).val := fun u => (Units.eq_mul_inv_iff_mul_eq X).2 (hX2 u)
  let Xt : GL (Fin n) ℂ := ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  refine ⟨Xt * C, ?_, fun u => ?_⟩
  · show V.Nᵀ * ((X⁻¹).valᵀ * C.val) = -((X⁻¹).valᵀ * C.val * B.N)
    rw [hN, transpose_mul, transpose_mul, mul_assoc (X⁻¹).valᵀ C.val, ← mul_neg, ← hC1]
    simp only [mul_assoc]
    rw [← mul_assoc X.valᵀ, ← transpose_mul, Units.inv_mul, transpose_one, one_mul]
  · show (V.ρ u)ᵀ * ((X⁻¹).valᵀ * C.val) * B.ρ u = (X⁻¹).valᵀ * C.val
    conv_rhs => rw [← hC2 u]
    rw [hρ, transpose_mul, transpose_mul]
    simp only [mul_assoc]
    rw [← mul_assoc X.valᵀ, ← transpose_mul, Units.inv_mul, transpose_one, one_mul]

theorem exists_finiteParameter_isDual (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsContragredientForm φ φ') {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) n) (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) :
    ∃ V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' ∧ LocalCorrespondence.WD.IsDual V V' := by
  obtain ⟨σ, hσ, hi⟩ := hV
  obtain ⟨P, hm, ho⟩ := ex_lies w
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, w, P, hm, ho⟩
  have hd : σ.IsDual (dualIrr σ) := (LocalCorrespondence.generic_induced_data_holds.dual _ _ _ _).2
    ((LocalLanglandsCorrespondence.recs.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).gk pt n σ.rp (dualIrr σ).rp (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)
  refine ⟨r (lf w) n (dualIrr σ), ⟨dualIrr σ, good_dualForm.loc h.2 t h'.1.ne th (fun g => th_jFin g)
    (LinearEquiv.refl ℂ σ.V) (fun g y => ?_) hσ, ⟨1, by simp, fun u => by simp⟩⟩,
    dual_iso hi (hr.2.2.dual _ _ _ _ hd)⟩
  show σ.π (th g) y = _
  simp
  rfl

end ArtinGaloisProofs.F8B_tw
