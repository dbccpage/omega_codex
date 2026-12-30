import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InfiniteOrderQuotients

set_option autoImplicit false
open ArtinGalois.Fam Polynomial Filter Topology
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep)
noncomputable section
namespace ArtinGaloisProofs.F8E_8a
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def al (g : AbsGaloisRat) (a : Fin B.p) : Ql B.p := ev A η ((A.t a)⁻¹ * g * A.t a)

theorem ind_val {K1 : Fld} (hK : D.kF ≤ K1) {g : AbsGaloisRat} (hg : g ∈ G0 A K1) :
    (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val = Matrix.diagonal (al A η g) := by
  classical
  have e : ∀ a b, (if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then
      (A.psiEta η ((A.t a)⁻¹ * g * A.t b)).val 0 0 else 0) = Matrix.diagonal (al A η g) a b := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [if_pos ((G0_entry A hK hg a a).2 rfl), Matrix.diagonal_apply_eq]
      rfl
    · rw [if_neg (fun h => hab ((G0_entry A hK hg a b).1 h)), Matrix.diagonal_apply_ne _ hab]
  have u : IsUnit (Matrix.diagonal (al A η g)) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => (ev_ne A η _).isUnit)
  have key : ∀ M : Matrix (Fin B.p) (Fin B.p) (Ql B.p), M = Matrix.diagonal (al A η g) →
      (if h : IsUnit M then h.unit else 1 : GL (Fin B.p) (Ql B.p)).val = Matrix.diagonal (al A η g) := by
    rintro M rfl
    rw [dif_pos u]
    rfl
  unfold ArtinGalois.Data.IndRep
  refine key _ ?_
  ext a b
  exact e a b

theorem charpolyRev_diag {R : Type} [CommRing R] {n : ℕ} (d : Fin n → R) :
    (Matrix.diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun i _ => congrArg (1 - ·) (X_mul_C (d i))

theorem continuousOn_inducedEntry (hη : IsOfFinOrder η) {K1 : Fld} (hK : D.kF ≤ K1) (a : Fin B.p) :
    ContinuousOn (al A η · a) (G0 A K1 : Set AbsGaloisRat) :=
  (ev_cont A η hη).comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
    fun g hg => (G0_entry A hK hg a a).2 rfl

theorem exists_good (hη : IsOfFinOrder η) {K1 : Fld} [FiniteDimensional ℚ K1] (hK : D.kF ≤ K1) {σ : AbsGaloisRat}
    (hσ : σ ∈ Gal K1) (hc : A.cc σ = 1) (hω : A.ω σ = 1) :
    ∃ h ∈ G0 A K1, ProperSubsetEulerProduct (al A η (σ * h * σ⁻¹ * h⁻¹)) ≠ 0 := by
  classical
  let e := ev A η
  have he : ∀ u ∈ Gal (D.kF ⊔ A.M), ∀ v ∈ Gal (D.kF ⊔ A.M), e (u * v) = e u * e v :=
    fun u hu v hv => ev_mul A η hu hv
  let Φ : Finset (ZMod B.p) → (G0 A K1) →* Ql B.p := fun J =>
    { toFun := fun g => ∏ x ∈ J, cj A e (x - 1) g.1 / cj A e x g.1
      map_one' := Finset.prod_eq_one fun x _ => by
        simp [cj, div_self (show e 1 ≠ 0 from ev_ne A η 1)]
      map_mul' := fun g h => by
        simp only [Subgroup.coe_mul, conjugateCharacter_mul A he hK g.2 h.2, mul_div_mul_comm, Finset.prod_mul_distrib] }
  let S : Finset (Finset (ZMod B.p)) := Finset.univ.filter fun J => J.Nonempty ∧ J ≠ Finset.univ
  obtain ⟨h, hh⟩ : ∃ h : G0 A K1, ∀ J ∈ S, Φ J h ≠ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨J, hJ, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := S)
      (H := fun J => (Φ J).ker) (g := fun _ => 1) (Set.eq_univ_of_forall fun h => by
        obtain ⟨J, hJ, e1⟩ := hcon h
        exact Set.mem_biUnion hJ (by simpa [MonoidHom.mem_ker] using e1))
    rw [Finset.mem_filter] at hJ
    refine not_torsion A η hη hK hσ hc hω J hJ.2.1 hJ.2.2 _ (Nat.pos_of_ne_zero fi.index_ne_zero) fun g hg => ?_
    have := MonoidHom.mem_ker.1 (Subgroup.pow_index_mem (Φ J).ker (⟨g, hg⟩ : G0 A K1))
    rw [map_pow] at this
    generalize (Φ J).ker.index = N at this ⊢
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, Finset.prod_div_distrib, div_pow] at this
    exact eq_of_div_eq_one this
  refine ⟨h, h.2, Finset.prod_ne_zero_iff.2 fun J hJ => sub_ne_zero.2 fun h1 => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  refine hh (J.map (ix A).toEmbedding) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩) ?_
  · exact Finset.map_nonempty.2 (Finset.nonempty_iff_ne_empty.2 hJ.1)
  · intro h2
    rw [← Finset.map_univ_equiv (ix A)] at h2
    exact hJ.2 (Finset.map_injective _ h2)
  · rw [h1]
    change ∏ x ∈ J.map (ix A).toEmbedding, cj A e (x - 1) h.1 / cj A e x h.1 = _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hs := rot_mem A hK hσ hc hω h.2
    rw [Equiv.coe_toEmbedding, ← conjugateCharacter_conj_rotation A hK hσ hc hω he (fun u _ => ev_ne A η u) h.2]
    have := conjugateCharacter_mul A he hK (mul_mem hs (inv_mem h.2)) h.2 (ix A a)
    rw [inv_mul_cancel_right] at this
    rw [this, mul_div_assoc, div_self (show cj A e (ix A a) h.1 ≠ 0 from ev_ne A η _), mul_one, cj_ix_eq_conj]
    rfl

end ArtinGaloisProofs.F8E_8a
