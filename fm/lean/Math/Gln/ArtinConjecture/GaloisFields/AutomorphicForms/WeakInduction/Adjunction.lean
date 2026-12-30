import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.PairingOfLists
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section conc
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem twisted_induction_map_properties (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {η : RamanujanSelberg.Form K} (hη : ArtinGalois.InducedDatumApproximation.FinChar η) :
    IsBoundedDataMap (fun x : Dat K => ind k (cuspFormDatum η * x)) (Module.finrank k K) where
  add x y := by simp only [mul_add, ind_add]
  smul c x := by simp only [mul_smul_comm, ind_smul]
  fin x hx := ind_fin' hIP (tw hx (char_bdd' hR1 hη)).1
  nq x hx := by
    have h1 := tw hx (char_bdd' hR1 hη)
    have h2 := normSq_ind_le (k := k) hIP h1.1
    have h3 : nq (cuspFormDatum η * x) ≤ nq x := by
      have := h1.2.1; rw [norm_dataInner_self h1.1, norm_dataInner_self hx] at this; simpa using this
    have hd : (0 : ℝ) ≤ Module.finrank k K := Nat.cast_nonneg _
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hd)

theorem star_char_bdd (hR1 : ArtinGalois.EL.R1) {η : RamanujanSelberg.Form K} (hη : ArtinGalois.InducedDatumApproximation.FinChar η) : Bdd 1 (star (cuspFormDatum η)) :=
  (char_bdd' hR1 hη).star

theorem rel (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {η : RamanujanSelberg.Form K} (hη : ArtinGalois.InducedDatumApproximation.FinChar η)
    (hη2 : EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1) {π : RamanujanSelberg.Form k} (hπ : Sph π.φ) {y : Dat K} (hy : HasFiniteNorm y) (hyb : HasExponentBound y) :
    ip (ind k (cuspFormDatum η * y)) (cuspFormDatum π) = ip y (gen η π) := by
  have hπf := finiteNorm_formDatum hO hπ
  have hr := res_fin' (K := K) hIP hπf
  rw [adj' hIP hπf (tw hy (char_bdd' hR1 hη)).1, inner_mul_left_eq_inner_star_mul]
  unfold gen
  have hb := (tw hr (star_char_bdd hR1 hη)).1
  have hbd : HasExponentBound (res K (cuspFormDatum π)) := HasExponentBound.res (hasExponentBound_formDatum hL hπ)
  exact (dataInner_eq_of_ae_of_ae hyb hyb (HasExponentBound.mul_bdd (by norm_num) (star_char_bdd hR1 hη) hbd)
    (HasExponentBound.mul_bdd (by norm_num) (char_bdd' hR1 hη) hbd) (ae_refl _) (ae_mul (real_AE hη2) (ae_refl _)) hy hb).symm ▸ rfl

theorem normSq_gen_le_finrank (hO : Orth) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {η : RamanujanSelberg.Form K} (hη : ArtinGalois.InducedDatumApproximation.FinChar η) {π : RamanujanSelberg.Form k}
    (hπ : Sph π.φ) : nq (gen η π) ≤ Module.finrank k K := by
  have hπf := finiteNorm_formDatum hO hπ
  have hr := res_fin' (K := K) hIP hπf
  have h1 := tw hr (char_bdd' hR1 hη)
  have h3 : nq (gen η π) ≤ nq (res K (cuspFormDatum π)) := by
    have := h1.2.1; rw [norm_dataInner_self h1.1, norm_dataInner_self hr] at this; unfold gen; simpa using this
  have h4 := normSq_res_le (K := K) hIP hπf
  have h5 : nq (cuspFormDatum π) = 1 := by
    unfold nq; rw [ip_datF_eq_ite_near_of_orth hO hπ hπ, if_pos (show Near π π from ae_refl _)]; simp
  rw [h5, mul_one] at h4
  exact h3.trans h4

theorem inner_ind_mul_eq_inner_gen_res (hO : Orth) (hAdj : Adj) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {η : RamanujanSelberg.Form K} (hη : ArtinGalois.InducedDatumApproximation.FinChar η)
    {π : RamanujanSelberg.Form k} (hπ : Sph π.φ) {X : Dat k} (hX : HasFiniteNorm X) :
    ip (ind k (cuspFormDatum η) * cuspFormDatum π) X = ip (gen η π) (res K X) := by
  have hπf := finiteNorm_formDatum hO hπ
  have hsb := star_char_bdd hR1 hη
  have hb1 : HasFiniteNorm (star (cuspFormDatum η) * res K X) := (tw (res_fin' hIP hX) hsb).1
  rw [inner_mul_left_eq_inner_star_mul, ← ind_star]
  have e : AgreeAtPositivePowers (star (ind k (cuspFormDatum η)) * X) (ind k (star (cuspFormDatum η) * res K X)) := by
    rw [← ind_star]
    intro v m hm; exact ((proj hAdj _ _) v m hm).symm
  rw [← ind_star] at e
  rw [ip_congr_of_eqP (agreeAtPositivePowers_refl _) e, datumInner_conj_symm (ind_fin' hIP hb1) hπf, adj' hIP hπf hb1, inner_mul_left_eq_inner_star_mul, star_star]
  unfold gen
  rw [datumInner_conj_symm (tw (res_fin' hIP hπf) (char_bdd' hR1 hη)).1 (res_fin' hIP hX), star_star]

end conc
end ArtinGaloisProofs.e_core
