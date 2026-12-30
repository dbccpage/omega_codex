import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsDefs
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ChartAtPoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
set_option maxHeartbeats 800000

namespace ArtinGaloisProofs.GenericTraceLift
open ArtinGalois.Fam ArtinGaloisProofs.f7_74

theorem sum_cols {L : Type} [Field L] {m n : ℕ} (F : Matrix (Fin m) (Fin n) L) (w : Fin n → L) :
    ∑ k, w k • (F *ᵥ Pi.single k 1) = F *ᵥ w := by
  ext a
  simp only [Matrix.mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem sum_cols' {L : Type} [Field L] {m n p : ℕ} (F : Matrix (Fin m) (Fin n) L) (X : Matrix (Fin n) (Fin p) L)
    (j : Fin p) : ∑ k, X k j • (F *ᵥ Pi.single k 1) = F *ᵥ (X *ᵥ Pi.single j 1) := by
  rw [sum_cols, Matrix.mulVec_single_one]
  rfl

theorem heckeTensorActionAt_eq {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} (C : Cx D c H)
    (y : bT D c →+* L) {A : Type} [CommRing A] (σ : bS D c →+* A) (yb : A →+* L) {r : ℕ → ℕ}
    (hrk : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i) (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) (e : List (bT D c × A))
    (i : ℕ) : ArtinGalois.Fam.F8t_gen.heckeTensorActionAt C i y (e.map fun p => (p.1, yb p.2)) = Phi C y yb hrk (C.opE σ r e i) := by
  induction e with
  | nil =>
    simp only [ArtinGalois.Fam.F8t_gen.heckeTensorActionAt, Cx.opE, List.map_nil, List.sum_nil]
    exact (Phi_zero C y yb hrk).symm
  | cons p l ih =>
    rw [show C.opE σ r (p :: l) i = p.2 • matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (p.1.at n) i) + C.opE σ r l i from
        List.sum_cons, Phi_add, Phi_smul, phi_matS_eq_matY C y σ yb hrk hσ, ← ih]
    simp only [ArtinGalois.Fam.F8t_gen.heckeTensorActionAt, List.map_cons, List.sum_cons]

end ArtinGaloisProofs.GenericTraceLift

open ArtinGalois.Fam ArtinGaloisProofs.f7_74 ArtinGaloisProofs.GenericTraceLift in
theorem ArtinGalois.Fam.F8t_gen.p_Lift_holds : ArtinGalois.Fam.F8t_gen.P_Lift := by
  unfold ArtinGalois.Fam.F8t_gen.P_Lift
  intro B D c H C hC hF i hi A _ σ τ hτ R _ l U 𝔯 _ hU
  subst hi
  have hy0 : ((algebraMap A 𝔯.ResidueField).comp τ).comp (levelwiseAlgebraMap D c) = (algebraMap A 𝔯.ResidueField).comp σ := by
    rw [RingHom.comp_assoc, hτ]
  obtain ⟨A', _, _, _, ρ, hρ, r, I, hI, θ, e, hr, -, hθy, he1,
      ⟨rD, dD, f, g, -, hlow, -, hfd, hgd, -, hgf, hfg, hspan, hab⟩, hc⟩ :=
    hF B D c H C hC A σ 𝔯 ((algebraMap A 𝔯.ResidueField).comp τ) hy0 hU.1
  obtain ⟨hI0, -⟩ := hc hU
  have hact := fun t => (hab t).1
  have hb := (hab 0).2
  subst hI0
  refine ⟨A', inferInstance, inferInstance, inferInstance, ρ,
    (e.map fun p => p.2 * algebraMap A A' (τ p.1)).sum, rD D.β,
    g D.β * matrixFamilyImage ((algebraMap A A').comp l) (r D.β) (r D.β) U * f D.β, hρ, ?_, ?_⟩
  · have hsum : ∀ p : bT D c × A', ρ (p.2 * algebraMap A A' (τ p.1)) =
        Ideal.Quotient.lift ⊥ ρ (fun _ ha => RingHom.mem_ker.mp (hI ha)) (Ideal.Quotient.mk ⊥ p.2 * θ p.1) := by
      intro p
      rw [map_mul, map_mul, Ideal.Quotient.lift_mk, ← RingHom.comp_apply _ θ, hθy, ← RingHom.comp_apply ρ, hρ]
      rfl
    have h1 : ρ (e.map fun p => p.2 * algebraMap A A' (τ p.1)).sum = 1 := by
      rw [← map_one (Ideal.Quotient.lift ⊥ ρ (fun _ ha => RingHom.mem_ker.mp (hI ha))), ← he1, map_list_sum,
        map_list_sum, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun p _ => hsum p)
    rw [h1]
    exact one_ne_zero
  intro L _ Y hY hocc hch
  have hσ' : ((Y.comp (algebraMap A A')).comp τ).comp (levelwiseAlgebraMap D c) = Y.comp ((algebraMap A A').comp σ) := by
    rw [RingHom.comp_assoc, hτ]
    rfl
  have hgY : (e.map fun p => Y p.2 * ((Y.comp (algebraMap A A')).comp τ) p.1).sum =
      Y (e.map fun p => p.2 * algebraMap A A' (τ p.1)).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => by simp [map_mul])
  obtain ⟨hocc_iff, hsimp⟩ := hb L ((Y.comp (algebraMap A A')).comp τ) Y hσ' (by rw [hgY]; exact hY)
  have hfac := hocc_iff.1 hocc
  obtain ⟨-, hdim⟩ := hsimp hfac
  obtain ⟨ψ, hψ1, hψ2⟩ := hfac
  have hra := fun i => rank_at C ((Y.comp (algebraMap A A')).comp τ) ((algebraMap A A').comp σ) Y r hσ' hr i
  have hR : RanksAttained ((Y.comp (algebraMap A A')).comp τ) C := fun i => (hra i).1
  have hrk : ∀ i, rankAtPoint ((Y.comp (algebraMap A A')).comp τ) (fun n => C.rk n i) = r i := fun i => (hra i).2
  have hd0 : (dD D.β).map Y = 0 := by
    ext a b
    have hm : dD D.β a b ∈ (⊥ : Ideal A') := hspan ▸ Ideal.subset_span ⟨a, b, rfl⟩
    rw [Ideal.mem_bot] at hm
    simp [hm]
  have hact' : ∀ t : bT D c, (g D.β * matrixFamilyInAlgebra ((algebraMap A A').comp σ) (r D.β) (r D.β)
      (fun n => C.opT n (t.at n) D.β) * f D.β).map Y =
      ((Y.comp (algebraMap A A')).comp τ) t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L) := by
    intro t
    ext a b
    have h := congrArg ψ (congrArg (fun X => X a b) (hact t))
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [← RingHom.comp_apply ψ (Ideal.Quotient.mk ⊥), hψ1, map_mul, ← RingHom.comp_apply ψ θ, hψ2] at h
    rw [h]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  obtain ⟨GF, GB, FZ, FGE, hEF, TF⟩ := chart_facts C ((Y.comp (algebraMap A A')).comp τ) ((algebraMap A A').comp σ) Y
    hrk dD f g e hσ' hR hlow (hfd D.β) hgd hgf hfg hd0 hact'
  set F := ((f D.β).map Y).submatrix (finCongr (hrk D.β)) id with hF
  set G := ((g D.β).map Y).submatrix id (finCongr (hrk D.β)) with hG
  refine ⟨hdim, fun k => F *ᵥ Pi.single k 1, fun k => ⟨FZ _, fun t => ⟨1, ?_⟩⟩, fun w hw => ?_, fun j => ?_⟩
  · rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec]
    exact TF t _
  · rw [sum_cols] at hw
    have h := GB _ hw
    rwa [mulVec_mulVec, GF, one_mulVec] at h
  · refine ⟨e.map fun p => (p.1, Y p.2), ?_, ?_⟩
    · rw [List.map_map]
      rw [← hgY] at hY
      exact hY
    rw [heckeTensorActionAt_eq C _ ((algebraMap A A').comp σ) Y hrk hσ' e]
    have hM : matrixFamilyImage (((Y.comp (algebraMap A A')).comp l)) (rankAtPoint ((Y.comp (algebraMap A A')).comp τ) fun n => C.rk n D.β)
        (rankAtPoint ((Y.comp (algebraMap A A')).comp τ) fun n => C.rk n D.β) U =
        ((matrixFamilyImage ((algebraMap A A').comp l) (r D.β) (r D.β) U).map Y).submatrix (finCongr (hrk D.β))
          (finCongr (hrk D.β)) := by
      ext a b
      rfl
    have ha : G * matrixFamilyImage (((Y.comp (algebraMap A A')).comp l)) (rankAtPoint ((Y.comp (algebraMap A A')).comp τ) fun n => C.rk n D.β)
        (rankAtPoint ((Y.comp (algebraMap A A')).comp τ) fun n => C.rk n D.β) U * F =
        (g D.β * matrixFamilyImage ((algebraMap A A').comp l) (r D.β) (r D.β) U * f D.β).map Y := by
      rw [hM, hF, hG]
      simp only [Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rw [← ha]
    beta_reduce
    rw [sum_cols', ← mulVec_mulVec, ← mulVec_mulVec]
    have hz := hch _ (FZ (Pi.single j 1))
    have h3 := (FGE _ hz).symm.trans (hEF _).symm
    rw [mulVec_sub]
    exact h3
