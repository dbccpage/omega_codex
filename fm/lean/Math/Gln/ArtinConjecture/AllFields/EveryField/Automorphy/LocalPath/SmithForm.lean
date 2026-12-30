import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPath.FixedSmithForm
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.ComponentMatrices
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.ExponentUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.SmithNormalForm
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PointSmithForm.LocalRing
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.IdempotentPermutation.GaloisAction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Units
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.RyserInterchange
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability ArtinAllFieldsProofs.SmithFormComponentLift
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace FixedSmithForm
open Polynomial
theorem tup_map_eval_map {R D : Type} [CommRing R] [CommRing D] {N : ℕ} (f f' : R →+* D) (β : D →+* D) (s : D) (hs : β s = s)
    (h : Fin (N + 1) → Matrix (Fin n) (Fin n) R[X]) (d : Fin N → R) (a : Fin N → ℕ)
    (hh : ∀ i a b k, β (f ((h i a b).coeff k)) = f' ((h i a b).coeff k)) (hd : ∀ i, β (f (d i)) = f' (d i)) :
    ((tup h fun i => PadicHodge.Dm n (C (d i)) (a i)).map (eval₂RingHom f s)).map β =
      (tup h fun i => PadicHodge.Dm n (C (d i)) (a i)).map (eval₂RingHom f' s) := by
  rw [Matrix.map_map, ← RingHom.coe_comp, Mv.sumCharTensor_map (eval₂RingHom f' s) _ _ _ (fun _ => rfl) fun _ => rfl]
  refine Mv.sumCharTensor_map _ _ _ _ (fun i => Matrix.ext fun a b => ?_) fun i => by simp [hd]
  simp [eval₂_eq_sum_range, hh, hs]

theorem eval_parts {R D I : Type} [CommRing R] [CommRing D] [Fintype I] (e : I → D) (f : R →+* D) (g : I → R →+* D)
    (hf : ∀ t, f t = ∑ i, e i * g i t) (s : D) (P : R[X]) : P.eval₂ f s = ∑ i, e i * P.eval₂ (g i) s := by
  simp only [eval₂_eq_sum_range, hf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]

def pr (σ : Sg E) : IntegersTensorAinf E →+* BdRPlus p := (G.piD σ).comp (toD E)

theorem componentProj_apply (σ : Sg E) (r : IntegersTensorAinf E) : pr σ r = G.piD σ (coeffAinfToBdRPlus p _ (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r)) := congrArg _ (toDeRham_eq r)

theorem pr_xi_associated_and_isUnit (X : DistinguishedElementData 𝒦 E) {σ : Sg E} {τ : SgK 𝒦 E} (h : Lies σ τ) :
    Associated (G.xiBdRPlus p) (pr σ (X.ξ τ)) ∧ ∀ τ', τ' ≠ τ → IsUnit (pr σ (X.ξ τ')) := by
  obtain ⟨z, hz⟩ : G.xiBdRPlus p ∣ pr σ (X.ξ τ) := xB_dvd_of_thD_eq_zero (X.ker σ τ _ h (isTheta_comp_toDeRham σ)).1
  have h1 := (X.prod.map (pr σ)).dvd
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), hz, mul_assoc,
    show pr σ ((1 : OE E) ⊗ₜ xi p) = G.xiBdRPlus p * 1 by rw [componentProj_apply, mul_one]; exact G.deRhamProj_xi σ,
    mul_dvd_mul_iff_left G.xB_ne_zero, ← isUnit_iff_dvd_one, IsUnit.mul_iff, IsUnit.prod_iff] at h1
  exact ⟨⟨h1.1.unit, hz.symm⟩, fun τ' e => h1.2 τ' (by simpa using e)⟩

theorem galois_componentProj_of_fixed (σ : Sg E) (g : Γ p) {r : IntegersTensorAinf E} (h : coeffTensorMap (OE E) (σA g) r = r) :
    σDp g (pr σ r) = pr ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) r := by
  rw [componentProj_apply, componentProj_apply, ← G.deRhamProj_galois, gD_rD_eq_rD_galois, show (mσ (OE E) g).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r) =
    algebraMap _ _ (coeffTensorMap (OE E) (σA g) r) from compMap_of _ _ _ _ r, h]

theorem exists_smith_form_map_pr {lam : Sg E → Fin n → ℕ} {M : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)}
    (h : Exact lam (AlgHom.id ℤ_[p] (OE E)) (M.map (algebraMap _ _))) (σ : Sg E) :
    ∃ H H' : GL (Fin n) (BdRPlus p), M.map (pr σ) = H.val * (Matrix.diagonal fun l => G.xiBdRPlus p ^ lam σ l) * H'.val := by
  obtain ⟨H, H', e⟩ := h
  rw [← show inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) by ext; rfl] at e
  have := congrArg (·.map (G.piD σ)) e
  simp only [Matrix.map_mul, component_weightMatrix_eq_diagonal] at this
  exact ⟨Matrix.GeneralLinearGroup.map (G.piD σ) H, Matrix.GeneralLinearGroup.map (G.piD σ) H',
    Eq.trans (Matrix.ext fun _ _ => componentProj_apply σ _) this⟩

theorem eq_sum_mul_componentProj {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (r : IntegersTensorAinf E) :
    (coeffAinfToBdRPlus p A).comp (toR o) r = ∑ σ, xD o (eS E σ) * (jD p A).comp (pr σ) r := by
  have : coeffAinfToBdRPlus p _ (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r) = ∑ σ, eS E σ * jD p _ (pr σ r) := G.deRhamProj_ext fun τ => by
    simp only [map_sum, map_mul, G.deRhamProj_embeddingIdempotent, G.deRhamProj_inclusion, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, componentProj_apply]
  rw [toR, RingHom.comp_apply, RingHom.comp_apply, ← xD_rD_eq_rD_mx, this]
  simp only [map_sum, map_mul, xD_jD_eq_jD, RingHom.comp_apply]

theorem ev_sum {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A) (P : (IntegersTensorAinf E)[X]) :
    coeffAinfToBdRPlus p A (Mv.evX o s P) = ∑ σ : Sg E, xD o (eS E σ) * eval₂RingHom ((jD p A).comp (pr (E := E) σ)) (coeffAinfToBdRPlus p A (aR p A s)) P :=
  (hom_eval₂ P (toR o) (coeffAinfToBdRPlus p A) (aR p A s)).trans
    (eval_parts (R := IntegersTensorAinf E) (fun σ : Sg E => xD o (eS E σ)) ((coeffAinfToBdRPlus p A).comp (toR o)) (fun σ => (jD p A).comp (pr σ)) (eq_sum_mul_componentProj o) _ P)
end FixedSmithForm

open FixedSmithForm in
set_option maxHeartbeats 800000 in
theorem smithFam (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E)
    (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h)
    (hP' : X.ExactPositionPoint st h') (t : Fin (N + 1) → Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (ht : ∀ i a b k, (t i a b).coeff k ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u)
    (t0 : ∀ i, (t i).map (Polynomial.evalRingHom 0) = (h i).val) (t1 : ∀ i, (t i).map (Polynomial.evalRingHom 1) = (h' i).val) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : PadicHodge.Dom E A) (Hs Hs' : GL (Fin n) (BdRPlusWithCoefficients p A)),
      ((tup t fun i => PadicHodge.Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX S.o S.s)).map (coeffAinfToBdRPlus p A) =
        Hs.val * Del (liftLam (lamOfK n st)) S.o * Hs'.val ∧ ∀ g ∈ B.M.fixingSubgroup, Hs'.val.map (gD A g) = Hs'.val := by
  have le : B.M.fixingSubgroup ≤ B.𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_le B.hM.le
  obtain ⟨_, act⟩ : ∃ _ : MulAction B.M.fixingSubgroup (Sg E), ∀ (g : B.M.fixingSubgroup) (σ : Sg E),
      g • σ = (g.1 : Qp p →ₐ[ℚ_[p]] Qp p).comp σ :=
    ⟨{ smul g σ := (g.1 : Qp p →ₐ[ℚ_[p]] Qp p).comp σ, one_smul _ := rfl, mul_smul _ _ _ := rfl }, fun _ _ => rfl⟩
  have mv : ∀ (g : B.M.fixingSubgroup) (σ : Sg E) {r : IntegersTensorAinf E}, r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u → σDp g.1 (FixedSmithForm.pr σ r) = FixedSmithForm.pr (g • σ) r := fun g σ r hr => by
    rw [act]; exact galois_componentProj_of_fixed σ g.1 (X.fixes_series_ring g.1 (le g.2) (by rw [hX]; exact B.hM.fix g.1 g.2) r hr)
  choose τ hτ using exists_lies (E := E) hE.split
  have hl : ∀ σ, liftLam (lamOfK n st) σ = lamOfK n st (τ σ) := fun σ => funext fun l => by
    have hx : ∃ τ : SgK B.𝒦 E, Lies σ τ := ⟨_, hτ σ⟩
    rw [liftLam, dif_pos hx, show hx.choose = τ σ from AlgHom.ext fun b => σ.injective ((hx.choose_spec b).trans (hτ σ b).symm)]
  choose F F0 F1 F2 using fun σ : Sg E => FixedSmithForm.family (R := IntegersTensorAinf E) (K := {g : B.M.fixingSubgroup // g • σ = σ}) smithF
    ((G.fD p).comp (algebraMap ℚ (Qp p))) (fun g => σDp g.1.1) (FixedSmithForm.pr σ) G.prime_xB.irreducible
    ⟨FixedSmithForm.pr σ (X.ξ (τ σ)), FixedSmithForm.mem_fix.2 fun g => by rw [mv _ _ (X.ξS _), g.2]⟩ (pr_xi_associated_and_isUnit X (hτ σ)).1
    (fun i => X.ξ (st i).1) (fun i => (st i).2) (fun i => (st i).1 = τ σ) t (liftLam (lamOfK n st) σ)
    (fun i => FixedSmithForm.mem_fix.2 fun g => by rw [mv _ _ (X.ξS _), g.2]) (fun i a b k => FixedSmithForm.mem_fix.2 fun g => by rw [mv _ _ (ht i a b k), g.2])
    (fun i => ⟨fun e => congrArg (fun x => FixedSmithForm.pr σ (X.ξ x)) e, (pr_xi_associated_and_isUnit X (hτ σ)).2 _⟩) (fun l => by rw [hl]; unfold lamOfK; congr) (by
      intro s hs W _ _ _ ι x hx nf M e
      obtain ⟨k, hk, ek⟩ : ∃ k, X.ExactPositionPoint st k ∧ ∀ i, (t i).map (Polynomial.evalRingHom s) = (k i).val := by
        rcases hs with rfl | rfl
        exacts [⟨h, hP, t0⟩, ⟨h', hP', t1⟩]
      rw [Mv.sumCharTensor_map (Polynomial.evalRingHom s) t _ _ ek fun i => Polynomial.eval_C] at e
      obtain ⟨H, H', e'⟩ := exists_smith_form_map_pr hk.2.2 σ
      obtain ⟨w, hw⟩ := (pr_xi_associated_and_isUnit X (hτ σ)).1
      refine smith_tau nf ι w (hx.trans hw.symm) M _ ?_ H H' (e.trans e')
      rw [hl]
      exact fun a b hab => Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ⟨hi.1, lt_of_le_of_lt (Fin.le_def.1 hab) hi.2⟩))
  obtain ⟨u0, u1, u2⟩ := Mv.prod_units F F0 F1 (jD p (OE E))
  obtain ⟨A, _, _, S, hU⟩ := unit_holds_of_period_rings ai (bdRPlusProperties_holds p) deRham_component_decomposition drs E _ inferInstance u0 u1
  have gs : ∀ g : Γ p, gD A g (coeffAinfToBdRPlus p A (aR p A S.s)) = coeffAinfToBdRPlus p A (aR p A S.s) := fun g => by rw [gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
  have mv' : ∀ (g : B.M.fixingSubgroup) (σ : Sg E) {r : IntegersTensorAinf E}, r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u →
      gD A g.1 ((jD p A).comp (FixedSmithForm.pr σ) r) = (jD p A).comp (FixedSmithForm.pr (g • σ)) r := fun g σ r hr => by
    rw [RingHom.comp_apply, RingHom.comp_apply, G.jσ, mv g σ hr]
  obtain ⟨H, H', e, fx⟩ := FixedSmithForm.glue (G := B.M.fixingSubgroup) ((deRham_component_decomposition.idem E).1.map (xD S.o)) (fun g => gD A g.1) (fun g h => PadicHodge.gD_mul_apply g.1 h.1)
    (fun g σ => by rw [Function.comp_apply, Function.comp_apply, ← xD_gD_comm, ArtinAllFieldsProofs.GaloisPermutesIdempotents.galois_smul_idempotent_eq_comp, act])
    (fun σ => (tup t fun i => PadicHodge.Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map
      (Polynomial.eval₂RingHom ((jD p A).comp (FixedSmithForm.pr σ)) (coeffAinfToBdRPlus p A (aR p A S.s))))
    (fun g σ => tup_map_eval_map (R := IntegersTensorAinf E) _ _ _ _ (gs _) t _ _ (fun i a b k => mv' g σ (ht i a b k)) fun i => mv' g σ (X.ξS _))
    (fun σ l => xiD p A ^ liftLam (lamOfK n st) σ l)
    (fun g σ l => by
      rw [act, ArtinAllFieldsProofs.GaloisPermutesIdempotents.liftLam_comp _ _ (le g.2), map_pow]
      exact (associated_gD_xiD (PadicHodge.coord A S.coef) (PadicHodge.max A S.coef) (PadicHodge.drs A S.coef) _).symm.pow_pow)
    (fun σ => by
      obtain ⟨Q, q1, q2⟩ := F2 σ _ (jD p A) _ (fun g => gD A g.1.1) (fun g => G.jσ _) (fun g => gs _) (u2 _ _ _ _ (xD_jD_eq_jD S.o) hU σ)
      rw [G.jD_xB_eq_xiD] at q1
      exact ⟨Q, q1, fun g hg => q2 ⟨g, hg⟩⟩)
    (((tup t fun i => PadicHodge.Dm n (Polynomial.C (X.ξ (st i).1)) (st i).2).map (Mv.evX S.o S.s)).map (coeffAinfToBdRPlus p A))
    (fun a b => by simp only [Matrix.map_apply, Function.comp_apply]; exact ev_sum S.o S.s _)
  exact ⟨A, inferInstance, inferInstance, S, H, H', e, fun g hg => fx ⟨g, hg⟩⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath
