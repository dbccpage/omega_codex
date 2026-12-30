import Gln.ArtinConjecture.GaloisFields.Families.ScalarAction.ScalarValue
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section

open ArtinGalois.Fam ArtinGaloisProofs.HomotopyTransferScalarAction in
theorem ArtinGalois.Fam.summandCharacterAndVanishing_holds : ArtinGalois.Fam.SummandCharacterAndVanishing := by
  unfold ArtinGalois.Fam.SummandCharacterAndVanishing
  intro B D c H C _ R _ σ r K _ ρ y e Ep rD dD f g hE hD hS hspan
  have h0 := below hE hD hS
  have hq := pi_d (D := D) (dD := dD) h0
  let i0 : Fin (rD D.β) := ⟨0, rank_pos hE hD hS⟩
  let th : bT D c → R ⧸ firstDifferentialIdeal dD D.β :=
    fun t => phi f g (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) D.β (C.tR σ r t) i0 i0
  have hth : ∀ t, phi f g (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) D.β (C.tR σ r t) = th t • 1 :=
    phi_scalar hE hD hq Ideal.Quotient.mk_surjective hspan i0
  have hP := hE.1
  have th1 : th 1 = 1 := by
    simp only [th]
    rw [phi_h hD hq (tR_one hP), phi_1 hD hq, Matrix.one_apply_eq]
  have thm : ∀ s t, th (s * t) = th s * th t := by
    intro s t
    refine (congrFun (congrFun ((phi_h hD hq (tR_mul hP s t)).trans
      (phi_m hD hq (tR_c hP s) (tR_c hP t) (hE.2.2.2.2.2.2.1 s))) i0) i0).trans ?_
    rw [hth s, hth t]
    simp [mul_comm]
  have tha : ∀ s t, th (s + t) = th s + th t := by
    intro s t
    exact congrFun (congrFun ((phi_h hD hq (tR_add hP s t)).trans (phi_a _ _)) i0) i0
  refine ⟨h0, RingHom.mk' ⟨⟨th, th1⟩, thm⟩ tha, RingHom.ext fun x => ?_, ?_, ?_, hth⟩
  · change th (levelwiseAlgebraMap D c x) = Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) (σ x)
    refine (congrFun (congrFun ((phi_h hD hq (tR_scal hP x)).trans
      ((phi_s (σ x) 1).trans (congrArg _ (phi_1 hD hq)))) i0) i0).trans ?_
    simp
  · intro t x hx
    change th t = Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) x at hx
    refine val_eq hE hD i0 t (ρ x) ?_
    have hI : ∀ a ∈ firstDifferentialIdeal dD D.β, ρ a = 0 := fun a ha =>
      (Ideal.span_le (I := RingHom.ker ρ)).2 (by rintro _ ⟨a, b, rfl⟩; exact hD.2.2.1 _ a b) ha
    ext a b
    have h1 := congrFun (congrFun (hth t) a) b
    rw [hx] at h1
    simp only [phi, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1 ⊢
    split_ifs at h1 ⊢
    · have := hI _ (Ideal.Quotient.eq.1 h1)
      rwa [map_sub, sub_eq_zero] at this
    · exact hI _ (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  · have key : ∀ l : List (bT D c × R), phi f g (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) D.β (C.opE σ r l) =
        (l.map fun p => Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) p.2 * th p.1).sum •
          (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) (R ⧸ firstDifferentialIdeal dD D.β)) := by
      intro l
      induction l with
      | nil => simp [phi, Cx.opE, Matrix.map_zero]
      | cons p l ih =>
        have e1 : C.opE σ r (p :: l) = fun i => p.2 • C.tR σ r p.1 i + C.opE σ r l i :=
          funext fun i => by simp [Cx.opE, Cx.tR]
        rw [e1, phi_a, phi_s, hth, ih, List.map_cons, List.sum_cons, add_smul, smul_smul]
    have := congrFun (congrFun ((key e).symm.trans ((phi_h hD hq hE.2.2.2.2.2.1).symm.trans (phi_eq_one_of_isMinimalModelOfSummand hD hq))) i0) i0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this
