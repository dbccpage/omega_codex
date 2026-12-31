import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.Defs

open Complex Matrix Filter NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {k S V β : Type} [Field k] [CommRing S] [Fintype β] [Fintype V] (y : MvPolynomial V k →+* S) (U : Type) [Fintype U]

theorem polynomialExtension_rename_inl (p) : yA y U (MvPolynomial.rename Sum.inl p) = .C (y p) := by
  have e : (yA y U).comp (MvPolynomial.rename (R := k) (Sum.inl : V → V ⊕ U)).toRingHom =
      MvPolynomial.C.comp y := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [yA]
    · intro v; simp [yA]
  exact RingHom.congr_fun e p

theorem polynomialExtension_rename_inr (r : MvPolynomial U k) :
    yA y U (MvPolynomial.rename Sum.inr r) = MvPolynomial.map (y.comp MvPolynomial.C) r := by
  have e : (yA y U).comp (MvPolynomial.rename (R := k) (Sum.inr : U → V ⊕ U)).toRingHom =
      MvPolynomial.map (y.comp MvPolynomial.C) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [yA]
    · intro u; simp [yA]
  exact RingHom.congr_fun e r

theorem Tay.aux (h : Tay y) : Tay (yA y U) := by
  classical
  obtain ⟨J, h0, hC, hX⟩ := h
  let ι : MvPowerSeries V (MvPolynomial U S) →+* MvPowerSeries (V ⊕ U) (MvPolynomial U S) :=
    (MvPowerSeries.rename (R := MvPolynomial U S) (Sum.inl : V → V ⊕ U)).toRingHom
  let J' : MvPolynomial U S →+* MvPowerSeries (V ⊕ U) (MvPolynomial U S) :=
    MvPolynomial.eval₂Hom ((ι.comp (MvPowerSeries.map MvPolynomial.C)).comp J)
      (fun u => MvPowerSeries.C (MvPolynomial.X u) + MvPowerSeries.X (Sum.inr u))
  refine ⟨J', ?_, ?_, ?_⟩
  · intro f
    have e : RingHom.comp MvPowerSeries.constantCoeff J' = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [J', ι, MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, h0]
      · intro u; simp [J']
    exact RingHom.congr_fun e f
  · intro r
    simp [yA, J', ι, hC, MvPowerSeries.map_C]
  · rintro (v | u)
    · simp [yA, J', ι, hX, MvPowerSeries.map_C, MvPowerSeries.map_X]
    · simp [yA, J']

theorem Fre.aux {fr : β → S} (h : Fre y fr) : Fre (yA y U) fun i => .C (fr i) := by
  classical
  refine ⟨?_, ?_⟩
  · intro p hp
    let E : MvPolynomial (V ⊕ U) k ≃ₐ[k] MvPolynomial U (MvPolynomial V k) :=
      (MvPolynomial.renameEquiv k (Equiv.sumComm V U)).trans (MvPolynomial.sumAlgEquiv k U V)
    have hE : ∀ q, yA y U q = MvPolynomial.map y (E q) := by
      intro q
      have e : yA y U = (MvPolynomial.map y).comp (E : MvPolynomial (V ⊕ U) k →+* _) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [yA, E, MvPolynomial.sumAlgEquiv_C_inl]
        · rintro (v | u) <;> simp [yA, E, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
      exact RingHom.congr_fun e q
    have hc : ∀ n i, (E (p i)).coeff n = 0 := by
      intro n
      have h1 := h.1 (fun i => (E (p i)).coeff n) (by
        have h2 := congrArg (fun P : MvPolynomial U S => P.coeff n) hp
        have e : ∀ c, ((MvPolynomial.map y) (E (p c)) * MvPolynomial.C (fr c)).coeff n =
            y ((E (p c)).coeff n) * fr c := fun c => by
          rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
        simp only [hE, MvPolynomial.coeff_sum, e, MvPolynomial.coeff_zero] at h2
        exact h2)
      exact fun i => congrFun h1 i
    funext i
    rw [Pi.zero_apply]
    have h3 : E (p i) = 0 := MvPolynomial.ext _ _ fun n => by simp [hc n i]
    exact (map_eq_zero_iff E E.injective).1 h3
  · have key : ∀ f : MvPolynomial U S, ∃ q : MvPolynomial V k, q ≠ 0 ∧ ∃ p : β → MvPolynomial (V ⊕ U) k,
        MvPolynomial.C (y q) * f = ∑ i, yA y U (p i) * MvPolynomial.C (fr i) := by
      intro f
      refine MvPolynomial.induction_on' f ?_ ?_
      · intro n s
        obtain ⟨q, hq, p, hp⟩ := h.2 s
        refine ⟨q, hq, fun i => MvPolynomial.rename Sum.inl (p i) *
          MvPolynomial.rename Sum.inr (MvPolynomial.monomial n (1 : k)), ?_⟩
        simp only [map_mul, polynomialExtension_rename_inl, polynomialExtension_rename_inr, MvPolynomial.map_monomial, map_one]
        have e : ∀ i, MvPolynomial.C (y (p i)) * MvPolynomial.monomial n (1 : S) * MvPolynomial.C (fr i) =
            MvPolynomial.monomial n 1 * MvPolynomial.C (y (p i) * fr i) := by
          intro i; rw [map_mul]; ring
        simp_rw [e, ← Finset.mul_sum, ← map_sum, ← hp]
        rw [MvPolynomial.C_mul_monomial, mul_comm (MvPolynomial.monomial n (1 : S)), MvPolynomial.C_mul_monomial,
          mul_one]
      · rintro a b ⟨qa, hqa, pa, hpa⟩ ⟨qb, hqb, pb, hpb⟩
        refine ⟨qa * qb, mul_ne_zero hqa hqb, fun i => MvPolynomial.rename Sum.inl qb * pa i +
          MvPolynomial.rename Sum.inl qa * pb i, ?_⟩
        simp only [map_add, map_mul, polynomialExtension_rename_inl, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum, ← hpa, ← hpb]
        ring
    intro f
    obtain ⟨q, hq, p, hp⟩ := key f
    refine ⟨MvPolynomial.rename Sum.inl q, fun h0 => hq ?_, p, by rw [polynomialExtension_rename_inl]; exact hp⟩
    exact MvPolynomial.rename_injective _ Sum.inl_injective (by rw [h0, map_zero])

end MumfordTateTateForms.LU
