import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.FixedFieldFiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.TrivialStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.GenusZeroCoordinate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.FixedFieldAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {Mf : Type} [Field Mf] [Algebra (RatFunc k) Mf]
  [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  {Γ : Type} [Group Γ] (am : Γ →* RingAut Mf) (K : Subgroup Γ) [K.Normal] [Finite (K.map am)]
  {m n' : ℕ} (b : Fin n' → Place k Mf) (cb : Fin n' → Fin (m + 3))

theorem exists_quotient_coordinate_algClosed (hsem : ∀ e : Γ, ∀ s : k, am e (algebraMap k Mf s) ∈ Set.range (algebraMap k Mf))
    (hK : ∀ e ∈ K, ∀ s : k, am e (algebraMap k Mf s) = algebraMap k Mf s)
    (hb : Function.Injective b) (hc : Function.Surjective cb)
    (hcl0 : ∀ (e : Γ) (i : Fin n'), ∃ j, cb j = cb i ∧ ∀ z, z ∈ (b i).1 ↔ am e z ∈ (b j).1)
    (hcl20 : ∀ i j, cb i = cb j → ∃ e ∈ K, ∀ z, z ∈ (b i).1 ↔ am e z ∈ (b j).1)
    (hg : 2 * gen k Mf + n' ≤ Nat.card (K.map am) * (m + 1) + 2) :
    ∃ (t : Mf) (a : Fin (m + 2) → k), Function.Injective a ∧ Transcendental k t ∧ FiniteDimensional k⟮t⟯ Mf ∧
      (∀ e, am e t = t) ∧ (∀ z, (∀ e ∈ K, am e z = z) → z ∈ k⟮t⟯) ∧
      (∀ (V : Place k Mf) (c : Fin (m + 2)),
        V.1.valuation (t - algebraMap k Mf (a c)) < 1 ↔ ∃ i, cb i = c.castSucc ∧ V = b i) ∧
      (∀ V : Place k Mf, t ∉ V.1 ↔ ∃ i, cb i = Fin.last (m + 2) ∧ V = b i) ∧
      (∀ V : Place k Mf, (∀ i, V ≠ b i) → ∀ e ∈ K, (∀ z, z ∈ V.1 ↔ am e z ∈ V.1) → am e = 1) ∧
      ∀ (e : Γ) (c : Fin (m + 2)) (s : k), am e (algebraMap k Mf (a c)) = algebraMap k Mf s → s = a c := by
  classical
  set H := K.map am
  have hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s := fun h hh s => by
    obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.1 hh; exact hK e he s
  set M0 := fixedIntermediateField₃ H hk
  haveI := finiteDimensional_fixedIntermediateField₂ hk
  haveI := isGalois_fixedIntermediateField hk
  obtain ⟨iR, iF, iT⟩ := qr_main (k := k) M0
  have hM : ∀ h ∈ H, ∀ z : M0, h (algebraMap M0 Mf z) = algebraMap M0 Mf z :=
    fun h hh z => (mem_fixedIntermediateField_iff₂ hk z).1 z.2 h hh
  have htr : ∀ V W : Place k Mf, placeUnder₂ M0 V = placeUnder₂ M0 W → ∃ h ∈ H, ∀ z, z ∈ V.1 ↔ h z ∈ W.1 := fun V W hVW => by
    obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := M0) V.1 W.1 (fun x => SetLike.ext_iff.1 (congrArg Subtype.val hVW) x)
    obtain ⟨h, hh, hhδ⟩ := exists_mem_eq_fixedIntermediateField_aut hk δ
    exact ⟨h, hh, fun z => (hδ z).trans (by rw [hhδ])⟩
  have hcl : ∀ h ∈ H, ∀ i, ∃ j, cb j = cb i ∧ ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1 := fun h hh i => by
    obtain ⟨e, -, rfl⟩ := Subgroup.mem_map.1 hh; exact hcl0 e i
  have hcl2 : ∀ i j, cb i = cb j → ∃ h ∈ H, ∀ z, z ∈ (b i).1 ↔ h z ∈ (b j).1 := fun i j hij => by
    obtain ⟨e, he, hz⟩ := hcl20 i j hij; exact ⟨am e, Subgroup.mem_map_of_mem am he, hz⟩
  have hN : Module.finrank M0 Mf = Nat.card H := finrank_fixedIntermediateField_eq_card hk
  have hg0 : gen k M0 = 0 := qc_g0 hM htr hb hc hcl hcl2 hN hg
  set P := placeUnderClass M0 b hc
  have hPi : Function.Injective P := quotient_cusp_place_injective hM htr hb hc hcl hcl2
  have hne : ∀ c c' : Fin (m + 3), c.val ≠ c'.val → P c ≠ P c' := fun c c' h e => h (congrArg Fin.val (hPi e))
  obtain ⟨t0, htQ, ht0, ht1⟩ := q0_t hg0 (Pi := P (Fin.last (m + 2))) (P0 := P 0) (P1 := P 1)
    (hne _ _ (by simp)) (hne _ _ (by simp)) (hne _ _ (by simp))
  have hn : ∀ e : Γ, ∀ z ∈ M0, am e z ∈ M0 := fun e z hz => (mem_fixedIntermediateField_iff₂ hk _).2 fun h hh => by
    obtain ⟨e', he', rfl⟩ := Subgroup.mem_map.1 hh
    have h1 : e⁻¹ * e' * e ∈ K := by simpa using (inferInstance : K.Normal).conj_mem e' he' e⁻¹
    have h2 : am e' * am e = am e * am (e⁻¹ * e' * e) := by rw [← map_mul, ← map_mul]; congr 1; group
    calc am e' (am e z) = (am e' * am e) z := rfl
      _ = (am e * am (e⁻¹ * e' * e)) z := by rw [h2]
      _ = am e (am (e⁻¹ * e' * e) z) := rfl
      _ = am e z := by rw [(mem_fixedIntermediateField_iff₂ hk z).1 hz _ (Subgroup.mem_map_of_mem am h1)]
  let ψ := qψ am M0 hn
  have hψs : ∀ e s, ψ e (algebraMap k M0 s) ∈ Set.range (algebraMap k M0) := fun e s => by
    obtain ⟨s', hs'⟩ := hsem e s
    exact ⟨s', Subtype.ext hs'⟩
  have hfixP : ∀ e c, placeComapRingEquiv₂ (ψ e) (hψs e) (P c) = P c := fun e c => by
    obtain ⟨i, rfl⟩ := hc c
    obtain ⟨j, hj, hz⟩ := hcl0 e⁻¹ i
    calc placeComapRingEquiv₂ (ψ e) (hψs e) (P (cb i)) = placeComapRingEquiv₂ (ψ e) (hψs e) (placeUnder₂ M0 (b i)) := by
          rw [place_restriction_cusp_eq_qP hM htr hc hcl hcl2 i]
      _ = placeUnder₂ M0 (b j) := place_ext_mem₂ fun z => by
          show am e (z : Mf) ∈ (b i).1 ↔ (z : Mf) ∈ (b j).1
          rw [hz, show am e⁻¹ (am e (z : Mf)) = z from by rw [map_inv]; exact (am e).symm_apply_apply _]
      _ = P (cb i) := by rw [place_restriction_cusp_eq_qP hM htr hc hcl hcl2 j, hj]
  have hfixPi : ∀ e V, placeComapRingEquiv₂ (ψ e) (hψs e) V = P (Fin.last (m + 2)) → V = P (Fin.last (m + 2)) :=
    fun e V h => placeComapRingEquiv_injective (ψ e) (hψs e) (h.trans (hfixP e _).symm)
  have hinv : ∀ e, ψ e t0 = t0 := fun e => by
    refine q0_uniq (hne _ _ (by simp)) htQ ht0 ht1 (fun V hV => ?_) ?_ ?_ ?_
    · rw [← ord_placeComapRingEquiv (ψ e) (hψs e)]; exact htQ.2 _ (fun h => hV (hfixPi e V h))
    · rw [← ord_placeComapRingEquiv (ψ e) (hψs e), hfixP, htQ.1]
    · rw [← placeComapRingEquiv_valuation_lt_one_iff (ψ e) (hψs e), hfixP]; exact ht0
    · rw [show ψ e t0 - 1 = ψ e (t0 - 1) by rw [map_sub, map_one], ← placeComapRingEquiv_valuation_lt_one_iff (ψ e) (hψs e), hfixP]; exact ht1
  have hval : ∀ c : Fin (m + 2), ∃ a : k, (P c.castSucc).1.valuation (t0 - algebraMap k M0 a) < 1 := fun c =>
    exists_value_thm _ ((mem_iff_ord _ t0).2 (htQ.2 _ (hne _ _ (by simp only [Fin.coe_castSucc, Fin.val_last]; omega))))
  choose a ha using hval
  have hzero : ∀ (c : Fin (m + 2)) (Q : Place k M0),
      Q.1.valuation (t0 - algebraMap k M0 (a c)) < 1 ↔ Q = P c.castSucc :=
    fun c Q => ⟨fun h => simplePole_zero_unique (simplePole_sub_const htQ (a c)) h (ha c), fun h => h ▸ ha c⟩
  have htt : Transcendental k (algebraMap M0 Mf t0) :=
    (transcendental_algebraMap_iff (algebraMap M0 Mf).injective).2 (simplePole_transcendental htQ)
  refine ⟨algebraMap M0 Mf t0, a, fun c c' h => ?_, htt, (poleDivisorDegree_holds k Mf _ htt).1,
    fun e => congrArg Subtype.val (hinv e), fun z hz => ?_, fun V c => ?_, fun V => ?_,
    fun V hV e he hz => qc_stab hM htr hb hc hcl hcl2 hN hg hk V hV (am e) (Subgroup.mem_map_of_mem am he) hz,
    fun e c s hs => ?_⟩
  · have := (hzero c' (P c.castSucc)).1 (h ▸ ha c)
    exact Fin.castSucc_injective _ (hPi this)
  · have hzM : z ∈ M0 := (mem_fixedIntermediateField_iff₂ hk z).2 fun h hh => by
      obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.1 hh; exact hz e he
    have h1 : (⟨z, hzM⟩ : M0) ∈ k⟮t0⟯ := by rw [simplePole_adjoin_eq_top htQ]; trivial
    have h2 : z ∈ (k⟮t0⟯).map M0.val := (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact h2
  · rw [show algebraMap M0 Mf t0 - algebraMap k Mf (a c) = algebraMap M0 Mf (t0 - algebraMap k M0 (a c)) by
      rw [map_sub, ← IsScalarTower.algebraMap_apply], valuation_lt_one_iff_place_restriction, hzero, place_restriction_eq_qP_iff hM htr hc hcl hcl2]
  · show ¬ (t0 ∈ (placeUnder₂ M0 V).1) ↔ _
    rw [← place_restriction_eq_qP_iff hM htr hc hcl hcl2, mem_iff_ord]
    constructor
    · intro h; by_contra hne'; exact h (htQ.2 _ hne')
    · intro h; rw [h, htQ.1]; omega
  · have h1 : (P c.castSucc).1.valuation (ψ e (t0 - algebraMap k M0 (a c))) < 1 := by
      rw [← placeComapRingEquiv_valuation_lt_one_iff (ψ e) (hψs e), hfixP]; exact ha c
    have h2 : ψ e (algebraMap k M0 (a c)) = algebraMap k M0 s := Subtype.ext hs
    rw [map_sub, hinv e, h2] at h1
    have h4 : (P c.castSucc).1.valuation (algebraMap k M0 (a c - s)) < 1 := by
      rw [show algebraMap k M0 (a c - s) = (t0 - algebraMap k M0 s) - (t0 - algebraMap k M0 (a c)) by
        rw [map_sub]; ring]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 (ha c))
    rcases (val_lt_one_iff _ _).1 h4 with h | h
    · rw [map_eq_zero_iff _ (algebraMap k M0).injective, sub_eq_zero] at h; exact h.symm
    · rw [ord_const] at h; omega

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
