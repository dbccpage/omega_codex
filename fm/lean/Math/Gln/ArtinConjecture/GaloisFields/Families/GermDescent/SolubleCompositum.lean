import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.BaseChangeFamily

set_option autoImplicit false

open ArtinGalois.Fam

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem comm_root {p : ℕ} (hp : 0 < p) (y : DworkFamily.St.Qb) (hy : y ^ p = 1) (σ τ : DworkFamily.St.AbsGaloisRat) : σ (τ y) = τ (σ y) := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, hy⟩
  have hn : 0 < orderOf y := hfin.orderOf_pos
  have hζ : IsPrimitiveRoot y (orderOf y) := IsPrimitiveRoot.orderOf y
  have : NeZero (orderOf y) := ⟨hn.ne'⟩
  have hpow : ∀ g : DworkFamily.St.AbsGaloisRat, ∃ i, y ^ i = g y := fun g => by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g y) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hpow σ
  obtain ⟨j, hj⟩ := hpow τ
  rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]

theorem comm_fix {p : ℕ} (hp : 0 < p) (a b : DworkFamily.St.AbsGaloisRat) (z : DworkFamily.St.Qb) (hz : z ^ p = 1) :
    (a * b * a⁻¹ * b⁻¹) z = z := by
  have e : a * b * a⁻¹ * b⁻¹ = (a * b) * (b * a)⁻¹ := by group
  set y := (a * b)⁻¹ z with hydef
  have hy : y ^ p = 1 := by rw [hydef, ← map_pow, hz, map_one]
  have hz' : (a * b) y = z := by rw [hydef, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h1 : (b * a) y = z := by
    rw [AlgEquiv.mul_apply, comm_root hp y hy b a, ← AlgEquiv.mul_apply, hz']
  have h2 : (b * a)⁻¹ z = y := by rw [← h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [e, AlgEquiv.mul_apply, h2, hz']

theorem comm_mem_cyc {p : ℕ} (hp : 0 < p) (a b : DworkFamily.St.AbsGaloisRat) : a * b * a⁻¹ * b⁻¹ ∈ DworkFamily.St.Gal (DworkFamily.St.cyc p) := by
  have hle : DworkFamily.St.cyc p ≤ IntermediateField.fixedField (Subgroup.zpowers (a * b * a⁻¹ * b⁻¹)) := by
    refine IntermediateField.adjoin_le_iff.2 fun z (hz : z ^ p = 1) => ?_
    change z ∈ IntermediateField.fixedField _
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      dsimp only at ih ⊢
      rw [zpow_add_one, AlgEquiv.mul_apply, comm_fix hp a b z hz, ih]
    | pred k ih =>
      dsimp only at ih ⊢
      have hc : (a * b * a⁻¹ * b⁻¹)⁻¹ z = z := by
        conv_lhs => rw [← comm_fix hp a b z hz]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [zpow_sub_one, AlgEquiv.mul_apply, hc, ih]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) _ (Subgroup.mem_zpowers _)

theorem kF_le_sup₂ (U : ArtinGalois.JG.At) (K0 : DworkFamily.St.Fld) : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F := by
  unfold Datum.kF
  rw [U.hGr, U.Δ.base.2.2.2.2]
  refine sup_le ?_ le_sup_right
  have hE : U.Δ.d2.E ≤ U.Δ.d2.k := by
    unfold ArtinGalois.Data.I2.k
    exact le_sup_left.trans le_sup_left
  exact hE.trans (le_sup_right.trans le_sup_left)

theorem le_K (U : ArtinGalois.JG.At) (K0 : DworkFamily.St.Fld) (hL : K0 ≤ U.Δ.d1.L) : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K := by
  rw [U.hK]
  show _ ≤ U.Δ.d1.L ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ DworkFamily.St.cyc U.B.p
  exact sup_le (sup_le (hL.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    (le_sup_right.trans (le_sup_left.trans le_sup_left))) (le_sup_right.trans le_sup_left)

theorem sol_K1 (U : ArtinGalois.JG.At) (K0 : DworkFamily.St.Fld) (hS : ArtinGalois.BEnd.Sol K0 U.Δ.d1.L) :
    Sol (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) U.Gr.D.K := by
  obtain ⟨-, m, hm⟩ := hS
  refine ⟨m + 1, ?_⟩
  rw [U.hK]
  rintro x ⟨y, hy, rfl⟩
  have hy1 := y.2
  change (y : DworkFamily.St.AbsGaloisRat) ∈ IntermediateField.fixingSubgroup (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) at hy1
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup] at hy1
  change (y : DworkFamily.St.AbsGaloisRat) ∈ IntermediateField.fixingSubgroup (U.Δ.d1.L ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ DworkFamily.St.cyc U.B.p)
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup]
  refine ⟨⟨⟨?_, hy1.1.2⟩, hy1.2⟩, ?_⟩
  · let ι : ↥(DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) →* ↥(DworkFamily.St.Gal K0) :=
      Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone (le_sup_left.trans le_sup_left))
    have h1 : y ∈ derivedSeries _ m := derivedSeries_antitone _ (Nat.le_succ m) hy
    have h2 : ι y ∈ derivedSeries _ m := map_derivedSeries_le_derivedSeries ι m ⟨y, h1, rfl⟩
    exact hm ⟨ι y, h2, rfl⟩
  · have hp : 0 < U.B.p := U.B.fp.out.pos
    rw [derivedSeries_succ] at hy
    have hle : ⁅derivedSeries (↥(DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F))) m,
        derivedSeries (↥(DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F))) m⁆ ≤
        (DworkFamily.St.Gal (DworkFamily.St.cyc U.B.p)).comap (DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)).subtype := by
      rw [Subgroup.commutator_le]
      intro g1 _ g2 _
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, commutatorElement_def]
      exact comm_mem_cyc hp _ _
    exact hle hy

end ArtinGaloisProofs.ReflectedHeckePolynomial
