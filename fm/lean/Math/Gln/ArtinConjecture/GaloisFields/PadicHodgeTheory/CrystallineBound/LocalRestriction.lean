import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.IntegerRingIndex
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

def rL (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) : PadicHodge.Γ p → GL (Fin p) (PadicHodge.OE E) :=
  fun γ => Matrix.GeneralLinearGroup.map (eO E) (r₀ (PadicHodge.res j γ))

theorem toL_localRestriction_eq_pullback (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) :
    PadicHodge.toL (rL E j r₀) = DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀) := by
  funext γ; ext a b; rfl

def rT (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (b κ : ℕ) : PadicHodge.Γ p → GL (Fin p) (PadicHodge.OE E) :=
  BreuilKisin.tw (-((b * κ : ℕ) : ℤ)) (rL E j r₀)

theorem hom_of_isRepL_toL {E : PadicHodge.PadicCoeffField p} {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E)}
    (h : PadicHodge.IsRepL H (PadicHodge.toL ρ)) : BreuilKisin.Hom H ρ := fun a ha b hb => by
  have e := h.2.1 a ha b hb
  have e' : Matrix.GeneralLinearGroup.map (PadicHodge.OE E).val.toRingHom (ρ (a * b)) =
      Matrix.GeneralLinearGroup.map (PadicHodge.OE E).val.toRingHom (ρ a * ρ b) := by
    rw [map_mul]; exact e
  exact Units.ext (Matrix.map_injective Subtype.val_injective (congrArg Units.val e'))

theorem hodgeTate_weights_rT_bounds (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ) (hκ : 0 < κ)
    (cris : CrysAt F P (push (toPadicAlgClosure E) r₀))
    (ht : ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ))
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P) :
    PadicHodge.Crys K.fixingSubgroup (PadicHodge.toL (rT E j r₀ b κ)) ∧
      (∀ γ, PadicHodge.HasHT K.fixingSubgroup (PadicHodge.toL (rT E j r₀ b κ)) γ ((stepWeights b κ).map (· + ((b * κ : ℕ) : ℤ)))) ∧
      ∀ (γ : PadicHodge.Γ p) (i : ℤ), Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace K.fixingSubgroup (PadicHodge.toL (rT E j r₀ b κ)) γ i) ≠ 0 →
        0 ≤ i ∧ i ≤ ((2 * b * κ : ℕ) : ℤ) := by
  have c0 : PadicHodge.Crys K.fixingSubgroup (PadicHodge.toL (rL E j r₀)) := by rw [eK, toL_localRestriction_eq_pullback]; exact cris j hj
  have w0 : ∀ γ, PadicHodge.HasHT K.fixingSubgroup (PadicHodge.toL (rL E j r₀)) γ (stepWeights b κ) := fun γ => by
    rw [eK, toL_localRestriction_eq_pullback]; exact ht j hj γ
  set a : ℤ := ((b * κ : ℕ) : ℤ) with ha
  have tw := (PadicHodge.local_admissibility_laws p).twist p K.fixingSubgroup (PadicHodge.toL (rL E j r₀)) (PadicHodge.toL (rT E j r₀ b κ)) (-a)
    (fun g _ => BreuilKisin.PointClosedness.toL_tw_val _ _ g)
  have w1 : ∀ γ, PadicHodge.HasHT K.fixingSubgroup (PadicHodge.toL (rT E j r₀ b κ)) γ ((stepWeights b κ).map (· + a)) := fun γ i => by
    rw [tw.2.2.2 γ i, ← w0 γ (i + -a)]
    have := Multiset.count_map_eq_count' (· + a) (stepWeights b κ) (add_left_injective a) (i + -a)
    simp only [neg_add_cancel_right] at this
    exact this
  refine ⟨tw.1 c0, w1, fun γ i hi => ?_⟩
  rw [← w1 γ i, Ne, Multiset.count_eq_zero, not_not] at hi
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hi
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  have hx' : -(b : ℤ) ≤ x ∧ x ≤ b := Finset.mem_Icc.1 hx
  have hk : (0 : ℤ) < κ := by exact_mod_cast hκ
  push_cast [ha]
  constructor <;> nlinarith [hx'.1, hx'.2]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem setup (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ)
    (hAt : ArtinGalois.Loc.IsPadicPlace p F P) (fdE : FiniteDimensional ℚ_[p] E) (L : Large E F P) (hb : 2 * b + 1 = p) (hκ : 0 < κ)
    (cris : CrysAt F P (push (toPadicAlgClosure E) r₀))
    (ht : ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ))
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (fdK : FiniteDimensional ℚ_[p] K)
    (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P) :
    ∃ (Pm Q : Matrix (Fin p) (Fin p) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) (c : ℕ),
      BreuilKisin.Inv K.fixingSubgroup (rT E j r₀ b κ) Pm ∧ Pm * Q = PadicHodge.tB p (PadicHodge.OE E) ^ c • 1 ∧
      FiniteDimensional E (PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup (rT E j r₀ b κ) Pm) ∧
      Module.finrank E (PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup (rT E j r₀ b κ) Pm) ≤
        p ^ 2 + (Gal F).relIndex (Dec P) * (p * (p - 1) / 2) := by
  have : FiniteDimensional ℚ F := hAt.1
  have := fdE
  obtain ⟨c1, w1, wts⟩ := hodgeTate_weights_rT_bounds F E r₀ P b κ hκ cris ht j hj K eK
  set a : ℤ := ((b * κ : ℕ) : ℤ) with ha
  obtain ⟨Pm, Q, iP, PQ⟩ := ((BreuilKisin.int' p) E p (2 * b * κ) K.fixingSubgroup (rT E j r₀ b κ) fdE c1.1).2 ⟨c1, wts⟩
  have hom : BreuilKisin.Hom K.fixingSubgroup (rT E j r₀ b κ) := hom_of_isRepL_toL c1.1
  have htl : PadicHodge.IsHodgeTateLocal K.fixingSubgroup (PadicHodge.toL (rT E j r₀ b κ)) := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ c1)
  have hHn : ∀ (γ : PadicHodge.Γ p), ∀ u ∈ IntermediateField.fixingSubgroup E, γ⁻¹ * u * γ ∈ K.fixingSubgroup := fun γ u hu => by
    rw [eK]
    refine (PerfectRingCohomology.CrystallineLiftingDimension.mem_localSubgroup_iff₃ hj).2 fun x => ?_
    have hx : γ (j x) ∈ E := L ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) (LarsenPink.Ind.gal hj γ) x x.2
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ hx
    change γ⁻¹ (u (γ (j x))) = j x
    rw [this]
    exact γ.symm_apply_apply _
  have hidx : K.fixingSubgroup.index = (Gal F).relIndex (Dec P) := by rw [eK]; exact index_localSubgroup_eq_relIndex j F P hj
  have : K.fixingSubgroup.FiniteIndex := ⟨by rw [hidx]; exact relIndex_ne F P⟩
  let _ : Fintype (PadicHodge.Γ p ⧸ K.fixingSubgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  have key := PerfectRingCohomology.CrystallineLiftingDimension.crDim (F := E) (ρ := rT E j r₀ b κ) (P := Pm) (Q := Q) fdK hHn iP PQ htl hom
    (ι := PadicHodge.Γ p ⧸ K.fixingSubgroup) (fun q => q.out)
    (fun s => ⟨(s : PadicHodge.Γ p ⧸ K.fixingSubgroup), (QuotientGroup.mk s : PadicHodge.Γ p ⧸ K.fixingSubgroup).out⁻¹ * s, by
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K.fixingSubgroup s
      rw [hh, mul_inv_rev, inv_mul_cancel_right]
      exact K.fixingSubgroup.inv_mem h.2, by group⟩)
    (fun i i' g hg e => by
      rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' i', e]
      exact QuotientGroup.mk_mul_of_mem _ hg)
    (fun _ => (stepWeights b κ).map (· + a)) (fun q => w1 _)
  refine ⟨Pm, Q, 2 * b * κ, iP, PQ, key.1, ?_⟩
  rw [key.2]
  simp only [PerfectRingCohomology.CrystallineLiftingDimension.inv_shift, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have e1 : Fintype.card (PadicHodge.Γ p ⧸ K.fixingSubgroup) = (Gal F).relIndex (Dec P) := by
    rw [← hidx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have e2 := inv_stepWeight_mul_two b κ hκ
  rw [e1]
  have e3 : PerfectRingCohomology.inv (stepWeights b κ) = p * (p - 1) / 2 := by
    rw [← hb]
    have : (2 * b + 1) * (2 * b + 1 - 1) = PerfectRingCohomology.inv (stepWeights b κ) * 2 := by rw [e2]; simp
    omega
  rw [e3]

end ArtinGaloisProofs.CrystallineCocycleBound
