import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.DualSideSum

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem linearForm_eq_zero_of_mem_RrA {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {x : B.HPlace ka K → K} (hx : x ∈ PadicSections.K.RrA K0) : om x = 0 :=
  (hW.2.2.2.2.2.1 K0).2 le_rfl x hx

theorem residueUnit_one₂ (V : B.HPlace ka K) : residueUnit₂ V (1 : K) = 1 := by
  apply resU_of_close
  have h := residue_resLift V (1 : PlaceResidueField ka K V)
  have h2 : IsLocalRing.residue V.1 (1 : V.1) = 1 := map_one _
  have := (residue_eq_iff_valuation_sub_lt_one₅ V (1 : V.1) ⟨_, resLift_mem V 1⟩).1 (h2.trans h.symm)
  simpa using this

theorem valuation_resLift_mul_sub_lt_one₂ (V : B.HPlace ka K) (z u : (PlaceResidueField ka K V)ˣ) :
    V.1.valuation (resLift V (z : PlaceResidueField ka K V) * resLift V (u : PlaceResidueField ka K V) -
      resLift V ((z * u : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V)) < 1 := by
  have hm : resLift V (z : PlaceResidueField ka K V) * resLift V (u : PlaceResidueField ka K V) ∈ V.1 :=
    V.1.mul_mem _ _ (resLift_mem V _) (resLift_mem V _)
  have h4 : IsLocalRing.residue V.1 ⟨_, hm⟩ = ((z * u : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V) := by
    rw [show (⟨_, hm⟩ : V.1) = ⟨_, resLift_mem V _⟩ * ⟨_, resLift_mem V _⟩ from rfl,
      map_mul, residue_resLift, residue_resLift, Units.val_mul]
  exact (residue_eq_iff_valuation_sub_lt_one₅ V ⟨_, hm⟩ ⟨_, resLift_mem V _⟩).1 (h4.trans (residue_resLift V _).symm)

theorem hecke_residueLiftIdele_one {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) : ch (residueLiftIdele (HeckeConductorPlaces M ch) 1) = 1 := by
  rw [← map_one ch]
  refine hecke_eq_of_congruent_on_conductor hch _ _ (uId_unit _ _) (fun v => by simp) fun v hv => ?_
  rw [uId_val, dif_pos hv]
  have h := close_resU v (x := 1) (by simp)
  rw [residueUnit_one₂] at h
  have : ((1 : Ide ka K) : B.HPlace ka K → Kˣ) v = 1 := rfl
  rw [this, Units.val_one, ← Valuation.map_neg, neg_sub]
  simpa using h

theorem hecke_residueLiftIdele_inv {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (z : ∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ) :
    ch (residueLiftIdele (HeckeConductorPlaces M ch) z⁻¹) = (ch (residueLiftIdele (HeckeConductorPlaces M ch) z))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← hecke_residueLiftIdele_mul hch, mul_inv_cancel, hecke_residueLiftIdele_one hch]

def heckeFourierTransform {R : Type} [CommRing R] (ψ : AddChar ka R) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ) (a : K) : R :=
  ∑ᶠ u : (∀ w : f, (PlaceResidueField ka K w.1)ˣ),
    (((ch (residueLiftIdele f u))⁻¹ : Rˣ) : R) * ψ (om (a • conductorRepartition pi K0 D f u))

theorem valuation_mul_unif_zpow_le_one_of_inL {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {E : B.HDiv ka K} {a : K} (ha : B.InL E a) (V : B.HPlace ka K) :
    V.1.valuation (a * (pi V : K) ^ (E V)) ≤ 1 := by
  have h1 := ha V _ (hpi V)
  have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
  rw [map_mul, map_zpow₀]
  calc V.1.valuation a * V.1.valuation (pi V : K) ^ (E V)
      ≤ V.1.valuation (pi V : K) ^ (-(E V)) * V.1.valuation (pi V : K) ^ (E V) :=
        mul_le_mul_left h1 _
    _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]

theorem smul_conductorRepartition_mul_sub_mem {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) {a : K} {V0 : B.HPlace ka K}
    (hV0 : V0 ∈ f) (hlt : V0.1.valuation (a * (pi V0 : K) ^ ((D + fD f) V0)) < 1)
    (z u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) (hz : ∀ w : f, w.1 ≠ V0 → z w = 1) :
    a • conductorRepartition pi K0 D f (z * u) - a • conductorRepartition pi K0 D f u ∈ PadicSections.K.RrA K0 := by
  intro V t ht
  rw [valuation_le_unif_zpow_iff ht (hpi V)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, conductorRepartition_apply]
  by_cases hV : V ∈ f
  · rw [dif_pos hV, dif_pos hV]
    by_cases hVV : V = V0
    · subst hVV
      have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
      have hp0 : (pi V : K) ≠ 0 := Units.ne_zero _
      have he : (D - K0) V = (D + fD f) V + (-(K0 V) - 1) := by
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          indicatorDivisor_apply, if_pos hV]; ring
      have hx : a * ((pi V : K) ^ ((D - K0) V) * resLift V (((z * u) ⟨V, hV⟩ : (PlaceResidueField ka K V)ˣ) :
          PlaceResidueField ka K V)) - a * ((pi V : K) ^ ((D - K0) V) * resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) =
          (a * (pi V : K) ^ ((D + fD f) V)) * ((pi V : K) ^ (-(K0 V) - 1) *
            (resLift V (((z * u) ⟨V, hV⟩ : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V) -
              resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V)))) := by
        rw [he, zpow_add₀ hp0]; ring
      have hlt' := (valuation_le_unif_iff_lt_one (hpi V) _).2 hlt
      rw [hx]
      generalize a * (pi V : K) ^ ((D + fD f) V) = y at hlt' ⊢
      rw [map_mul, map_mul, map_zpow₀]
      have hd1 : V.1.valuation (resLift V (((z * u) ⟨V, hV⟩ : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V) -
          resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (Valuation.map_add _ _ _).trans (max_le (valuation_resLift_unit₂ V _).le ?_)
        rw [Valuation.map_neg, valuation_resLift_unit₂]
      calc V.1.valuation y *
            (V.1.valuation (pi V : K) ^ (-(K0 V) - 1) * V.1.valuation
              (resLift V (((z * u) ⟨V, hV⟩ : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V) -
                resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))))
          ≤ V.1.valuation (pi V : K) * (V.1.valuation (pi V : K) ^ (-(K0 V) - 1) * 1) := by
            gcongr
        _ = V.1.valuation (pi V : K) ^ (-(K0 V)) := by
            rw [mul_one, ← zpow_one_add₀ hv0]; congr 1; ring
    · have : (z * u) ⟨V, hV⟩ = u ⟨V, hV⟩ := by
        rw [Pi.mul_apply, hz ⟨V, hV⟩ hVV, one_mul]
      rw [this, sub_self, map_zero]; exact zero_le
  · rw [dif_neg hV, dif_neg hV, mul_zero, sub_self, map_zero]; exact zero_le

theorem heckeFourierTransform_eq_zero {R : Type} [Field R]
    {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om)
    (ψ : AddChar ka R) {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (D : B.HDiv ka K) {a : K}
    (ha : B.InL (D + fD (HeckeConductorPlaces M ch)) a) {V0 : B.HPlace ka K} (hV0 : V0 ∈ HeckeConductorPlaces M ch)
    (hne : V0.1.valuation (a * (pi V0 : K) ^ ((D + fD (HeckeConductorPlaces M ch)) V0)) ≠ 1) :
    heckeFourierTransform ψ om pi K0 D (HeckeConductorPlaces M ch) ch a = 0 := by
  set f := HeckeConductorPlaces M ch with hf
  have hlt := lt_of_le_of_ne (valuation_mul_unif_zpow_le_one_of_inL hpi ha V0) hne
  have hV0' := hV0
  rw [hf, HeckeConductorPlaces, Finset.mem_filter] at hV0'
  obtain ⟨x, hxl, hx⟩ := hV0'.2
  have hxu : ∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1 := by
    intro v
    by_cases hv : v = V0
    · subst hv; exact hxl.2
    · rw [hxl.1 v hv]; simp
  set z := ideleResidues f x with hzdef
  have hz1 : ch (residueLiftIdele f z) ≠ 1 := by rw [hzdef, hf, ← hecke_unitIdele_eq_residueLiftIdele hch x hxu]; exact hx
  have hzw : ∀ w : f, w.1 ≠ V0 → z w = 1 := by
    intro w hw
    simp only [hzdef, ideleResidues, hxl.1 w.1 hw, Units.val_one]
    exact residueUnit_one₂ w.1
  have hterm : ∀ u, om (a • conductorRepartition pi K0 D f (z * u)) = om (a • conductorRepartition pi K0 D f u) := by
    intro u
    rw [← sub_eq_zero, ← map_sub]
    exact linearForm_eq_zero_of_mem_RrA hW (smul_conductorRepartition_mul_sub_mem hpi K0 D f hV0 hlt z u hzw)
  have hS : heckeFourierTransform ψ om pi K0 D f ch a = (((ch (residueLiftIdele f z))⁻¹ : Rˣ) : R) * heckeFourierTransform ψ om pi K0 D f ch a := by
    unfold heckeFourierTransform
    rw [mul_finsum]
    rw [← finsum_comp_equiv (Equiv.mulLeft z)]
    refine finsum_congr fun u => ?_
    simp only [Equiv.coe_mulLeft]
    rw [hterm u, hecke_residueLiftIdele_mul hch, mul_inv, Units.val_mul, mul_assoc]
  have h2 : ((((ch (residueLiftIdele f z))⁻¹ : Rˣ) : R) - 1) * heckeFourierTransform ψ om pi K0 D f ch a = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h => hz1 ?_
  have h3 : (((ch (residueLiftIdele f z))⁻¹ : Rˣ) : R) = 1 := sub_eq_zero.1 h
  have h4 : (ch (residueLiftIdele f z))⁻¹ = 1 := Units.ext h3
  exact inv_eq_one.1 h4

end FunctionFieldLFunctionRoots
end G
end PadicSections
