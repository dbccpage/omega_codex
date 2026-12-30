import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.NearbySums
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.Finiteness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ModelPlaceValues
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]
theorem charZero (b : ConstantFieldWithResidueMap l Ω κ) : CharZero Ω := RingHom.charZero b.j
theorem algClosed (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed Ω := by
  have hmem : ∀ w : Ω, b.j w ∈ algebraicClosure ℚ_[l] ℂ_[l] :=
    fun w => mem_algebraicClosure_iff.2 ((b.ok.2.2.2 (b.j w)).1 ⟨w, rfl⟩)
  let φ : Ω →+* algebraicClosure ℚ_[l] ℂ_[l] := b.j.codRestrict _ hmem
  have hb : Function.Bijective φ := by
    refine ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨w, hw⟩ := (b.ok.2.2.2 z.1).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨w, Subtype.ext hw⟩
  have : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective φ hb).symm
theorem vlt {L : Type} [Field L] (V : ValuationSubring L) (z : L) : V.valuation z < 1 ↔ z = 0 ∨ (z ∈ V ∧ z⁻¹ ∉ V) := by
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr ⟨(V.valuation_le_one_iff z).1 h.le, fun hi => ?_⟩
    have h1 := (V.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h1
    have h0 : V.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    exact absurd ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1) (not_le.2 h)
  · rintro (hz | ⟨hz, hi⟩)
    · rw [hz, map_zero]; exact zero_lt_one
    · have h1 := (V.valuation_le_one_iff z).2 hz
      refine lt_of_le_of_ne h1 fun he => hi ?_
      have : V.valuation z⁻¹ = 1 := by rw [map_inv₀, he, inv_one]
      exact (V.valuation_le_one_iff _).1 this.le
theorem val_comap {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {R : HPlace K B} {Q : HPlace K A} (hQ : Q.1 = R.1.comap φ.toRingHom) {h : A} {c : K} :
    ArtinSchreierPicard.Val R (φ h) c ↔ ArtinSchreierPicard.Val Q h c := by
  show R.1.valuation _ < 1 ↔ Q.1.valuation _ < 1
  rw [vlt, vlt, hQ]
  have e : φ h - algebraMap K B c = φ (h - algebraMap K A c) := by rw [map_sub, AlgHom.commutes]
  rw [e]
  have hi : Function.Injective φ := φ.toRingHom.injective
  simp only [ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
  constructor
  · rintro (h0 | h1)
    · exact Or.inl (hi (by rw [h0, map_zero]))
    · exact Or.inr h1
  · rintro (h0 | h1)
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr h1
theorem comap_ne_top {K A B C : Type} [Field K] [Field A] [Field B] [Field C] [Algebra K A] [Algebra K B] [Algebra K C]
    (q : C →ₐ[K] A) (φ : A →ₐ[K] B) (ψ : C →ₐ[K] B) (hψ : φ.comp q = ψ) (R : HPlace K B) (Q : HPlace K C)
    (hQ : R.1.comap ψ.toRingHom = Q.1) : R.1.comap φ.toRingHom ≠ ⊤ := by
  intro h
  apply Q.2.2
  rw [← hQ, ← hψ]
  ext x
  simp only [ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, ValuationSubring.mem_top, iff_true]
  have : q x ∈ R.1.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
  simpa using this
def cmp {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B] (R : HPlace K B) (φ : A →ₐ[K] B)
    (h : R.1.comap φ.toRingHom ≠ ⊤) : HPlace K A :=
  ⟨R.1.comap φ.toRingHom, fun c => by
    simp only [ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; exact R.2.1 c, h⟩
section Md
variable {F : Type} [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem self_mem_integralOverChart₃ (b : ConstantFieldWithResidueMap l Ω κ) (u : F) : u ∈ IntegralOverChart b u := by
  have hu : u ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) := Subring.subset_closure (Set.mem_insert u _)
  exact isIntegral_algebraMap (x := (⟨u, hu⟩ : Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))))
theorem t_unit (M : GaussModel b F) (i : Fin M.n) : M.t ∈ M.V i ∧ M.t⁻¹ ∈ M.V i ∧ M.t ≠ 0 := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have h1 := hG.2 0 (b.O.zero_mem)
  rw [map_zero, sub_zero] at h1
  have h0 : M.t ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨((M.V i).valuation_le_one_iff _).1 h1.le, ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), h0⟩
theorem red_inv_t (M : GaussModel b F) (i : Fin M.n) : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := by
  obtain ⟨h1, h2, h0⟩ := t_unit M i
  have e : (⟨M.t, h1⟩ : M.V i) * ⟨M.t⁻¹, h2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have e2 : M.R i ⟨M.t, h1⟩ * M.R i ⟨M.t⁻¹, h2⟩ = 1 := by rw [← map_mul, e, map_one]
  rw [show M.red i M.t = M.R i ⟨M.t, h1⟩ from dif_pos h1, show M.red i M.t⁻¹ = M.R i ⟨M.t⁻¹, h2⟩ from dif_pos h2]
  exact eq_inv_of_mul_eq_one_right e2
theorem exists_chart_value_lift (M : GaussModel b F) {w : M.SpecialFibrePlace} {Q : HPlace Ω F} (hQ : M.PlaceReducesTo₂ Q w) (hreg : M.red w.1 M.t ∈ w.2.1) :
    ∃ τ : b.O, ArtinSchreierPicard.Val Q M.t τ ∧ ArtinSchreierPicard.Val w.2 (M.red w.1 M.t) (b.r τ) := by
  have hch : M.ch w = M.t := if_pos hreg
  exact hQ M.t (by rw [hch]; exact self_mem_integralOverChart₃ b M.t)
theorem pole_of_parameter (M : GaussModel b F) {w : M.SpecialFibrePlace} {Q : HPlace Ω F} (hQ : M.PlaceReducesTo₂ Q w) (hpole : M.red w.1 M.t ∉ w.2.1) :
    ∃ c : b.O, ArtinSchreierPicard.Val Q M.t⁻¹ c ∧ b.r c = 0 := by
  have hch : M.ch w = M.t⁻¹ := if_neg hpole
  obtain ⟨c, h1, h2⟩ := hQ M.t⁻¹ (by rw [hch]; exact self_mem_integralOverChart₃ b _)
  rw [red_inv_t] at h2
  have hz : ArtinSchreierPicard.Val w.2 (M.red w.1 M.t)⁻¹ 0 := by
    show w.2.1.valuation (_ - algebraMap κ _ 0) < 1
    rw [map_zero, sub_zero, vlt]
    right
    refine ⟨?_, by rwa [inv_inv]⟩
    rcases w.2.1.mem_or_inv_mem (M.red w.1 M.t) with h | h
    · exact absurd h hpole
    · exact h
  exact ⟨c, h1, APEv.val_unique h2 hz⟩
theorem val_reduction_of_lies_over (M : GaussModel b F) {R : HPlace Ω F} {w : M.SpecialFibrePlace} (hR : M.PlaceReducesTo₂ R w) {τ : b.O} (hτ : ArtinSchreierPicard.Val R M.t τ) :
    M.red w.1 M.t ∈ w.2.1 ∧ ArtinSchreierPicard.Val w.2 (M.red w.1 M.t) (b.r τ) := by
  by_cases hreg : M.red w.1 M.t ∈ w.2.1
  · obtain ⟨τ', h1, h2⟩ := exists_chart_value_lift M hR hreg
    have e : τ' = τ := Subtype.ext (APEv.val_unique h1 hτ)
    exact ⟨hreg, e ▸ h2⟩
  · obtain ⟨c, h1, h2⟩ := pole_of_parameter M hR hreg
    exfalso
    have hv := APEv.val_mul hτ h1
    rw [mul_inv_cancel₀ (t_unit M w.1).2.2] at hv
    have h3 : τ * c = 1 := Subtype.ext (APEv.val_unique hv (ReductionOfConstants.val_one R))
    have h4 : b.r τ * b.r c = 1 := by rw [← map_mul, h3, map_one]
    rw [h2, mul_zero] at h4
    exact zero_ne_one h4
theorem fin_val (M : GaussModel b F) (i : Fin M.n) (e : κ) : {W : HPlace κ (M.Fb i) | ArtinSchreierPicard.Val W (M.red i M.t) e}.Finite := by
  have hg : M.red i M.t - algebraMap κ _ e ≠ 0 := sub_ne_zero.2 (SpecialFibrePolesFinite.red_ne M i e)
  refine (APEv.pole_fin (M.rd i).1 (M.red i M.t - algebraMap κ _ e)⁻¹).subset fun W hW => ?_
  rcases (vlt W.1 _).1 hW with h0 | ⟨-, hi⟩
  · exact absurd h0 hg
  · exact hi
theorem fin_pole (M : GaussModel b F) (i : Fin M.n) : {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}.Finite :=
  APEv.pole_fin (M.rd i).1 _
end Md
end ModelPlaceValues
end PadicSections.G.LocalCurveModels
