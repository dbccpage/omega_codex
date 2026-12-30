import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.DerivativeRepresentation

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_representation_constantCoeff_derivation (hFun : FunAuxiliaryStatement p) (hInd : IndependenceStatement p) (hFld : EtaBoundByIndex p) (hHy : EtaExistsUnique p) {g h : ℕ}
    (G : GaussField₂ p g) {β : (Fin h → ℤ_[p]) → G.CC} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D)
    (hlin : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (hβFF : ∀ a, β a ∈ G.FF)
    (x : G.CC) {f : PowerSeries G.CC} (hf : Hol β f) (hfL : es (-x) * f ∈ subfieldCoeffSeries L) (k : Fin g) (r0 : ℝ) :
    ∃ r : ℝ, r0 ≤ r ∧ 0 < r ∧ ∃ (L1 : Subfield G.CC) (D1 : G.CC → G.CC) (Ξ : Finset (Fin h → ℤ_[p]))
      (u u' : (Fin h → ℤ_[p]) → PowerSeries G.CC), L ≤ L1 ∧ isSubfieldDerivation₂ L1 G.C' D1 ∧ (∀ a ∈ L, D1 a = D k a) ∧
      Rep β r f Ξ u ∧ Rep β r (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) Ξ u' ∧
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (u a) ∈ L1 ∧
        PowerSeries.constantCoeff (u' a) = D1 (PowerSeries.constantCoeff (u a)) := by
  obtain ⟨hA, -, -, hE, -⟩ := hFun G.CC G.io h β G.io_norm hlin
  obtain ⟨hI1, hI2⟩ := hInd G.CC G.io h β G.io_norm hlin
  obtain ⟨r, hr0, hr, ht, hne⟩ := hI1 r0
  obtain ⟨Ξ, -, -, hex, huniq, -⟩ := hI2 r hr ht hne
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos hp _
  have hx : x ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} := by rw [G.dense]; trivial
  obtain ⟨x1, hx1, hd⟩ := Metric.mem_closure_iff.1 hx (expConvergenceRadius p / r) (div_pos hom hr)
  rw [dist_eq_norm, lt_div_iff₀ hr, mul_comm] at hd
  obtain ⟨L1, D1, hLL1, hx1L, hD1, ⟨M, hM⟩, hag, hfix⟩ := exists_finiteExtension_derivations_extend hFld hHy G hL hD x1 hx1
  have h0 : β 0 = 0 := (W71.Ch.pointMap_padicInt_linear hlin).1
  have hc2 : Conv r (es (x1 - x)) := hE r _ hr (by rwa [norm_sub_rev])
  have hh : IsHolomorphicOverRadius β r (es (x1 - x) * f) := (hA r hr _ _ (W71.Ch.holR_poly h0 r _ hc2) (hf r hr)).2.1
  obtain ⟨u, u', h1, h2, h3⟩ := at_r hr hex huniq hLL1 (fun a => hLL1 (FF_le_of_genOver₂ G hL (hβFF a))) hfix
    (hD1 k) (hM k) (hag k) hx1L (hE r _ hr hd) hfL hh
  exact ⟨r, hr0, hr, L1, D1 k, Ξ, u, u', hLL1, hD1 k, hag k, h1, h2, h3⟩

theorem isometricAut_val_eq_mul_val (hFun : FunAuxiliaryStatement p) {g h : ℕ} (G : GaussField₂ p g) {β : (Fin h → ℤ_[p]) → G.CC}
    {L : Subfield G.CC} (hFL : G.FF ≤ L)
    (hlin : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (hβFF : ∀ a, β a ∈ G.FF)
    {x : G.CC} {f : PowerSeries G.CC} (hf : Hol β f) (hfL : es (-x) * f ∈ subfieldCoeffSeries L)
    {ψ : AddChar (Fin h → ℤ_[p]) G.CC} (hψ : Tors β ψ) (hC : ∀ a, ψ a ∈ G.C')
    (σ : isometricAutFixing L) (a : Fin h → ℤ_[p]) (hσ : σ.1 x = x + β a) : σ.1 (val β ψ f) = ψ a * val β ψ f := by
  obtain ⟨hA, hB, -⟩ := hFun G.CC G.io h β G.io_norm hlin
  obtain ⟨-, hV, hM, -, -, hes⟩ := hB ψ hψ
  have hea : Hol β (es (β a)) := W71.Ch.eigensection_hol_es a
  have hf' : Hol β (es (β a) * f) := fun r hr => (hA r hr _ _ (hea r hr) (hf r hr)).2.1
  set φ : G.CC →+* G.CC := (σ.1 : G.CC ≃+* G.CC).toRingHom with hφ
  have hmap : PowerSeries.map φ f = es (β a) * f := by
    have e1 : f = es x * (es (-x) * f) := by rw [← mul_assoc, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, one_mul]
    have e2 : PowerSeries.map φ (es (-x) * f) = es (-x) * f := by
      ext n
      rw [PowerSeries.coeff_map]
      exact σ.2.2 _ (hfL n)
    have e3 : φ x = x + β a := hσ
    calc PowerSeries.map φ f = PowerSeries.map φ (es x * (es (-x) * f)) := by rw [← e1]
      _ = es (β a) * (es x * (es (-x) * f)) := by rw [map_mul, e2, map_expSeries_ringEnd, e3, expSeries_add₅]; ring
      _ = es (β a) * f := by rw [← e1]
  obtain ⟨r1, h1⟩ := hV f hf
  obtain ⟨r2, h2⟩ := hV _ hf'
  obtain ⟨T, u, hR⟩ := hf (max (max r1 r2) 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hR' := discRepresentation_map φ σ.2.1 (fun b => σ.2.2 _ (hFL (hβFF b))) hR
  rw [hmap] at hR'
  have v1 := h1 _ ((le_max_left _ _).trans (le_max_left _ _)) T u hR
  have v2 := h2 _ ((le_max_right _ _).trans (le_max_left _ _)) T _ hR'
  rw [(hM _ _ hea hf).2, hes] at v2
  rw [v2]
  change φ _ = _
  rw [v1, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e4 : φ (ψ b) = ψ b := σ.2.2 _ (hFL (constantSubfield_le_FF G (hC b)))
  rw [map_mul, e4, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

end
end AbsoluteGrothendieck.TransportRankOne.Der
