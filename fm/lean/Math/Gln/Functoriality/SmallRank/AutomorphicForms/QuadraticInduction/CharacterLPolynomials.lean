import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open Polynomial
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem q_cast (x : Pt) : ((x.q : ℕ) : ℂ) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) := by
  rw [← ClassFieldsTheory.H.residueCard_cast_eq]; simp
theorem qc_ne (x : Pt) : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne'
theorem nu_apply (z : ℂ) (a : x.Kˣ) : (nu x z a : ℂ) = (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) ^ (E.F.od a) := by
  rw [← Complex.cpow_int_mul]; show ((x.q : ℕ) : ℂ) ^ _ = _; rw [q_cast]; congr 1; ring
theorem nu_unif (z : ℂ) : (nu x z (SymplecticTransfer.unif x.v) : ℂ) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) := by
  rw [nu_apply, show E.F.od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x, zpow_one]
theorem nu_eq_one {z : ℂ} : nu x z = 1 ↔ ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = 1 := by
  refine ⟨fun h => by rw [← nu_unif, h]; rfl, fun h => MonoidHom.ext fun a => Units.ext ?_⟩
  rw [nu_apply, h, _root_.one_zpow]; simp

def Lc (χ : Chr x) : ℂ[X] := if ∃ z, χ = nu x z then 1 - C (χ (SymplecticTransfer.unif x.v) : ℂ) * X else 1
theorem poly_one_root {P : ℂ[X]} {r : ℂ} (h0 : P.eval 0 = 1) (hs : P.Separable)
    (hr : ∀ y, P.eval y = 0 ↔ y = r) : P = 1 - C r⁻¹ * X := by
  have hP : P ≠ 0 := by rintro rfl; simp at h0
  have r0 : r ≠ 0 := by rintro rfl; have := (hr 0).2 rfl; rw [h0] at this; exact one_ne_zero this
  have hro : P.roots = {r} := (Multiset.Nodup.ext (nodup_roots hs) (Multiset.nodup_singleton r)).2 fun y => by
    rw [mem_roots hP, IsRoot.def, hr, Multiset.mem_singleton]
  have key := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  rw [hro, Multiset.map_singleton, Multiset.prod_singleton] at key
  have hc : P.leadingCoeff * (0 - r) = 1 := by
    have := congrArg (eval 0) key; rw [h0] at this; simpa using this
  have hc2 : P.leadingCoeff * r = -1 := by linear_combination -hc
  have hc' : P.leadingCoeff = -r⁻¹ := by
    calc P.leadingCoeff = P.leadingCoeff * r * r⁻¹ := by field_simp
      _ = -r⁻¹ := by rw [hc2]; ring
  rw [← key, hc']
  have : C r⁻¹ * C r = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ r0, C_1]
  rw [C_neg, mul_sub]; linear_combination this
theorem exists_evalq_X_eq {y : ℂ} (hy : y ≠ 0) : ∃ s, evq x.v (X : ℂ[X]) s = y := by
  obtain ⟨s, hs⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.X_surj (v := x.v) hy
  exact ⟨s, by rw [← hs]; simp [evq]; rfl⟩
theorem eq_Lc_mul_of_LD_character (hψ : GoodPsi x ψ) {χ₁ χ₂ : Chr x} (h₁ : Continuous χ₁) (h₂ : Continuous χ₂) {P : ℂ[X]}
    (hL : G.IsRankinSelbergLPolynomial ψ (ch χ₁) (ch χ₂) P) (h0 : P.eval 0 = 1) : P = Lc (χ₁ * χ₂) := by
  obtain ⟨hs, hr⟩ := G.IsRankinSelbergLPolynomial.cusp hψ (cuspidal_charClass h₁) (cuspidal_charClass h₂) hL
  have key : ∀ s, evq x.v P s = 0 ↔ χ₁ * χ₂ * nu x s = 1 := fun s => by
    rw [hr, twist_charClass, classDual_character, charClass_injective.eq_iff, eq_inv_iff_mul_eq_one (a := nu x s * χ₁) (b := χ₂), mul_rotate (nu x s)]
  unfold Lc
  split_ifs with hz
  · obtain ⟨z, hz⟩ := hz
    set q : ℂ := ((SymplecticTransfer.qv x.v : ℝ) : ℂ)
    have hq : q ≠ 0 := qc_ne x
    have hu : (χ₁ * χ₂) (SymplecticTransfer.unif x.v) = (q ^ z)⁻¹ := by
      rw [hz, nu_unif, Complex.cpow_neg]
    rw [poly_one_root h0 hs (r := q ^ z), ← hu]
    intro y
    by_cases y0 : y = 0
    · subst y0; rw [h0]
      have : q ^ z ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h.symm this⟩
    obtain ⟨s, rfl⟩ := exists_evalq_X_eq (x := x) y0
    have e1 := key s
    simp only [evq, eval_X] at e1 ⊢
    rw [e1, hz, ← nu_add, nu_eq_one]
    have qz : q ^ z ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq]
    have e2 : q ^ (-(z + s)) = q ^ (-s) * (q ^ z)⁻¹ := by
      rw [neg_add, Complex.cpow_add _ _ hq, Complex.cpow_neg, mul_comm]
    rw [e2, mul_inv_eq_one₀ qz]
  · have : ∀ s, evq x.v P s ≠ 0 := fun s e => hz ⟨-s, by
      have := (key s).1 e; rw [nu_neg, eq_inv_iff_mul_eq_one (a := χ₁ * χ₂) (b := nu x s)]; exact this⟩
    exact G.one_of h0 this
theorem cont_inv {χ : Chr x} (h : Continuous χ) : Continuous (χ⁻¹ : Chr x) := by
  exact h.inv.congr fun a => (MonoidHom.inv_apply χ a).symm
theorem gammaData_characters_eq_lPolynomial (hψ : GoodPsi x ψ) {χ₁ χ₂ : Chr x} (h₁ : Continuous χ₁) (h₂ : Continuous χ₂) {P Pd : ℂ[X]}
    {ε : ℂ → ℂ} (h : G.IsClassRankinSelbergData ψ (ch χ₁) (ch χ₂) P Pd ε) : P = Lc (χ₁ * χ₂) ∧ Pd = Lc (χ₁⁻¹ * χ₂⁻¹) := by
  obtain ⟨l1, l2⟩ := G.IsClassRankinSelbergData.ld hψ h
  obtain ⟨e1, e2⟩ := G.IsClassRankinSelbergData.one h
  refine ⟨eq_Lc_mul_of_LD_character hψ h₁ h₂ l1 e1, ?_⟩
  rw [classDual_character, classDual_character] at l2
  exact eq_Lc_mul_of_LD_character hψ (cont_inv h₁) (cont_inv h₂) l2 e2
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Polynomial
variable {x y : Pt}
def Unr (φ : Chr x) : Prop := ∃ z, φ = nu x z
theorem lc_unr {φ : Chr x} (h : Unr φ) : Lc φ = 1 - C (φ (SymplecticTransfer.unif x.v) : ℂ) * X := if_pos h
theorem lc_ram {φ : Chr x} (h : ¬ Unr φ) : Lc φ = 1 := if_neg h
theorem exists_q (x : Pt) {c : ℂ} (hc : c ≠ 0) : ∃ z : ℂ, ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = c := by
  obtain ⟨s, hs⟩ := exists_evalq_X_eq (x := x) hc
  exact ⟨s, by rw [← hs]; simp [evq]⟩
theorem nu_unit (z : ℂ) {u : x.Kˣ} (hu : u ∈ F.CompletionUnits x.v) : nu x z u = 1 := by
  have : E.F.od u = 0 := by
    show F.od u = 0
    exact F.mem_completionUnits_iff_ord.1 hu
  exact Units.ext (by rw [nu_apply, this, zpow_zero]; rfl)
theorem unr_iff {φ : Chr x} : Unr φ ↔ ∀ u ∈ F.CompletionUnits x.v, φ u = 1 := by
  refine ⟨fun ⟨z, h⟩ u hu => h ▸ nu_unit z hu, fun h => ?_⟩
  obtain ⟨z, hz⟩ := exists_q x (φ (SymplecticTransfer.unif x.v)).ne_zero
  refine ⟨z, MonoidHom.ext fun a => Units.ext ?_⟩
  set n := F.od a
  have hu : a * SymplecticTransfer.unif x.v ^ (-n) ∈ F.CompletionUnits x.v := F.split (LocalCoefficients.Loc.od_uniformizer x) a
  have e : ∀ ψ : Chr x, ψ a = ψ (a * SymplecticTransfer.unif x.v ^ (-n)) * ψ (SymplecticTransfer.unif x.v) ^ n := fun ψ => by
    rw [← map_zpow, ← map_mul, mul_assoc, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, mul_one]
  rw [e φ, e (nu x z), h _ hu, nu_unit z hu, one_mul, one_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, ← hz, nu_unif]
theorem unr_mul {φ φ' : Chr x} (h : Unr φ) (h' : Unr φ') : Unr (φ * φ') := by
  obtain ⟨z, rfl⟩ := h; obtain ⟨z', rfl⟩ := h'; exact ⟨z + z', (nu_add z z').symm⟩
theorem unr_inv {φ : Chr x} (h : Unr φ) : Unr φ⁻¹ := by
  obtain ⟨z, rfl⟩ := h; exact ⟨-z, (nu_neg z).symm⟩
theorem unr_one : Unr (1 : Chr x) := ⟨0, nu_zero.symm⟩
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
