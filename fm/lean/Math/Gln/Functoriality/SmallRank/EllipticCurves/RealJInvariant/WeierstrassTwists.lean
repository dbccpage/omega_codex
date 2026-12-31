import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
noncomputable section
namespace TotallyRealModularity.WeierstrassTwists

theorem tw_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A B δ : R) :
    (tw A B δ).map f = tw (f A) (f B) (f δ) := by
  ext <;> simp [tw]

theorem tw_vc {K : Type} [Field K] (A B δ y : K) (hy : y ≠ 0) :
    (⟨Units.mk0 y hy, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • tw A B (y ^ 2 * δ) = tw A B δ := by
  ext <;> simp [tw, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;>
    field_simp

theorem tw_Δ {R : Type} [CommRing R] (A B δ : R) : (tw A B δ).Δ = δ ^ 6 * (tw A B 1).Δ := by
  simp only [tw, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem fd_adj (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)

theorem unram_fix (y : Qb) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P, g y = y := by
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram _ (fd_adj y)
  exact ⟨B, fun P hP o g hg => mem_Gal.1 (hB P hP o hg) y (IntermediateField.mem_adjoin_simple_self ℚ y)⟩

theorem fix_gal {y : Qb} {g : G} (h : g y = y) : g ∈ Gal (IntermediateField.adjoin ℚ {y}) := by
  have hs : g ∈ MulAction.stabilizer G y := h
  have : Subgroup.zpowers g ≤ Gal (IntermediateField.adjoin ℚ {y}) := by
    rw [Gal, ← IntermediateField.le_iff_le, IntermediateField.adjoin_simple_le_iff,
      IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    exact (Subgroup.zpow_mem _ hs k : g ^ k ∈ MulAction.stabilizer G y)
  exact this (Subgroup.mem_zpowers g)

theorem frob_of {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : loc k P = loc K P) {φ : G} (h : IsFrob K P φ) : IsFrob k P φ := by
  have hq : GaloisComparison.qq k P = GaloisComparison.qq K P := PolarisedDeformation.ke.residueCard_eq_of_decomposition_eq inferInstance inferInstance hP hl
  refine ⟨Gal_anti hkK h.1, fun x => ?_⟩
  have := h.2 x
  rw [show Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 K ⧸ P.under (𝓞 K)) from hq]
  exact this

theorem sgn {K : Fld} {g : G} (hg : g ∈ Gal K) {y : Qb} (hy : y ^ 2 ∈ K) : g y = y ∨ g y = -y := by
  have h : (g y) ^ 2 = y ^ 2 := by rw [← map_pow]; exact mem_Gal.1 hg _ hy
  have : (g y - y) * (g y + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem sum_sgn (s : Multiset ℂ) (c : Prop) [Decidable c] :
    (s.map fun α => if c then α else -α).sum = if c then s.sum else -s.sum := by
  by_cases h : c
  · simp only [if_pos h, Multiset.map_id']
  · simp only [if_neg h]
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; ring

def QuadraticCharacterTwistProperty (K : Fld) [NumberField K] (χ : Hecke K) (y : Qb) : Prop := ∀ A : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit (twI χ A) ∧
  AutomorphicTensorProduct.rank (twI χ A) = AutomorphicTensorProduct.rank A ∧ (∀ w, TotallyRealFunctoriality.coI (twI χ A) w = TotallyRealFunctoriality.coI A w) ∧
    ∀ P hP, (∀ g ∈ Ine P ⊓ Gal K, g y = y) → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v → AutomorphicTensorProduct.SphI (twI χ A) (PolarisedDeformation.pt K P hP).v ∧
      ∀ φ, IsFrob K P φ → sI (twI χ A) P hP = (sI A P hP).map fun α => if φ y = y then α else -α

theorem temperedAE_quadratic_twist {K : Fld} [NumberField K] {χ : Hecke K} {y : Qb} (hχ : QuadraticCharacterTwistProperty K χ y) {A : AutomorphicTensorProduct.Isob K} (u : AutomorphicTensorProduct.Unit A)
    (t : IsTemperedAlmostEverywhere₃ A) : IsTemperedAlmostEverywhere₃ (twI χ A) := by
  obtain ⟨B, hB⟩ := unram_fix y
  have key : ∀ P hP, Off B P → Tp A (PolarisedDeformation.pt K P hP).v → Tp (twI χ A) (PolarisedDeformation.pt K P hP).v := fun P hP o ht => by
    have := hP
    obtain ⟨φ, hφ⟩ := exists_frob K P
    obtain ⟨s1, s2⟩ := (hχ A u).2.2.2 P hP (fun g hg => hB P hP o g hg.1) ht.1
    refine ⟨s1, fun α hα => ?_⟩
    have e : AutomorphicTensorProduct.satI (twI χ A) (PolarisedDeformation.pt K P hP).v = (AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v).map
        (fun α => if φ y = y then α else -α) := s2 φ hφ
    rw [e] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    split_ifs
    · exact ht.2 β hβ
    · rw [norm_neg]; exact ht.2 β hβ
  exact (t.and (LocalLanglandsCorrespondence.pg.ev_of_off (Q := fun v => Tp A v → Tp (twI χ A) v) key)).mono fun v h => h.2 h.1

theorem sign_comb {φ : G} {y y₀ : Qb} (h0 : y₀ ≠ 0) (h : y ≠ 0) (e₀ : φ y₀ = y₀ ∨ φ y₀ = -y₀)
    (e : φ y = y ∨ φ y = -y) (b : ℤ) (r : ℂ) :
    (if φ y₀ = y₀ then (b : ℂ) / r else -((b : ℂ) / r)) = if φ y = y then
      (((if φ (y * y₀) = y * y₀ then b else -b : ℤ)) : ℂ) / r else -((((if φ (y * y₀) = y * y₀ then b else -b : ℤ)) : ℂ) / r) := by
  have ne : ∀ x : Qb, x ≠ 0 → -x ≠ x := fun x hx h' => hx (by
    have : (2 : Qb) * x = 0 := by linear_combination -h'
    simpa using this)
  have n0 := ne _ h0
  have n := ne _ h
  have n2 := ne _ (mul_ne_zero h h0)
  rw [map_mul]
  rcases e₀ with e₀ | e₀ <;> rcases e with e | e <;> simp only [e₀, e, n0, n, n2, neg_mul, mul_neg, neg_neg,
    ↓reduceIte] <;> push_cast <;> ring

theorem loc_eq {k K : Fld} (h : k ≤ K) {P : Ideal Zb} (hD : Dec P ≤ Gal K) : loc k P = Dec P :=
  inf_eq_left.2 (hD.trans (Gal_anti h))

theorem glob (gm : GoodModelsExist) (tb : BaseChangeInductionTraces) (tw2 : QuadraticTwistAlmostAllPlaces) (gs : GoodModelsStableSplitExtension) {F K F' K' : Fld} [NumberField F] [NumberField K]
    [NumberField F'] [NumberField K'] (hFK : F ≤ K) (hFF' : F ≤ F') (hKK' : K ≤ K') (hF'K' : F' ≤ K')
    (A B : F) (δ₀ : F') (hδ₀ : δ₀ ≠ 0) (hΔ : (tw A B 1).Δ ≠ 0) {y₀ y : Qb} (hy₀ : y₀ ^ 2 ∈ K) (hy : y ^ 2 ∈ K')
    (hy₀0 : y₀ ≠ 0) (hy0 : y ≠ 0) (hyy : (y * y₀) ^ 2 = (δ₀ : Qb))
    (π₀ : Cusp F (Fin 2)) (hM₀ : ∀ v, Good (tw A B 1) v → (π₀.loc v).Sph ∧ RamanujanSelberg.satR π₀ v = sE (tw A B 1) v)
    [(tw (incl hFF' A) (incl hFF' B) δ₀).IsElliptic]
    (π₁ : Cusp F' (Fin 2)) (hM₁ : ∀ v, Good (tw (incl hFF' A) (incl hFF' B) δ₀) v → (π₁.loc v).Sph ∧
      RamanujanSelberg.satR π₁ v = sE (tw (incl hFF' A) (incl hFF' B) δ₀) v)
    (A₀ : AutomorphicTensorProduct.Isob K) (u₀ : AutomorphicTensorProduct.Unit A₀) (s₀ : ∀ P hP, PolarisedDeformation.Sph π₀ P → loc F P ≤ Gal K →
      AutomorphicTensorProduct.SphI A₀ (PolarisedDeformation.pt K P hP).v ∧ sI A₀ P hP = AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v))
    (A₁ : AutomorphicTensorProduct.Isob K') (u₁ : AutomorphicTensorProduct.Unit A₁) (s₁ : ∀ P hP, PolarisedDeformation.Sph π₁ P → loc F' P ≤ Gal K' →
      AutomorphicTensorProduct.SphI A₁ (PolarisedDeformation.pt K' P hP).v ∧ sI A₁ P hP = AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v))
    {χ₀ : Hecke K} (hχ₀ : QuadraticCharacterTwistProperty K χ₀ y₀) {χ : Hecke K'} (hχ : QuadraticCharacterTwistProperty K' χ y) (A' : AutomorphicTensorProduct.Isob K') (hb : AutomorphicTensorProduct.WBC hKK' (twI χ₀ A₀) A') :
    AlmostAllDegreeOnePlaces K' fun P hP => (sI A' P hP).sum = (sI (twI χ A₁) P hP).sum := by
  have hFK' := hFK.trans hKK'
  obtain ⟨B1, h1⟩ := ((tb K K' hKK' (twI χ₀ A₀) A').1 hb).2
  have : (tw A B 1).IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨B2, h2⟩ := ModularityQuadraticParameters.off_good gm (tw A B 1)
  obtain ⟨B3, h3⟩ := unram_fix y₀
  obtain ⟨B4, h4⟩ := unram_fix y
  have hΔ' : (tw (incl hFK' A) (incl hFK' B) 1).Δ ≠ 0 := by
    rw [← map_one (incl hFK'), ← tw_map, WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  obtain ⟨S, hS⟩ := (tw2 K').2 (incl hFK' A) (incl hFK' B) (incl hF'K' δ₀) (y * y₀) ((map_ne_zero _).2 hδ₀) hΔ' hyy
  refine ⟨B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ S))), fun P hP o hD => ?_⟩
  obtain ⟨o1, o⟩ := ModularityQuadraticParameters.off_union o
  obtain ⟨o2, o⟩ := ModularityQuadraticParameters.off_union o
  obtain ⟨o3, o⟩ := ModularityQuadraticParameters.off_union o
  obtain ⟨o4, o5⟩ := ModularityQuadraticParameters.off_union o
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K' P
  have lK : loc K P = Dec P := loc_eq hKK' hD
  have lK' : loc K' P = Dec P := loc_eq le_rfl hD
  have lF : loc F P = Dec P := loc_eq hFK' hD
  have lF' : loc F' P = Dec P := loc_eq hF'K' hD
  have φK : IsFrob K P φ := frob_of hKK' hP (lK.trans lK'.symm) hφ
  have g0 := h2 P hP o2
  obtain ⟨sA₀, eA₀⟩ := s₀ P hP ⟨hP, (hM₀ _ g0).1⟩ (lF.le.trans (hD.trans (Gal_anti hKK')))
  have eT₀ := ((hχ₀ A₀ u₀).2.2.2 P hP (fun g hg => h3 P hP o3 g hg.1) sA₀).2 φ φK
  obtain ⟨b, hb0⟩ := ((gm F (tw A B 1)).1 _).1.1 g0
  have hba := ((gm F (tw A B 1)).1 _).2 b hb0
  obtain ⟨q1, g1⟩ := gs F K' hFK' (tw A B 1) P hP b (lF.le.trans hD)
  have hb1 := g1.1 hb0
  rw [tw_map, map_one] at hb1
  have hb2 := hS P hP o5 φ hφ b hb1
  obtain ⟨q2, g2⟩ := gs F' K' hF'K' (tw (incl hFF' A) (incl hFF' B) δ₀) P hP
    (if φ (y * y₀) = y * y₀ then b else -b) (lF'.le.trans hD)
  rw [tw_map] at g2
  have hb3 := g2.2 hb2
  have e1 := (gm F' (tw (incl hFF' A) (incl hFF' B) δ₀)).1 (pl F' P hP)
  have ha1 := e1.2 _ hb3
  obtain ⟨sph1, sat1⟩ := hM₁ _ (e1.1.2 ⟨_, hb3⟩)
  obtain ⟨sA₁, eA₁⟩ := s₁ P hP ⟨hP, sph1⟩ (lF'.le.trans hD)
  have eT := ((hχ A₁ u₁).2.2.2 P hP (fun g hg => h4 P hP o4 g hg.1) sA₁).2 φ hφ
  rw [h1 P hP o1 hD, eT₀, eT, sum_sgn, sum_sgn, eA₀, eA₁]
  have x0 : (AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v)).sum = (b : ℂ) / (√(q (pl F P hP)) : ℝ) := by
    rw [show AutomorphicTensorProduct.sat (π₀.loc (PolarisedDeformation.pt F P hP).v) = sE (tw A B 1) (pl F P hP) from (hM₀ _ g0).2, ModularityStatementComparison.sum_sE_eq_a_div_sqrt, hba]
  have x1 : (AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v)).sum =
      (((if φ (y * y₀) = y * y₀ then b else -b : ℤ)) : ℂ) / (√(q (pl F P hP)) : ℝ) := by
    rw [show AutomorphicTensorProduct.sat (π₁.loc (PolarisedDeformation.pt F' P hP).v) = sE _ (pl F' P hP) from sat1, ModularityStatementComparison.sum_sE_eq_a_div_sqrt, ha1, q2, ← q1]
  rw [x0, x1]
  exact sign_comb hy₀0 hy0 (sgn φK.1 hy₀) (sgn hφ.1 hy) b _
end TotallyRealModularity.WeierstrassTwists
