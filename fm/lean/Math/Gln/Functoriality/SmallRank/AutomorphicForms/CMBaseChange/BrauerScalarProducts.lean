import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConstantIsOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
section grp
variable {Q : Type} [Group Q] [Fintype Q] {n : ℕ}
theorem mul_single_mul_apply (A B : Mat n ℂ) (i j : Fin n) : (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul]
theorem schur_sum_trace_mul_trace_inv_eq_card (ρ : Q →* Mat n ℂ) (h : Irred ρ) : ∑ q, (ρ q).trace * (ρ q⁻¹).trace = Fintype.card Q := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let T : Mat n ℂ → Mat n ℂ := fun X => ∑ q, ρ q * X * ρ q⁻¹
  have comm : ∀ X g, ρ g * T X = T X * ρ g := fun X g => by
    simp only [T, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun q => ?_
    have e : ρ (g * q)⁻¹ * ρ g = ρ q⁻¹ := by rw [← map_mul]; congr 1; group
    simp only [Equiv.coe_mulLeft, map_mul ρ g q]
    rw [mul_assoc (ρ g * ρ q * X), e]; simp only [mul_assoc]
  have tr : ∀ X, (T X).trace = Fintype.card Q * X.trace := fun X => by
    simp only [T, Matrix.trace_sum]
    have : ∀ q, (ρ q * X * ρ q⁻¹).trace = X.trace := fun q => by
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp [this]
  have key : ∀ i j, (T (Matrix.single i j 1)) i j = if i = j then (Fintype.card Q : ℂ) / n else 0 := fun i j => by
    obtain ⟨c, hc⟩ := h.scalar _ (fun g => comm (Matrix.single i j 1) g)
    have t1 := tr (Matrix.single i j 1)
    rw [hc] at t1 ⊢
    by_cases e : i = j
    · subst e
      simp [Matrix.trace_smul, Matrix.trace_one] at t1 ⊢
      field_simp
      exact t1
    · simp [e]
  have s : ∀ q, (ρ q).trace * (ρ q⁻¹).trace = ∑ i, ∑ j, (ρ q * Matrix.single i j (1 : ℂ) * ρ q⁻¹ : Mat n ℂ) i j := fun q => by
    simp only [mul_single_mul_apply, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  simp only [s]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ q, ∑ j, (ρ q * Matrix.single i j (1 : ℂ) * ρ q⁻¹ : Mat n ℂ) i j = (Fintype.card Q : ℂ) / n := fun i => by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ q, (ρ q * Matrix.single i j (1 : ℂ) * ρ q⁻¹ : Mat n ℂ) i j = if i = j then (Fintype.card Q : ℂ) / n else 0 := fun j => by
      rw [← key i j]; simp only [T, Matrix.sum_apply]
    simp [this]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem sum_coeff_trivial_character_eq_one {I : Type} [Fintype I] (m : I → ℤ) (H : I → Subgroup Q) (χ : ∀ i, H i →* ℂˣ) (f : Q → ℂ)
    (hs : ∀ x, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar _ (χ i) x = f x) (hf : ∑ x, f x = Fintype.card Q) :
    ∑ i, m i * (if χ i = 1 then 1 else 0) = 1 := by
  have h0 : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ x, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar _ (χ i) x = Fintype.card Q := by simp only [hs, hf]
  rw [Finset.sum_comm] at h1
  simp only [← Finset.mul_sum, SymmetricPowerDeduction.GlobalParameters₂.sum_indChar] at h1
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ h0
  rw [Int.cast_one, one_mul, Int.cast_sum, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  by_cases e : χ i = 1 <;> simp [e]
end grp
variable {k : Fld} [NumberField k] {n : ℕ}
theorem exists_brauer_decomposition_trivial_count (ρ : Gal k →* Mat n ℂ) {L : Fld} [FiniteDimensional ℚ L] (nm : GalOver k L)
    (t : ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (E : I → Fld) (_ : ∀ i, FiniteDimensional ℚ (E i)) (le : ∀ i, k ≤ E i)
      (χ : ∀ i, Gal (E i) →* ℂˣ) (ψ : ∀ i, (Gal (E i)).subgroupOf (Gal k) →* ℂˣ),
      (∀ i, E i ≤ L) ∧ (∀ i (g : Gal (E i)), (g : G) ∈ Gal L → χ i g = 1) ∧
      (∀ i (g : Gal k) (h : (g : G) ∈ Gal (E i)), ψ i ⟨g, h⟩ = χ i ⟨g, h⟩) ∧
      (∀ g : Gal k, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar _ (ψ i) g = (ρ g).trace) ∧
      ∀ {n₀ : ℕ} (ρ₀ : Gal k →* Mat n₀ ℂ), Irred ρ₀ → (∀ g : Gal k, (g : G) ∈ Gal L → ρ₀ g = 1) →
        (∀ g, (ρ g).trace = (ρ₀ g).trace * (ρ₀ g⁻¹).trace) → ∑ i, m i * (if χ i = 1 then 1 else 0) = 1 := by
  let N := (Gal L).subgroupOf (Gal k)
  have : N.Normal := ⟨fun a ha g => nm.2 g g.2 a ha⟩
  have := finiteIndex_gal_of_finiteDimensional L
  have : N.FiniteIndex := inferInstance
  have : Finite (Gal k ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let ρ' : Gal k ⧸ N →* Mat n ℂ := QuotientGroup.lift N ρ fun g hg => t g hg
  obtain ⟨I, hI, m, H, χ, hsum⟩ := WeilDeligneTheory.brauer (Gal k ⧸ N) n ρ'
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : Gal k, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff (N := N) g
  choose E fd l1 l2 hE using fun i => _root_.ClassFieldsTheory.A.ex_E nm.1 π k1 (H i)
  let p : ∀ i, Gal (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (Gal_anti (l1 i)))).codRestrict _ fun g => (hE i _).1 g.2
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, e⟩ := hπ y
    exact ⟨⟨g, (hE i g).2 (e ▸ y.2)⟩, Subtype.ext e⟩
  let ψ : ∀ i, (Gal (E i)).subgroupOf (Gal k) →* ℂˣ := fun i =>
    (χ i).comp ((π.comp (Subgroup.subtype _)).codRestrict _ fun g => (hE i _).1 g.2)
  refine ⟨I, hI, m, E, fd, l1, fun i => (χ i).comp (p i), ψ, l2, fun i g hg => ?_, fun i g h => rfl, fun g => ?_, ?_⟩
  · have : p i g = 1 := Subtype.ext ((k1 ⟨g, Gal_anti (l1 i) g.2⟩).2 hg)
    simp [this]
  · refine Eq.trans ?_ (hsum (π g))
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (SymmetricPowerDeduction.GlobalParameters₂.indChar_comap π hπ (H i) _ (fun g => hE i g) (χ i) (ψ i) (fun _ _ => rfl) g)
  · intro n₀ ρ₀ ir t₀ e
    have := Fintype.ofFinite (Gal k ⧸ N)
    let r₀ : Gal k ⧸ N →* Mat n₀ ℂ := QuotientGroup.lift N ρ₀ fun g hg => t₀ g hg
    have ir' : Irred r₀ := ⟨ir.1, fun V hV => ir.2 V fun g v hv => hV (π g) v hv⟩
    have cnt := sum_coeff_trivial_character_eq_one m H χ (fun x => (ρ' x).trace) hsum (by
      rw [← schur_sum_trace_mul_trace_inv_eq_card r₀ ir']
      refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨g, rfl⟩ := hπ x
      exact e g)
    have iff : ∀ i, (χ i).comp (p i) = 1 ↔ χ i = 1 := fun i =>
      ⟨fun e => (MonoidHom.cancel_right (ps i)).1 (e.trans (MonoidHom.one_comp _).symm),
        fun e => by rw [e, MonoidHom.one_comp]⟩
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) cnt
    simp only [iff]
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver RR)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem pole_iff_character_eq_one (c : UnitaryHeckeCharacterOver k) {χ : Gal c.K →* ℂˣ} (hc : Continuous χ) (a : AutomorphicRepresentationsGL.IsArt χ c.χ) {L : Fld} [FiniteDimensional ℚ L]
    (gL : GalOver c.K L) (t : ∀ g : Gal c.K, (g : G) ∈ Gal L → χ g = 1) : (LocalLanglandsCorrespondence.pg.qe c).Pole ↔ χ = 1 := by
  have e0 : BaseChangeAndInduction.UnitarityOfLifts.D (BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K) = BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K := by
    show cf (Hecke.one c.K).cusp.dual one_pos = cf (Hecke.one c.K).cusp one_pos
    rw [Hecke.one_dual]
  have s : (LocalLanglandsCorrespondence.pg.qe c).Pole ↔ cf c.χ.cusp one_pos = BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K := by
    show dualI {cf c.χ.cusp one_pos} = {BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K} ↔ _
    rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricDual_singleton_iff]
    conv_lhs => rw [← e0]
    exact BaseChangeAndInduction.UnitarityOfLifts.D_inj
  rw [s]
  constructor
  · intro e
    have c1 := congrArg Subtype.val e
    have e1 : c.χ.cusp = (Hecke.one c.K).cusp := eq_of_heq (Sigma.mk.inj c1).2
    have o : c.χ = Hecke.one _ := Hecke.cusp_inj e1
    refine MonoidHom.ext fun g => ?_
    obtain ⟨P, hP, -, -, φ, hφ, hg⟩ := PolarisedDeformation.hu.cheb c.K L inferInstance gL g g.2 ∅ (by simp)
    have := hP
    have hw : φ ∈ (PolarisedDeformation.pt c.K P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt c.K P hP) φ).2 ⟨1, (isDeg_iff hφ).2 (by simp [one_mem])⟩
    have l := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.reciprocityChar_loc_eq_artinChar hc a hP φ hw hφ.1
    have l1 : (c.χ.loc (PolarisedDeformation.pt c.K P hP).v) = 1 := by
      rw [o]; exact MonoidHom.ext fun a => by rw [Hecke.loc_apply]; rfl
    have l2 : chQ (PolarisedDeformation.pt c.K P hP) (c.χ.loc _) φ = 1 := by
      rw [chQ, subgroupExtendByZero_of_mem₂ _ hw]
      show (((c.χ.loc (PolarisedDeformation.pt c.K P hP).v) _ : ℂˣ) : ℂ) = 1
      rw [l1]; rfl
    have l3 : χ ⟨φ, hφ.1⟩ = 1 := Units.ext (l.symm.trans l2)
    have hi : (((⟨φ, hφ.1⟩ : Gal c.K)⁻¹ * g : Gal c.K) : G) ∈ Gal L := hg
    have l4 := t _ hi
    rw [map_mul, map_inv, l3, inv_one, one_mul] at l4
    exact l4
  · intro e
    subst e
    have o : c.χ = Hecke.one _ := Hecke.ext' fun x => by
      rw [a x, WeilDeligneTheory.F.hecke_eq (μ := 1) fun a g _ => by simp]; rfl
    rw [o]
def positivePartMultiset {I : Type} [Fintype I] (m : I → ℤ) (c : I → UnitaryHeckeCharacterOver k) : Multiset (UnitaryHeckeCharacterOver k) := ∑ i, (m i).toNat • {c i}
theorem exists_brauer_decomposition_pole_count (ρ : Gal k →* Mat n ℂ) {L : Fld} [FiniteDimensional ℚ L] (nm : GalOver k L)
    (t : ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (c : I → UnitaryHeckeCharacterOver k), (∀ i, (c i).K ≤ L) ∧
      (∀ P hP, RR (positivePartMultiset m c) P - RR (positivePartMultiset (-m) c) P = restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (WeilDeligneTheory.ch ρ)) ∧
      ∀ {n₀ : ℕ} (ρ₀ : Gal k →* Mat n₀ ℂ), Irred ρ₀ → (∀ g : Gal k, (g : G) ∈ Gal L → ρ₀ g = 1) →
        (∀ g, (ρ g).trace = (ρ₀ g).trace * (ρ₀ g⁻¹).trace) →
        ∑ i, m i * (if (LocalLanglandsCorrespondence.pg.qe (c i)).Pole then 1 else 0) = 1 := by
  obtain ⟨I, _, m, E, fdE, le, χ, ψ, q0, q1, q2, q3, q4⟩ := exists_brauer_decomposition_trivial_count ρ nm t
  haveI nfE : ∀ i, NumberField (E i) := fun i => { to_finiteDimensional := fdE i }
  choose η u cc aa using fun i => LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (χ i) (q1 i)
  let c : I → UnitaryHeckeCharacterOver k := fun i => @UnitaryHeckeCharacterOver.mk k (E i) (nfE i) (le i) (η i) (u i)
  refine ⟨I, inferInstance, m, c, q0, fun P hP => funext fun g => ?_, fun ρ₀ ir t₀ e => ?_⟩
  · by_cases hg : g ∈ (PolarisedDeformation.pt k P hP).W
    · have gk : g ∈ Gal k := ((weil.le (PolarisedDeformation.pt k P hP)).2 hg).2
      rw [Pi.sub_apply, positivePartMultiset, positivePartMultiset, LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.RR_sum_nsmul_singleton, LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.RR_sum_nsmul_singleton, WeilDeligneTheory.restrictConjCharacter_of_mem hg, ← Finset.sum_sub_distrib]
      simp only [inv_one, one_mul, mul_one]
      rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, gk⟩).trace from subgroupExtendByZero_of_mem₂ _ gk, ← q3 ⟨g, gk⟩]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_mul, ← LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.R_eq_indChar (c i) (cc i) (aa i) (ψ i) (q2 i) hP hg gk]
      congr 1
      simp only [Pi.neg_apply]
      exact_mod_cast Int.toNat_sub_toNat_neg (m i)
    · have z : ∀ F : Multiset (UnitaryHeckeCharacterOver k), RR F P g = 0 := fun F =>
        ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt k P hP) _ 0 _ 0).1 (LocalLanglandsCorrespondence.pg.ic_dg_RR LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.M.ml F P hP)).2.1 g hg
      rw [Pi.sub_apply, z, z, WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, sub_zero]
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (q4 ρ₀ ir t₀ e)
    have := pole_iff_character_eq_one (c i) (cc i) (aa i) ⟨q0 i, fun g hg => nm.2 g (Gal_anti (le i) hg)⟩ (q1 i)
    simp only [this]
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver RR)
open LocalLanglandsCorrespondence.pg (qe prod_toType tens_psum)
open BaseChangeAndInduction.UnitarityOfLifts (D isobaricPairFamily prod_eulerFactor_isobaricPairFamily_refl card_pole_dual_eq_isobaricInner unit_D isobaricSatake_map_dual)
variable {k : Fld} [NumberField k]
theorem sum_map_conj_pow_eq_sum_zpow_neg (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ = 1) (m : ℕ) :
    ((s.map (starRingEnd ℂ)).map (· ^ m)).sum = (s.map (· ^ (-(m : ℤ)))).sum := by
  rw [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  simp only [Function.comp]
  rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_eq_conj (h a ha)]
theorem tensor_satake_conj_identity (I : In) {S S' : Isob k} {F F' Dp Dm : Multiset (UnitaryHeckeCharacterOver k)} (R : LocalLanglandsCorrespondence.Real S (RR F)) (R' : LocalLanglandsCorrespondence.Real S' (RR F'))
    (e : ∀ P hP, ∀ g ∈ (PolarisedDeformation.pt k P hP).W, RR Dp P g - RR Dm P g = (RR F P g - RR F' P g) * (RR F P g⁻¹ - RR F' P g⁻¹)) :
    ∀ᶠ v in cofinite, (∀ a ∈ satI S v, ‖a‖ = 1) → (∀ a ∈ satI S' v, ‖a‖ = 1) → ∃ t t' : Multiset ℂ,
      eulerPolynomial₂ t = (Dp.map fun c => (qe c).eul v).prod ∧ eulerPolynomial₂ t' = (Dm.map fun c => (qe c).eul v).prod ∧
      tens (satI S v) ((satI S v).map (starRingEnd ℂ)) + tens (satI S' v) ((satI S' v).map (starRingEnd ℂ)) + t' =
      tens (satI S v) ((satI S' v).map (starRingEnd ℂ)) + tens (satI S' v) ((satI S v).map (starRingEnd ℂ)) + t := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  obtain ⟨B₀, hB₀⟩ := LocalLanglandsCorrespondence.pg.ex_t I LocalLanglandsCorrespondence.M.me Dp
  obtain ⟨B₁, hB₁⟩ := LocalLanglandsCorrespondence.pg.ex_t I LocalLanglandsCorrespondence.M.me Dm
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ B' ∪ B₀ ∪ B₁) fun P hP o n1 n2 => ?_
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B' P := fun p m => o p (by simp [m])
  have o3 : Off B₀ P := fun p m => o p (by simp [m])
  have o4 : Off B₁ P := fun p m => o p (by simp [m])
  obtain ⟨t, te, tg⟩ := hB₀ P hP o3
  obtain ⟨t', te', tg'⟩ := hB₁ P hP o4
  refine ⟨t, t', te, te', AutomorphicRepresentationsGL.psum_inj fun m => ?_⟩
  have := hP
  obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg k P (-(m : ℤ))
  have gW : (g : G) ∈ (PolarisedDeformation.pt k P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt k P hP) g).2 ⟨_, hg⟩
  have dg : deg k P g = -(m : ℤ) := LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt k P hP) g _ hg
  have gW' : (g : G)⁻¹ ∈ (PolarisedDeformation.pt k P hP).W := inv_mem gW
  have dg' : deg k P (g : G)⁻¹ = (m : ℤ) := by rw [LocalLanglandsCorrespondence.pg.deg_inv hP gW, dg, neg_neg]
  have a₁ := tg g gW
  have a₂ := tg' g gW
  have b₁ := hB P hP o1 g gW
  have b₂ := hB' P hP o2 g gW
  have c₁ := hB P hP o1 _ gW'
  have c₂ := hB' P hP o2 _ gW'
  have e₀ := e P hP g gW
  rw [dg] at a₁ a₂ b₁ b₂
  rw [dg'] at c₁ c₂
  simp only [neg_neg, zpow_natCast] at a₁ a₂ b₁ b₂
  simp only [Multiset.map_add, Multiset.sum_add, tens_psum, sum_map_conj_pow_eq_sum_zpow_neg _ n1 m, sum_map_conj_pow_eq_sum_zpow_neg _ n2 m, ← a₁, ← a₂, ← b₁, ← b₂, ← c₁, ← c₂]
  linear_combination -e₀
def heckeCharPoleCount (F : Multiset (UnitaryHeckeCharacterOver k)) : ℕ := (F.map fun c => if (qe c).Pole then 1 else 0).sum
theorem card_filter_pole_eq_polePairCount (F : Multiset (UnitaryHeckeCharacterOver k)) : (Finset.univ.filter fun j : F.ToType => (qe (j : UnitaryHeckeCharacterOver k)).Pole).card = heckeCharPoleCount F := by
  rw [Finset.card_filter, heckeCharPoleCount]
  conv_rhs => rw [← Multiset.map_univ_coe F, Multiset.map_map]
  rfl
theorem card_filter_sum_elim {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) (p : γ → Prop) :
    (Finset.univ.filter fun i : α ⊕ β => p (Sum.elim f g i)).card =
      (Finset.univ.filter fun i => p (f i)).card + (Finset.univ.filter fun i => p (g i)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
abbrev dualPairFamily {S T : Isob k} (u : AutomorphicTensorProduct.Unit S) (v : AutomorphicTensorProduct.Unit T) := isobaricPairFamily (le_refl k) S (T.map D) u (unit_D T v)
theorem innerProduct_polePairCount_identity (I : In) {S S' : Isob k} {F F' Dp Dm : Multiset (UnitaryHeckeCharacterOver k)} (R : LocalLanglandsCorrespondence.Real S (RR F)) (R' : LocalLanglandsCorrespondence.Real S' (RR F'))
    (e : ∀ P hP, ∀ g ∈ (PolarisedDeformation.pt k P hP).W, RR Dp P g - RR Dm P g = (RR F P g - RR F' P g) * (RR F P g⁻¹ - RR F' P g⁻¹)) :
    ipI S S + ipI S' S' + heckeCharPoleCount Dm = ipI S S' + ipI S' S + heckeCharPoleCount Dp := by
  have u := R.1
  have u' := R'.1
  let p := Sum.elim (Sum.elim (dualPairFamily u u) (dualPairFamily u' u')) fun j : Dm.ToType => qe (j : UnitaryHeckeCharacterOver k)
  let q := Sum.elim (Sum.elim (dualPairFamily u u') (dualPairFamily u' u)) fun j : Dp.ToType => qe (j : UnitaryHeckeCharacterOver k)
  have ev : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v := by
    filter_upwards [tensor_satake_conj_identity I R R' e, LocalLanglandsCorrespondence.t3s.sat_norm I R, LocalLanglandsCorrespondence.t3s.sat_norm I R'] with v h ⟨s, n⟩ ⟨s', n'⟩
    obtain ⟨t, t', te, te', T⟩ := h n n'
    have e1 : ∀ {X Y : Isob k} (a : AutomorphicTensorProduct.Unit X) (b : AutomorphicTensorProduct.Unit Y), SphI Y v →
        ∏ i, (dualPairFamily a b i).eul v = eulerPolynomial₂ (tens (satI X v) ((satI Y v).map (starRingEnd ℂ))) := fun a b c => by
      rw [prod_eulerFactor_isobaricPairFamily_refl, isobaricSatake_map_dual I.glob I.exp _ b v c]
    simp only [p, q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [e1 u u s, e1 u' u' s', e1 u u' s', e1 u' u s, prod_toType Dm fun c => (qe c).eul v, prod_toType Dp fun c => (qe c).eul v,
      ← te, ← te', ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, T]
  have pole := BaseChangeAndInduction.Main.poleX k _ _ p q ev
  have a1 := card_filter_sum_elim (Sum.elim (dualPairFamily u u) (dualPairFamily u' u')) (fun j : Dm.ToType => qe (j : UnitaryHeckeCharacterOver k)) UnitaryCuspFormPair.Pole
  have a2 := card_filter_sum_elim (dualPairFamily u u) (dualPairFamily u' u') UnitaryCuspFormPair.Pole
  have a3 := card_filter_sum_elim (Sum.elim (dualPairFamily u u') (dualPairFamily u' u)) (fun j : Dp.ToType => qe (j : UnitaryHeckeCharacterOver k)) UnitaryCuspFormPair.Pole
  have a4 := card_filter_sum_elim (dualPairFamily u u') (dualPairFamily u' u) UnitaryCuspFormPair.Pole
  simp only [p, q] at pole
  rw [a1, a2, a3, a4, card_pole_dual_eq_isobaricInner (le_refl k) S S u u, card_pole_dual_eq_isobaricInner (le_refl k) S' S' u' u', card_pole_dual_eq_isobaricInner (le_refl k) S S' u u', card_pole_dual_eq_isobaricInner (le_refl k) S' S u' u, card_filter_pole_eq_polePairCount, card_filter_pole_eq_polePairCount] at pole
  exact pole
end CMBaseChange
end
end
