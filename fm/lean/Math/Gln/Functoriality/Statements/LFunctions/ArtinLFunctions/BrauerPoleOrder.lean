import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.BrauerDegreeZero
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductFamilies
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.PermutationRepresentation
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArtinLFunctions
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.DedekindConjectureStatements
section
open NumberField Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.BrauerPoleOrder
open Matrix
section grp
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem sum_chi (H : Subgroup Γ) (χ : H →* ℂˣ) :
    ∑ h : H, ((χ h : ℂˣ) : ℂ) = if χ = 1 then (Nat.card H : ℂ) else 0 := by
  split_ifs with e
  · subst e
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨h₀, h⟩ : ∃ h₀, χ h₀ ≠ 1 := by
      by_contra c
      push Not at c
      exact e (MonoidHom.ext c)
    have s : ∑ h : H, ((χ h : ℂˣ) : ℂ) = ((χ h₀ : ℂˣ) : ℂ) * ∑ h : H, ((χ h : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun x => ?_).symm
      simp
    have n : ((χ h₀ : ℂˣ) : ℂ) ≠ 1 := fun z => h (Units.ext z)
    have : (1 - ((χ h₀ : ℂˣ) : ℂ)) * ∑ h : H, ((χ h : ℂˣ) : ℂ) = 0 := by linear_combination s
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n.symm)

theorem sum_ind (H : Subgroup Γ) (χ : H →* ℂˣ) :
    ∑ g : Γ, SymmetricPowerDeduction.indChar H χ g = if χ = 1 then (Nat.card Γ : ℂ) else 0 := by
  have _ : Finite (Γ ⧸ H) := inferInstance
  have _ : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  let f : Γ → ℂ := fun g => if h : g ∈ H then ((χ ⟨g, h⟩ : ℂˣ) : ℂ) else 0
  have e1 : ∀ g, SymmetricPowerDeduction.indChar H χ g = ∑ x : Γ ⧸ H, f (x.out⁻¹ * g * x.out) := fun g => by
    rw [SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype]
  have e2 : ∀ u : Γ, ∑ g : Γ, f (u⁻¹ * g * u) = ∑ g : Γ, f g := fun u =>
    Fintype.sum_equiv (MulAut.conj u⁻¹).toEquiv _ _ fun g => by simp
  have e3 : ∑ g : Γ, f g = ∑ h : H, ((χ h : ℂˣ) : ℂ) := by
    refine (Finset.sum_of_injOn (fun h : H => (h : Γ)) Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun g _ hg => ?_) fun h _ => ?_).symm
    · have : g ∉ H := fun m => hg ⟨⟨g, m⟩, by simp, rfl⟩
      simp [f, this]
    · simp [f]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [e2, e3, Finset.sum_const, Finset.card_univ, sum_chi, nsmul_eq_mul]
  split_ifs with e
  · have := Subgroup.index_mul_card H
    rw [Subgroup.index, Nat.card_eq_fintype_card (α := Γ ⧸ H)] at this
    exact_mod_cast this
  · simp
def fixedVectors₃ {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ g, ρ g *ᵥ v = v}
  add_mem' a b g := by rw [mulVec_add, a g, b g]
  zero_mem' g := mulVec_zero _
  smul_mem' c v a g := by rw [mulVec_smul, a g]

theorem avg_tr {n : ℕ} (ρ : Γ →* Matrix (Fin n) (Fin n) ℂ) :
    ∑ g : Γ, (ρ g).trace = (Nat.card Γ : ℂ) * (Module.finrank ℂ (fixedVectors₃ ρ) : ℂ) := by
  have c0 : (Nat.card Γ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have _ : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero c0
  let R : Representation ℂ Γ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp ρ
  have e : R.invariants = fixedVectors₃ ρ := by
    ext v
    rw [Representation.mem_invariants]
    exact forall_congr' fun g => by
      change Matrix.toLinAlgEquiv' (ρ g) v = v ↔ _
      rw [Matrix.toLinAlgEquiv'_apply]
  have h := Representation.card_inv_mul_sum_char_eq_finrank (k := ℂ) R
  rw [e] at h
  rw [← h, mul_inv_cancel_left₀ c0]
  refine Finset.sum_congr rfl fun g _ => ?_
  change _ = LinearMap.trace ℂ _ (Matrix.toLinAlgEquiv' (ρ g))
  exact (Matrix.trace_toLin'_eq _).symm
end grp
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset

theorem brauer_finrank_invariants {k : Fld} [NumberField k] {n : ℕ} {ρ : Gal k →* Mat n ℂ} (hρ : SolubleTowers.HasFiniteLevel₅ ρ) :
    ∃ (J : Type) (_ : Fintype J) (m : J → ℤ) (L : J → Fld) (_ : ∀ i, NumberField (L i)) (χ : ∀ i, Gal (L i) →* ℂˣ),
      (∀ i, k ≤ L i ∧ SolubleTowers.HasFiniteLevel₅ (χ i)) ∧ (∀ g ∈ Gal k, WeilDeligneTheory.ch ρ g - n =
        ∑ i, (m i : ℂ) * (induceCharacter (Gal k) (Gal (L i)) (th (χ i)) g - induceCharacter (Gal k) (Gal (L i)) (th (1 : Gal (L i) →* ℂˣ)) g)) ∧
      (Module.finrank ℂ (fixedVectors₃ ρ) : ℤ) = n + ∑ i, m i * ((if χ i = 1 then 1 else 0) - 1) := by
  obtain ⟨N₀, h0, h⟩ := hρ
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 (inferInstance : FiniteDimensional ℚ k)
  have := gal_fi hN
  let U := (Gal N).subgroupOf (Gal k)
  let ρ' : Gal k ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, hI, m, H, χ, e⟩ := ClassFieldsTheory.brauer0 (Gal k ⧸ U) n ρ'
  choose L nf y1 y2 using fun i => exists_sub hN (((H i).comap (QuotientGroup.mk' U)).map (Gal k).subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, l2 hg⟩, by
      have : (QuotientGroup.mk' U) ⟨g, l2 hg⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  have hj : ∀ i (g : Gal k), (g : G) ∈ Gal (L i) ↔ QuotientGroup.mk' U g ∈ H i := fun i g => by
    rw [y2]
    exact ⟨fun ⟨a, b, c⟩ => (Subtype.ext c : a = g) ▸ b, fun a => ⟨_, a, rfl⟩⟩
  let c : ∀ i, Gal (L i) →* ℂˣ := fun i => (χ i).comp
    (((QuotientGroup.mk' U).comp (Subgroup.inclusion (Gal_anti (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i, SolubleTowers.HasFiniteLevel₅ (c i) := fun i => ⟨N, hN, fun g b =>
    (congrArg (χ i) (Subtype.ext ((QuotientGroup.eq_one_iff (N := U) ⟨g, Gal_anti (y1 i) g.2⟩).2 b))).trans (map_one _)⟩
  refine ⟨I, hI, m, L, nf, c, fun i => ⟨y1 i, hc i⟩, fun g hg => ?_, ?_⟩
  · have a := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) (χ i) (c i) (fun _ _ _ => rfl) ⟨g, hg⟩
    have b := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) 1 1 (fun _ _ _ => rfl) ⟨g, hg⟩
    have e' := e (QuotientGroup.mk' U ⟨g, hg⟩)
    simp only [← a, ← b] at e'
    rw [ch, subgroupExtendByZero_of_mem₂ _ hg]
    exact e'.symm
  · have _ : Fintype (Gal k ⧸ U) := Fintype.ofFinite _
    have hcχ : ∀ i, c i = 1 ↔ χ i = 1 := fun i => by
      constructor
      · intro z
        refine MonoidHom.ext fun x => ?_
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective U x.1
        have m1 : QuotientGroup.mk' U g ∈ H i := hg ▸ x.2
        have := DFunLike.congr_fun z ⟨g, (hj i g).2 m1⟩
        refine Eq.trans ?_ this
        exact congrArg (χ i) (Subtype.ext hg.symm)
      · intro z
        refine MonoidHom.ext fun x => ?_
        simp [c, z]
    have iv : fixedVectors₃ ρ' = fixedVectors₃ ρ := by
      ext v
      constructor
      · intro a g
        exact a (QuotientGroup.mk' U g)
      · intro a x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U x
        exact a g
    have c0 : (Nat.card (Gal k ⧸ U) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have t := avg_tr ρ'
    have E : ∑ x : Gal k ⧸ U, ∑ i, (m i : ℂ) * (SymmetricPowerDeduction.indChar (H i) (χ i) x - SymmetricPowerDeduction.indChar (H i) 1 x) =
        ∑ x : Gal k ⧸ U, ((ρ' x).trace - n) := Finset.sum_congr rfl fun x _ => e x
    rw [Finset.sum_comm, Finset.sum_sub_distrib, t] at E
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sum_ind, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at E
    rw [← Nat.card_eq_fintype_card, iv] at E
    have F : (Module.finrank ℂ (fixedVectors₃ ρ) : ℂ) = n + ∑ i, (m i : ℂ) * ((if χ i = 1 then 1 else 0) - 1) := by
      refine mul_left_cancel₀ c0 ?_
      rw [mul_add, Finset.mul_sum]
      have : ∀ i, (Nat.card (Gal k ⧸ U) : ℂ) * ((m i : ℂ) * ((if χ i = 1 then 1 else 0) - 1)) =
          (m i : ℂ) * ((if χ i = 1 then (Nat.card (Gal k ⧸ U) : ℂ) else 0) - Nat.card (Gal k ⧸ U)) := fun i => by
        split_ifs <;> ring
      simp only [this]
      linear_combination -E
    simp only [hcχ]
    exact_mod_cast F
end CompletedLFunctionTheory.BrauerPoleOrder
end
end
section
open NumberField Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.BrauerPoleOrder
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld Gal)
open CompletedLFunctionResults (pol)
section
variable {L : Fld} [NumberField L]

theorem triv_one {c : Gal L →* ℂˣ} {η : Hecke L} (ha : IsArt c η) (e : c = 1) : η = Hecke.one L :=
  Hecke.ext' fun x => by
    subst e
    rw [ha x, ClassFieldsTheory.D.hecke_one]
    rfl

theorem one_of {c : Gal L →* ℂˣ} {η : Hecke L} (hc : Continuous c) (ha : IsArt c η) (e : ∀ x, η.χ x = 1) : c = 1 :=
  MonoidHom.ext fun g => by
    obtain ⟨a, h⟩ := LocalCoefficients.Gal.phi_surj ClassFieldsTheory.classFieldTheory_of_reciprocity g
    have h1 := WeilDeligneTheory.F.hecke_spec hc a g h
    rw [← ha a, e a] at h1
    simpa using (inv_eq_one.1 h1.symm)

theorem triv_not {c : Gal L →* ℂˣ} {η : Hecke L} (hc : Continuous c) (ha : IsArt c η) (f : IsOfFinOrder η.χ) (ne : c ≠ 1) (t : ℝ) :
    ¬ RankinSelbergTheory.Du η.cusp (Hecke.one L).cusp t := fun d => by
  obtain rfl := BrauerDegreeZero.twist_eq_zero_of_dual_trivial_of_isOfFinOrder f t d
  obtain ⟨h, e⟩ := d
  have e1 : (Hecke.abs L ((0 : ℝ) * Complex.I)).cusp = η.cusp.dual := by
    rw [← Hecke.one_tw, ← Cusp.twAbs_eq]; exact e
  have c1 : η.cusp.dual.IsCC (η.pow (-1)) := cc_dual (Cusp.IsChar.isCentralCharacter_of_isChar rfl)
  have c2 : (Hecke.abs L ((0 : ℝ) * Complex.I)).cusp.IsCC (Hecke.abs L ((0 : ℝ) * Complex.I)) := Cusp.IsChar.isCentralCharacter_of_isChar rfl
  have e2 : Hecke.abs L ((0 : ℝ) * Complex.I) = η.pow (-1) := η.cusp.dual.cc_unique (e1 ▸ c2) c1
  refine ne (one_of hc ha fun x => ?_)
  have e3 := congrArg (fun w : Hecke L => ((w.χ x : ℂˣ) : ℂ)) e2
  simp only [Hecke.abs, Hecke.mk', Hecke.pow] at e3
  have e4 : (η.χ ^ (-1 : ℤ)) x = 1 := Units.ext (by
    rw [← e3, MonoidHom.coe_toHomUnits]
    simp)
  simpa using e4
end

section
variable {k : Fld} [NumberField k]
theorem meromorphicOrderAt_eq_zero_of_analyticAt {h : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ h x) (hx : h x ≠ 0) : meromorphicOrderAt h x = 0 := by
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 hx]
  rfl

def HasOrderAtOne (ψ : TotallyRealAndCMFunctoriality.Fam k) (n : ℤ) : Prop := ∃ f P : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ P ∧ EuI 1 ψ P f ∧
  (∀ s : ℂ, 1 < s.re → f s ≠ 0 ∧ P s ≠ 0) ∧ meromorphicOrderAt (fun s => f s / P s) 1 = n

theorem mer {f P : ℂ → ℂ} (df : Differentiable ℂ f) (dP : Differentiable ℂ P) (x : ℂ) : MeromorphicAt (fun s => f s / P s) x :=
  ((df.analyticAt x).meromorphicAt).div ((dP.analyticAt x).meromorphicAt)

theorem hasOrderAtOne_addFamily {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {n m : ℤ} (a : HasOrderAtOne φ n) (b : HasOrderAtOne ψ m) : HasOrderAtOne (addFamily φ ψ) (n + m) := by
  obtain ⟨f, P, df, dP, ef, nz, o⟩ := a
  obtain ⟨f', P', df', dP', ef', nz', o'⟩ := b
  refine ⟨fun s => f s * f' s, fun s => P s * P' s, df.mul df', dP.mul dP', EulerProductFamilies.eulerProduct_addFamily ef ef', fun s h =>
    ⟨mul_ne_zero (nz s h).1 (nz' s h).1, mul_ne_zero (nz s h).2 (nz' s h).2⟩, ?_⟩
  have e : (fun s => f s * f' s / (P s * P' s)) = (fun s => f s / P s) * fun s => f' s / P' s :=
    funext fun s => mul_div_mul_comm _ _ _ _
  rw [e, meromorphicOrderAt_mul (mer df dP 1) (mer df' dP' 1), o, o']
  rfl

theorem hasOrderAtOne_of_addFamily {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {n m : ℤ} (a : HasOrderAtOne (addFamily φ ψ) n) (b : HasOrderAtOne ψ m) : HasOrderAtOne φ (n - m) := by
  obtain ⟨f, P, df, dP, ef, nz, o⟩ := a
  obtain ⟨f', P', df', dP', ef', nz', o'⟩ := b
  refine ⟨fun s => f s * P' s, fun s => P s * f' s, df.mul dP', dP.mul df', EulerProductFamilies.eulerProduct_of_addFamily ef ef' fun s h => (nz' s h).1, fun s h =>
    ⟨mul_ne_zero (nz s h).1 (nz' s h).2, mul_ne_zero (nz s h).2 (nz' s h).1⟩, ?_⟩
  have e : (fun s => f s * P' s / (P s * f' s)) = (fun s => f s / P s) * (fun s => f' s / P' s)⁻¹ :=
    funext fun s => by
      simp only [Pi.mul_apply, Pi.inv_apply, inv_div]
      exact mul_div_mul_comm _ _ _ _
  rw [e, meromorphicOrderAt_mul (mer df dP 1) (mer df' dP' 1).inv, meromorphicOrderAt_inv, o, o', sub_eq_add_neg]
  rfl

theorem od_zeroFamily_zero : HasOrderAtOne (VerticalStripDecay.zeroFamily : TotallyRealAndCMFunctoriality.Fam k) 0 := by
  refine ⟨fun _ => 1, fun _ => 1, differentiable_const _, differentiable_const _, fun s _ => ⟨1, ?_, by simp⟩, by simp, ?_⟩
  · simp only [VerticalStripDecay.LF_zeroFamily, inv_one]
    exact hasProd_one
  · exact meromorphicOrderAt_eq_zero_of_analyticAt (analyticAt_const) (by simp)

theorem hasOrderAtOne_familyFinsetSum {ι : Type} (S : Finset ι) {φ : ι → TotallyRealAndCMFunctoriality.Fam k} {n : ι → ℤ} (h : ∀ i, HasOrderAtOne (φ i) (n i)) :
    HasOrderAtOne (VerticalStripDecay.familyFinsetSum S φ) (∑ i ∈ S, n i) := by
  induction S using Finset.induction_on with
  | empty => rw [VerticalStripDecay.familyFinsetSum_empty]; simpa using od_zeroFamily_zero
  | insert a S ha ih =>
    have q : VerticalStripDecay.familyFinsetSum (insert a S) φ = addFamily (φ a) (VerticalStripDecay.familyFinsetSum S φ) := VerticalStripDecay.familyFinsetSum_insert ha φ
    rw [q, Finset.sum_insert ha]
    exact hasOrderAtOne_addFamily (h a) ih

theorem hasOrderAtOne_familySum {ι : Type} [Fintype ι] {φ : ι → TotallyRealAndCMFunctoriality.Fam k} {n : ι → ℤ} (h : ∀ i, HasOrderAtOne (φ i) (n i)) :
    HasOrderAtOne (familySum φ) (∑ i, n i) := hasOrderAtOne_familyFinsetSum Finset.univ h

theorem hasOrderAtOne_zero_of_no_poles {φ : TotallyRealAndCMFunctoriality.Fam k} (h : HasFunctionalEquationWithPoles φ 0) : HasOrderAtOne φ 0 := by
  obtain ⟨f, f', a, B, F, F', a0, B0, E, Q⟩ := h
  have e : ∀ s, pol (Multiset.map (fun t : ℂ => 1 + t * I) (do let a ← (0 : Multiset ℝ); pure (a : ℂ))) s = 1 := fun s => by
    rw [InducedFamilyEpsilon.cm]; simp [pol]
  refine ⟨f, _, F.1, Du.diffPol _, F.2.2.1, fun s hs => ⟨F.2.2.2 s hs.le, by rw [e]; exact one_ne_zero⟩, ?_⟩
  simp only [e, div_one]
  exact meromorphicOrderAt_eq_zero_of_analyticAt (F.1.analyticAt 1) (F.2.2.2 1 (by simp))

theorem hasOrderAtOne_neg_one_of_simple_pole {φ : TotallyRealAndCMFunctoriality.Fam k} (h : HasFunctionalEquationWithPoles φ {0}) : HasOrderAtOne φ (-1) := by
  obtain ⟨f, f', a, B, F, F', a0, B0, E, Q⟩ := h
  have e : ∀ s, pol (Multiset.map (fun t : ℂ => 1 + t * I) (do let a ← ({0} : Multiset ℝ); pure (a : ℂ))) s = s - 1 := fun s => by
    rw [InducedFamilyEpsilon.cm]; simp [pol]
  refine ⟨f, _, F.1, Du.diffPol _, F.2.2.1, fun s hs => ⟨F.2.2.2 s hs.le, ?_⟩, ?_⟩
  · rw [e]
    exact sub_ne_zero.2 fun z => by simp [z] at hs
  · rw [meromorphicOrderAt_eq_int_iff (mer F.1 (Du.diffPol _) 1)]
    refine ⟨f, F.1.analyticAt 1, F.2.2.2 1 (by simp), Eventually.of_forall fun s => ?_⟩
    rw [e, zpow_neg_one, smul_eq_mul, div_eq_inv_mul]

theorem hasOrderAtOne_of_induced (I1 : InducedFiniteFactors) {f k : Fld} [NumberField f] [NumberField k] (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} {n : ℤ}
    (I : AdmissibleField.In.IndFin h φ' φ) (a : HasOrderAtOne φ' n) : HasOrderAtOne φ n := by
  obtain ⟨F, P, dF, dP, e, nz, o⟩ := a
  exact ⟨F, P, dF, dP, EulerProductFamilies.eulerProduct_of_induced I1 h I e, nz, o⟩
end

theorem ord_eq {Λ g : ℂ → ℂ} (hΛ : ∀ s, MeromorphicAt Λ s) (hg : ∀ s, MeromorphicAt g s) (e : ∀ s : ℂ, 1 < s.re → Λ s = g s) :
    meromorphicOrderAt Λ 1 = meromorphicOrderAt g 1 := by
  have hm : MeromorphicOn (Λ - g) Set.univ := fun s _ => (hΛ s).sub (hg s)
  have t2 : meromorphicOrderAt (Λ - g) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have o : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds o] with s hs
    simp [e s hs]
  have t1 : meromorphicOrderAt (Λ - g) 1 = ⊤ := by
    by_contra c
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ 2) c t2
  rw [meromorphicOrderAt_eq_top_iff] at t1
  refine meromorphicOrderAt_congr ?_
  filter_upwards [t1] with s hs
  simpa [sub_eq_zero] using hs
end CompletedLFunctionTheory.BrauerPoleOrder
end
end
section
open NumberField Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.BrauerPoleOrder
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset
open CompletedLFunctionTheory.BrauerDegreeZero
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)

theorem hasOrderAtOne_artin_neg_finrank_fixedVectors (S : SupercuspidalCorrespondenceExists) (P : RankinSelbergPairFunctionalEquation) (I1 : InducedFiniteFactors) {k : Fld} [NumberField k] {N : ℕ} {ρ : Gal k →* Mat N ℂ} {φ : TotallyRealAndCMFunctoriality.Fam k}
    (hρ : SolubleTowers.HasFiniteLevel₅ ρ) (hF : AutomorphicRepComparison.IsArtinFamily ρ φ) (hI : AdmissibleField.In.IsArtinInfiniteComponent ρ φ) : HasOrderAtOne φ (-(Module.finrank ℂ (fixedVectors₃ ρ) : ℤ)) := by
  obtain ⟨J, _, m, L, nf, χ, hL, rel, fr⟩ := brauer_finrank_invariants hρ
  have le : ∀ j, k ≤ L j := fun j => (hL j).1
  have fl : ∀ j, SolubleTowers.HasFiniteLevel₅ (χ j) := fun j => (hL j).2
  have cχ : ∀ j, Continuous (χ j) := fun j => by
    obtain ⟨M, hM, hl⟩ := fl j
    exact cont_fin hM hl
  choose η ha hfo using fun j => (SolubleTowers.art (L j)).1 (χ j) (fl j)
  have G : ∀ j, Good (χ j) (η j) := fun j => ⟨(Hecke.unitary_iff _).2 (SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity SolubleTowers.art (fl j) (ha j)), by
    obtain ⟨r, r0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hfo j)
    exact ⟨r, r0, fun x => by simpa using DFunLike.congr_fun e x⟩, cχ j, ha j⟩
  let a : J → ℕ := fun j => (m j).toNat
  let b : J → ℕ := fun j => (-m j).toNat
  have hm : ∀ j, m j = (a j : ℤ) - b j := fun j => by
    show m j = ((m j).toNat : ℤ) - ((-m j).toNat : ℤ)
    omega
  have hab : ∀ j, (m j : ℂ) = (a j : ℂ) - b j := fun j => by
    exact_mod_cast hm j
  let x : J → TotallyRealAndCMFunctoriality.Fam k := fun j => inducedFamily₂ (le j) (AutomorphicRepComparison.famC (η j).cusp)
  let y : J → TotallyRealAndCMFunctoriality.Fam k := fun j => inducedFamily₂ (le j) (AutomorphicRepComparison.famC (Hecke.one (L j)).cusp)
  have E : addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1)) =
      addFamily (familySum fun _ : Fin N => oneF k) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1)) := by
    have fx : ∀ j, HasCh (x j).fin (induceCharacter (Gal k) (Gal (L j)) (th (χ j))) := fun j =>
      hasCh_ind S (le j) (hasCh_eta S (cχ j) (ha j))
    have fy : ∀ j, HasCh (y j).fin (induceCharacter (Gal k) (Gal (L j)) (th (1 : Gal (L j) →* ℂˣ))) := fun j =>
      hasCh_ind S (le j) (hasCh_eta S continuous_const (isArtin_one₂ _))
    refine CompletedLFunctionTheory.Du.fam_ext (fin_part (hasCh_fin_of_artF S hF) fx fy fun g hg => ?_) (funext fun v => ?_) (funext fun v => ?_)
    · rw [rel g hg]
      exact sum_congr rfl fun j _ => by rw [hab j]
    · obtain ⟨c, hc⟩ := (ArchimedeanWeilGroup.mackeyInducedCharacter_holds k k le_rfl 1).2.2.1 v
      obtain ⟨A, B, hN, hT, hφ⟩ := hI.1 v c hc
      choose p q e1 e2 e3 using fun j => re_pack (le j) (G j) v c hc
      choose p' q' e1' e2' e3' using fun j => re_pack (le j) (good_one (L j)) v c hc
      refine re_part (J := J) (a := a) (b := b) (x := x) (y := y) (D := fun j => cE (le j) v.1.embedding) (T := (ρ c).trace) hφ hN hT.symm e1 e1' e2 e2' e3 e3' ?_
      have := rel c c.2
      rw [character_eq_trace₂ ρ c.2] at this
      refine this.trans (sum_congr rfl fun j _ => by rw [hab j])
    · refine co_part (hI.2 v) fun j => ?_
      exact (co_pack (le j) (G j) v).trans (co_pack (le j) (good_one (L j)) v).symm
  have ox : ∀ j, HasOrderAtOne (x j) (-(if χ j = 1 then 1 else 0)) := fun j => by
    refine hasOrderAtOne_of_induced I1 (le j) (inducedFamily_isInduced_finite _ _) ?_
    split_ifs with e
    · rw [triv_one (ha j) e]
      exact hasOrderAtOne_neg_one_of_simple_pole (EulerProductFamilies.one_pre S P)
    · have Q := P (L j) 1 1 (η j).cusp _ one_pos one_pos (G j).1 AutomorphicTensorProduct.one_unit
      rw [Du.ten_one S] at Q
      simpa using hasOrderAtOne_zero_of_no_poles (Q.1 (triv_not (cχ j) (ha j) (hfo j) e))
  have oy : ∀ j, HasOrderAtOne (y j) (-1) := fun j => hasOrderAtOne_of_induced I1 (le j) (inducedFamily_isInduced_finite _ _) (hasOrderAtOne_neg_one_of_simple_pole (EulerProductFamilies.one_pre S P))
  have oo : HasOrderAtOne (oneF k) (-1) := by
    rw [← fam_one S k]
    exact hasOrderAtOne_neg_one_of_simple_pole (EulerProductFamilies.one_pre S P)
  have sg : ∀ (c : J → ℕ) (z : J → TotallyRealAndCMFunctoriality.Fam k) (n : J → ℤ), (∀ j, HasOrderAtOne (z j) (n j)) →
      HasOrderAtOne (familySum fun p : Σ j, Fin (c j) => z p.1) (∑ j, (c j : ℤ) * n j) := fun c z n h => by
    have := hasOrderAtOne_familySum (φ := fun p : Σ j, Fin (c j) => z p.1) (n := fun p => n p.1) fun p => h p.1
    rw [Fintype.sum_sigma] at this
    simpa using this
  have vO : HasOrderAtOne (familySum fun _ : Fin N => oneF k) (-(N : ℤ)) := by
    simpa using hasOrderAtOne_familySum (φ := fun _ : Fin N => oneF k) (n := fun _ => -1) fun _ => oo
  have v1 := hasOrderAtOne_addFamily vO (hasOrderAtOne_addFamily (sg a x _ ox) (sg b y _ oy))
  rw [← E] at v1
  have v2 := hasOrderAtOne_of_addFamily v1 (hasOrderAtOne_addFamily (sg b x _ ox) (sg a y _ oy))
  convert v2 using 1
  rw [fr]
  simp only [hm]
  simp only [sub_mul, mul_sub, mul_neg, mul_one, sum_sub_distrib, sum_neg_distrib]
  ring
end CompletedLFunctionTheory.BrauerPoleOrder
end
end
section
open NumberField Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentation (Fam)
open WeilDeligneDictionary (FinPar)
open AutomorphicRepComparison (InfPar FamPar)
open AutomorphicRepresentationsGL (plE)
open CompletedLFunctionResults
theorem artinPoleReduction_holds : ArtinPoleReduction := by
  intro hk llc gu P D G dfc dic ddc I1 I2 F _ _ N r φ A Λ hc hφ hm hL
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨j, ρ, hG, hρc, ⟨E, _, hkE, hE⟩, up, down, -, -⟩ := hk.df.galEx k F σ N r hc
  have fl : SolubleTowers.HasFiniteLevel₅ ρ := ⟨E, inferInstance, fun g hg => (hE g).1 hg⟩
  obtain ⟨φ₀, hF, hI⟩ := PermutationRepresentation.exA ρ fl
  have d1 : ∀ v, ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) N, FinPar σ v V (φ₀.fin (plE σ v)) := fun v =>
    (hk.df.ex k F σ v N).1 _ (PermutationRepresentation.dim_parameter_artinFamily hF _)
  choose V hV using d1
  have d2 : ∀ τ : F →+* ℂ, ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin N → ℂ), InfPar (τ.comp σ.toRingHom) a φ₀ := fun τ =>
    (hk.di.ex k F τ (τ.comp σ.toRingHom) N φ₀ (AutomorphicRepComparison.ArtinRepresentationModel.real_comp σ τ)).1 (PermutationRepresentation.cardA hI _)
  choose B hB using d2
  let φ₁ : Fam F N := ⟨V, B⟩
  have p1 : FamPar σ φ₁ φ₀ := ⟨hV, hB⟩
  have g1 : φ₁.Gal r := by
    refine ⟨fun v ι h₀ => ?_, hk.di.gal k F σ N r j ρ φ₁ φ₀ hG p1 hI⟩
    obtain ⟨U, hU, hw, hp⟩ := hF (plE σ v)
    have hf : FinPar σ v (φ₁.fin v) U.par := by
      have := p1.1 v
      rwa [hp] at this
    exact hk.df.gal k F σ N r j ρ v (φ₁.fin v) U hG hρc hU hw hf ι h₀
  have hp : FamPar σ φ φ₀ := ((ddc k F σ N φ₁ φ₀ p1).2.1 φ).1 (gu F N r φ₁ φ g1 hφ)
  obtain ⟨-, -, ⟨a, ε, rec, hLL⟩, -⟩ := llc
  obtain ⟨f, Q, df, dQ, ef, nz, o⟩ := BrauerPoleOrder.hasOrderAtOne_artin_neg_finrank_fixedVectors hk.sch P I1 fl hF hI
  have hT := BrauerDegreeZero.isTemperedFamily_of_artF fl hF hI
  have g1' := G k φ₀ 1
  have dL := g1'.2.2.1
  have L1 : LI φ₀ 1 ≠ 0 := fun e => absurd ((g1'.1 (ArtinLFunctionFromModel.exp1 hT)).2.1 1 e) (by simp)
  have iv : (ArtinSatoTate.rep r).invariants = BrauerPoleOrder.fixedVectors₃ ρ := by
    have cv : ∀ g' v, ArtinSatoTate.rep r g' v = (r g').val *ᵥ v := fun _ _ => Matrix.toLinAlgEquiv'_apply _ _
    ext v
    rw [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨g', hg'⟩ := up g
      rw [hG.2 g g' hg', ← cv]
      exact h g'
    · intro h g'
      obtain ⟨g, hg⟩ := down g'
      have := h g
      rw [hG.2 g g' hg, ← cv] at this
      exact this
  have lam : ∀ s : ℂ, 1 < s.re → Λ s = f s / Q s * (LI φ₀ s)⁻¹ := fun s hs => by
    obtain ⟨y, hy, e⟩ := ef s hs
    have l := PolePolynomials.lam_of (fun v => (dfc a ε rec hLL k F σ A N φ φ₀ hp v s).1) ((dic k F σ N φ φ₀ hp).2.2.2 A s).2.1 hy
    rw [(hL s hs).unique l, e, mul_div_cancel_left₀ _ (nz s hs).2]
  have mI : ∀ s, MeromorphicAt (fun s => (LI φ₀ s)⁻¹) s := fun s => ((dL.analyticAt s).meromorphicAt).inv
  have e1 := BrauerPoleOrder.ord_eq hm (fun s => (BrauerPoleOrder.mer df dQ s).mul (mI s)) lam
  rw [iv, e1]
  rw [meromorphicOrderAt_mul (BrauerPoleOrder.mer df dQ 1) (mI 1), o,
    show meromorphicOrderAt (fun s => (LI φ₀ s)⁻¹) 1 = 0 from BrauerPoleOrder.meromorphicOrderAt_eq_zero_of_analyticAt (h := fun s => (LI φ₀ s)⁻¹) ((dL.analyticAt 1).inv L1) (inv_ne_zero L1), add_zero]
end CompletedLFunctionTheory
end
end
