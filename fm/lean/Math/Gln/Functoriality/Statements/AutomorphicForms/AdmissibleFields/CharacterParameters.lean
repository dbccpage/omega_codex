import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NoSelfTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.Statements.Statements.AdmissibleFields.AlternativeStatement
import Gln.Functoriality.Statements.Statements.AdmissibleFields.HypothesisExamples
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SolubleTowers
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ConjugateFields
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.HalfLevelMultiplicities
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.CharacterValuedParameters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
variable {x y : Pt} {u t : G} {c c' : ℂ} {φ ψ : WeilDeligneTheory.Par x} {θ θ' : G → ℂ}
def MembersAreCharactersWithValue (x : Pt) (u : G) (c : ℂ) (φ : WeilDeligneTheory.Par x) : Prop := ∀ a ∈ φ, a.1.1.1 1 = 1 ∧ a.1.1.1 u = c
def IsCharacterSumWithValue (x : Pt) (u : G) (c : ℂ) (θ : G → ℂ) : Prop := ∃ φ : WeilDeligneTheory.Par x, MembersAreCharactersWithValue x u c φ ∧ chP x φ = θ
def OnUnramifiedLines (φ : WeilDeligneTheory.Par x) : Prop := ∀ a ∈ φ, IsUnramifiedIrreducible a.1.1
theorem of_sup {b} (h : b ∈ sup φ) : ∃ a ∈ φ, b.1.1 = a.1.1 := by
  obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨a, ha, rfl⟩
theorem to_sup {a} (h : a ∈ φ) : ∃ b ∈ sup φ, b.1.1 = a.1.1 :=
  ⟨_, Multiset.mem_bind.2 ⟨a, h, Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩, rfl⟩
theorem isB_one_of_dim_one {k P} (a : BoundedIrreducibleWeilCharacter k P) (h : a.1 1 = 1) : IsSmoothCharacterBounded True k P 1 a.1 := by
  obtain ⟨n, -, h'⟩ := a.isB (b := True)
  have : (n : ℂ) = 1 := h'.one.symm.trans h
  exact (Nat.cast_eq_one.1 this) ▸ h'
theorem decomposition_of_dim_one (h : IsSmoothCharacterBounded True x.k x.P 1 θ) : boundedConstituents x.k x.P θ = {⟨θ, h.isIrr⟩} :=
  boundedConstituents_eq_of_sum_eq LocalCoefficients.wlf.weil (by simp)
theorem MembersAreCharactersWithValue.tensor₇ (h : MembersAreCharactersWithValue x u c φ) (h' : MembersAreCharactersWithValue x u c' ψ) : MembersAreCharactersWithValue x u (c * c') (tenP φ ψ) := by
  intro d hd
  obtain ⟨a, ha, hd⟩ := Multiset.mem_bind.1 hd
  obtain ⟨b, hb, hd⟩ := Multiset.mem_bind.1 hd
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hd
  obtain ⟨f, hf, he⟩ := Multiset.mem_bind.1 he
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 he
  have hB : IsSmoothCharacterBounded True x.k x.P 1 (a.1.1.1 * b.1.1.1) := (isB_one_of_dim_one _ (h a ha).1).mul (isB_one_of_dim_one _ (h' b hb).1)
  rw [decomposition_of_dim_one hB, Multiset.mem_singleton] at hf
  subst hf
  show (a.1.1.1 * b.1.1.1) 1 = 1 ∧ (a.1.1.1 * b.1.1.1) u = _
  simp [(h a ha).1, (h a ha).2, (h' b hb).1, (h' b hb).2]
theorem MembersAreCharactersWithValue.add (h : MembersAreCharactersWithValue x u c φ) (h' : MembersAreCharactersWithValue x u c ψ) : MembersAreCharactersWithValue x u c (φ + ψ) := fun a ha =>
  (Multiset.mem_add.1 ha).elim (h a) (h' a)
theorem OnUnramifiedLines.members_characters_of_onUnramifiedLines (h : OnUnramifiedLines φ) (hu : u ∈ LocalInertiaGroup x.k x.P) : MembersAreCharactersWithValue x u 1 φ := fun a ha => ⟨h a ha 1 (one_mem _), h a ha u hu⟩
theorem onUnramifiedLines_of_inertia_trivial (h : ∀ u ∈ LocalInertiaGroup x.k x.P, MembersAreCharactersWithValue x u 1 φ) : OnUnramifiedLines φ := fun a ha u hu => (h u hu a ha).2
theorem OnUnramifiedLines.tensor₈ (h : OnUnramifiedLines φ) (h' : OnUnramifiedLines ψ) : OnUnramifiedLines (tenP φ ψ) :=
  onUnramifiedLines_of_inertia_trivial fun u hu => by simpa using (h.members_characters_of_onUnramifiedLines hu).tensor₇ (h'.members_characters_of_onUnramifiedLines hu)
theorem OnUnramifiedLines.unramifiedLinePart_eq_self (h : OnUnramifiedLines φ) : unramifiedLinePart φ = φ := Multiset.filter_eq_self.2 h
theorem MembersAreCharactersWithValue.unramifiedLinePart_eq_zero (h : MembersAreCharactersWithValue x u c φ) (hu : u ∈ LocalInertiaGroup x.k x.P) (hc : c ≠ 1) : unramifiedLinePart φ = 0 :=
  Multiset.filter_eq_nil.2 fun a ha e => hc ((h a ha).2.symm.trans (e u hu))
theorem unramifiedLinePart_add (φ ψ : WeilDeligneTheory.Par x) : unramifiedLinePart (φ + ψ) = unramifiedLinePart φ + unramifiedLinePart ψ := Multiset.filter_add _ _ _
theorem parameterCharacter_add (φ ψ : WeilDeligneTheory.Par x) : chP x (φ + ψ) = chP x φ + chP x ψ := by simp [chP]
theorem IsCharacterSumWithValue.add (h : IsCharacterSumWithValue x u c θ) (h' : IsCharacterSumWithValue x u c θ') : IsCharacterSumWithValue x u c (θ + θ') := by
  obtain ⟨φ, a, rfl⟩ := h
  obtain ⟨ψ, b, rfl⟩ := h'
  exact ⟨_, a.add b, parameterCharacter_add _ _⟩
theorem IsCharacterSumWithValue.zero : IsCharacterSumWithValue x u c 0 := ⟨0, fun a ha => absurd ha (by simp), by simp [chP]⟩
theorem IsCharacterSumWithValue.one (h : IsSmoothCharacterBounded True x.k x.P 1 θ) : IsCharacterSumWithValue x u (θ u) θ := by
  refine ⟨{((⟨θ, h.isIrr⟩, 0), 0)}, fun a ha => ?_, ?_⟩
  · rw [Multiset.mem_singleton.1 ha]
    exact ⟨by simpa using h.one, rfl⟩
  · simp [chP, seg]
theorem IsCharacterSumWithValue.tr (h1 : ∀ g, g ∈ x.W ↔ t * g * t⁻¹ ∈ y.W) (h2 : ∀ g ∈ LocalInertiaGroup x.k x.P, t * g * t⁻¹ ∈ LocalInertiaGroup y.k y.P)
    (h3 : ∀ z, ∀ g ∈ x.W, nrm x.k x.P z g = nrm y.k y.P z (t * g * t⁻¹)) (hu : u ∈ x.W)
    (h : IsCharacterSumWithValue y (t * u * t⁻¹) c θ) : IsCharacterSumWithValue x u c fun g => θ (t * g * t⁻¹) := by
  obtain ⟨φ, m, rfl⟩ := h
  have v : ∀ a ∈ φ, (mk0 x.k x.P (restrictConjCharacter x.W t⁻¹ a.1.1.1)).1 = fun g => a.1.1.1 (t * g * t⁻¹) := fun a ha => by
    rw [mk0_val ((isB_one_of_dim_one _ (m a ha).1).res (k' := x.k) (P' := x.P) (s := t⁻¹) (fun g hg => by simpa using (h1 g).1 hg)
      (fun g hg => by simpa using h2 g hg)).isIrr]
    funext g
    by_cases hg : g ∈ x.W
    · rw [restrictConjCharacter_of_mem hg, inv_inv]
    · rw [restrictConjCharacter_of_not_mem hg, BoundedIrreducibleWeilCharacter.not_mem _ (mt (h1 g).2 hg)]
  refine ⟨φ.map fun a => ((mk0 x.k x.P (restrictConjCharacter x.W t⁻¹ a.1.1.1), a.1.2), a.2), fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    show (mk0 _ _ _).1 1 = 1 ∧ (mk0 _ _ _).1 u = c
    rw [v a ha]
    exact ⟨by simpa using (m a ha).1, (m a ha).2⟩
  · funext g
    rw [chP, chP, multiset_map_sum_apply₃, multiset_map_sum_apply₃, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    show (mk0 _ _ _).1 g * seg x a.1.2 a.2 g = a.1.1.1 _ * seg y a.1.2 a.2 _
    rw [v a ha]
    by_cases hg : g ∈ x.W
    · simp only [seg, Finset.sum_apply, h3 _ g hg]
    · simp only [BoundedIrreducibleWeilCharacter.not_mem _ (mt (h1 g).2 hg), zero_mul]
theorem card_sup (h : AbP φ) : ((sup φ).card : ℂ) = chP x φ 1 := by
  rw [chP, multiset_map_sum_apply₃, sup, Multiset.card_bind, Nat.cast_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  show ((Multiset.card (Multiset.map _ (Multiset.range (a.1.2 + 1))) : ℕ) : ℂ) = a.1.1.1 1 * seg x a.1.2 a.2 1
  rw [h a ha, seg, Finset.sum_apply, Finset.sum_congr rfl fun i _ => nrm_I LocalCoefficients.wlf.weil x _ (one_mem _)]
  simp
theorem prod_pow {α : Type} (f : α → ℂ) (ζ : ℂ) (T : Multiset α) (h : ∀ a ∈ T, f a = ζ ∨ f a = ζ * ζ) :
    ∃ E, T.card ≤ E ∧ E ≤ 2 * T.card ∧ (T.map f).prod = ζ ^ E := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a T ih =>
    obtain ⟨E, h1, h2, h3⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rcases h a (Multiset.mem_cons_self _ _) with e | e
    · exact ⟨E + 1, by simp; omega, by simp; omega, by simp [h3, e, pow_succ, mul_comm]⟩
    · exact ⟨E + 2, by simp; omega, by simp; omega, by simp [h3, e]; ring⟩
theorem ramifiedSupportIndependent_of_order {ζ : ℂˣ} {N : ℕ} {χ : WeilDeligneTheory.Par x} (h : OnUnramifiedLines φ) (hu : u ∈ LocalInertiaGroup x.k x.P) (h1 : MembersAreCharactersWithValue x u ζ ψ) (h2 : MembersAreCharactersWithValue x u (ζ * ζ) χ)
    (hN : (sup (φ + (ψ + χ))).card ≤ N) (ho : 2 * N < orderOf ζ) : RamifiedSupportIndependent (φ + (ψ + χ)) := by
  intro T hT h0
  obtain ⟨E, e1, e2, e3⟩ := prod_pow (fun a : (locOf x).Irr × ℝ => a.1.1.1 u) ζ T fun b hb => by
    obtain ⟨hb, hr⟩ := Multiset.mem_filter.1 (Multiset.mem_of_le hT hb)
    obtain ⟨a, ha, e⟩ := of_sup hb
    rw [e] at hr ⊢
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact absurd (h a ha) hr
    · exact (Multiset.mem_add.1 ha).imp (fun ha => (h1 a ha).2) fun ha => (h2 a ha).2
  refine ⟨u, hu, e3 ▸ ?_⟩
  have := Multiset.card_le_card (hT.trans (Multiset.filter_le _ _))
  have := Multiset.card_pos.2 h0
  have := pow_ne_one_of_lt_orderOf (x := ζ) (n := E) (by omega) (by omega)
  exact fun e => this (Units.ext (by simpa using e))
variable (H : Prerequisites₂)
include H
theorem IsCharacterSumWithValue.members_characters_of_isCharacterSum (h : IsCharacterSumWithValue x u c (chP x φ)) : MembersAreCharactersWithValue x u c φ := by
  obtain ⟨ψ, m, e⟩ := h
  have e := ((H.recS H.Z x).2 _ _).1.1 e
  intro a ha
  obtain ⟨b, hb, e1⟩ := to_sup ha
  obtain ⟨d, hd, e2⟩ := of_sup (e ▸ hb)
  rw [← e1, e2]
  exact m d hd
theorem IsCharacterSumWithValue.mul (h : IsCharacterSumWithValue x u c θ) (h' : IsCharacterSumWithValue x u c' θ') : IsCharacterSumWithValue x u (c * c') (θ * θ') := by
  obtain ⟨φ, a, rfl⟩ := h
  obtain ⟨ψ, b, rfl⟩ := h'
  exact ⟨_, a.tensor₇ b, ((H.recS H.Z x).2 _ _).2.1⟩
end AdmissibleField.CharacterValuedParameters
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.CharacterValuedParameters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS)
open LocalLanglandsCorrespondence (parI)
variable {k L : Fld} [NumberField k] [NumberField L] {P : Ideal Zb} {u s t : G} {c : ℂ} {θ : G → ℂ}
theorem mk_eq {m : P.IsMaximal} {v v' : AutomorphicTensorProduct.Pl k} (o : P.under (𝓞 k) = v.asIdeal)
    (o' : P.under (𝓞 k) = v'.asIdeal) (f f' : FiniteDimensional ℚ k) (h : v = v') :
    Pt.mk k f v P m o = Pt.mk k f' v' P m o' := by subst h; rfl
theorem pt_eq (w : AutomorphicTensorProduct.Pl L) : PolarisedDeformation.pt L (ptV L w).P (ptV L w).max = ptV L w :=
  mk_eq (PolarisedDeformation.pt L _ (ptV L w).max).ov (ptV L w).ov _ _ (PolarisedDeformation.ka.place_point_of_place w)
theorem placeUnder_eq_point_place (h : k ≤ L) (w : AutomorphicTensorProduct.Pl L) : und h w = (PolarisedDeformation.pt k (ptV L w).P (ptV L w).max).v :=
  (congrArg (und h) (PolarisedDeformation.ka.place_point_of_place w)).symm.trans (PolarisedDeformation.ka.under_place_point h _ _)
theorem weilCharacter_congr_place₂ {m : P.IsMaximal} {v v' : AutomorphicTensorProduct.Pl k} (o : P.under (𝓞 k) = v.asIdeal)
    (o' : P.under (𝓞 k) = v'.asIdeal) (f f' : FiniteDimensional ℚ k) (h : v = v') (T : AutomorphicTensorProduct.Isob k) :
    LocalLanglandsCorrespondence.wI (Pt.mk k f v P m o) T = LocalLanglandsCorrespondence.wI (Pt.mk k f' v' P m o') T := by subst h; rfl
theorem wS_finite_place_eq (A : AutomorphicTensorProduct.Isob L) (w : AutomorphicTensorProduct.Pl L) : wS A (ptV L w).P = chP _ ((isobaricFamily A).fin w) :=
  (dif_pos (ptV L w).max).trans (weilCharacter_congr_place₂ (PolarisedDeformation.pt L _ (ptV L w).max).ov (ptV L w).ov _ _ (PolarisedDeformation.ka.place_point_of_place w) A)
theorem fin_add (A B : AutomorphicTensorProduct.Isob L) (w : AutomorphicTensorProduct.Pl L) : (isobaricFamily (A + B)).fin w = (isobaricFamily A).fin w + (isobaricFamily B).fin w :=
  Multiset.add_bind _ _ _
theorem conj_mem_II_smul (gal : GalOver k L) (ht : t ∈ Gal k) (hu : u ∈ LocalInertiaGroup L P) : t * u * t⁻¹ ∈ LocalInertiaGroup L (t • P) :=
  (SolubleTowers.DeepCharacterCliffordTheory.mem_inertiaOfLevel_iff_conj_mem gal ht u).1 hu
theorem trg (gal : GalOver k L) (ht : t ∈ Gal k) (hP : P.IsMaximal) (hP' : (t • P).IsMaximal) (hu : u ∈ LocalInertiaGroup L P)
    (h : IsCharacterSumWithValue (PolarisedDeformation.pt L (t • P) hP') (t * u * t⁻¹) c θ) : IsCharacterSumWithValue (PolarisedDeformation.pt L P hP) u c fun g => θ (t * g * t⁻¹) := by
  have W := LocalCoefficients.wlf.weil
  have o1 : WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt L P hP) 1 := ⟨gal.1, one_mem _, (one_smul _ _).symm⟩
  have o2 : WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt L _ hP') t := ⟨gal.1, ht, rfl⟩
  have h1 : ∀ g, g ∈ (PolarisedDeformation.pt L P hP).W ↔ t * g * t⁻¹ ∈ (PolarisedDeformation.pt L _ hP').W := fun g => by
    rw [o1.eqW W, o2.eqW W, Subgroup.mem_inf, Subgroup.mem_inf, o1.memW W, o2.memW W]
    refine and_congr ?_ (SolubleTowers.DeepCharacterCliffordTheory.mem_gal_iff_conj_mem₃ gal ht g)
    simp [mul_assoc]
  refine h.tr h1 (fun g hg => conj_mem_II_smul gal ht hg) (fun z g hg => ?_) ((W.le (PolarisedDeformation.pt L P hP)).1 hu)
  rw [o1.nrm W z hg, o2.nrm W z ((h1 g).1 hg)]
  simp [mul_assoc]
theorem parameter_trivial (x : Pt) : parameterOfQuasicharacter x 1 = {((locOf x).one, 0)} := by
  rw [parameterOfQuasicharacter, parameterOfCharacter, LocalLanglandsCorrespondence.ga.dec_eq (n := 1) (M := {(trivialIrreducibleWeilCharacter x.k x.P, 0)}) ((LocalCoefficients.wlf.rc.ch1 x _).2 ⟨1, continuous_const, rfl⟩)]
  · rfl
  · rw [LocalLanglandsCorrespondence.ga.reciprocityChar_one_eq_triv]
    simp [LocalLanglandsCorrespondence.ga.chi, trivialIrreducibleWeilCharacter]
variable (H : Prerequisites₂)
include H
theorem eq_of_weilTrace_eq {A B : AutomorphicTensorProduct.Isob L} (e : ∀ P, P.IsMaximal → ∀ g ∈ WW L P, wS A P g = wS B P g) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I L A B ?_
  filter_upwards [sph_ev H.I A, sph_ev H.I B] with v a b
  obtain ⟨P, hP, rfl⟩ := SolubleTowers.S1.ex_pt v
  have s := ((H.ws L A B).2.2.2.2.2.1 P hP).1 (funext fun g => by
    by_cases hg : g ∈ WW L P
    · exact e P hP g hg
    · rw [SolubleTowers.DeepCharacterCliffordTheory.characterSystem_eq_zero_of_notMem (H.ws L A A).1 hP hg, SolubleTowers.DeepCharacterCliffordTheory.characterSystem_eq_zero_of_notMem (H.ws L B B).1 hP hg])
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I B _ b, s]
theorem w_add (A B : AutomorphicTensorProduct.Isob L) : wS (A + B) = wS A + wS B := (H.ws L A B).2.1
theorem w_zero : wS (0 : AutomorphicTensorProduct.Isob L) = 0 := by
  have := w_add H (0 : AutomorphicTensorProduct.Isob L) 0
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem w_sum {ι : Type} (S : Finset ι) (Y : ι → AutomorphicTensorProduct.Isob L) (g) : wS (∑ i ∈ S, Y i) P g = ∑ i ∈ S, wS (Y i) P g := by
  induction S using Finset.induction_on with
  | empty => simp [w_zero H]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, w_add H, ← ih]; rfl
theorem w_one (A : AutomorphicTensorProduct.Isob L) (hP : P.IsMaximal) : wS A P 1 = rank A := (isWeilCharacter_iff.1 ((H.ws L A A).1.1 P hP)).one
theorem unr_at (gal : GalOver k L) (X : AutomorphicTensorProduct.Isob L) (hP : P.IsMaximal) (hX : OnUnramifiedLines ((isobaricFamily X).fin (PolarisedDeformation.pt L P hP).v)) (hu : u ∈ LocalInertiaGroup L P) :
    IsCharacterSumWithValue (PolarisedDeformation.pt L P hP) u 1 (wS X P) := by
  set w : AutomorphicTensorProduct.Pl L := (PolarisedDeformation.pt L P hP).v with hw
  have := hP.isPrime; have := (ptV L w).max.isPrime
  obtain ⟨r, hr, e⟩ := trans_primes L P (ptV L w).P ((PolarisedDeformation.pt L P hP).ov.trans (ptV L w).ov.symm)
  have hr' := Gal_anti gal.1 hr
  have a : ∀ m, ∀ g ∈ LocalInertiaGroup L (ptV L w).P, IsCharacterSumWithValue (PolarisedDeformation.pt L (ptV L w).P m) g 1 (wS X (ptV L w).P) := fun m g hg => by
    rw [pt_eq]
    exact ⟨_, hX.members_characters_of_onUnramifiedLines hg, (wS_finite_place_eq X w).symm⟩
  have m := (ptV L w).max
  rw [e] at a m
  have := trg gal hr' hP m hu (a m _ (conj_mem_II_smul gal hr' hu))
  rwa [funext fun g => (H.ws L X X).1.2.2 r hr P g] at this
variable {ψ : Gal L →* ℂˣ} {η : Hecke L} (fl : SolubleTowers.HasFiniteLevel₅ ψ) (ia : AutomorphicRepresentationsGL.IsArt ψ η) (uh : UH η)
include fl ia
theorem loc_one (m : P.IsMaximal) (h : ∀ g : Gal L, (g : G) ∈ Dec P → ψ g = 1) : η.loc (PolarisedDeformation.pt L P m).v = 1 := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨g, rfl⟩ := LocalCoefficients.wlf.rc.surj (PolarisedDeformation.pt L _ m) a
  have hg := SolubleTowers.DeepCharacterCliffordTheory.w_le m g.2
  exact (((H.art L).2.2 ψ η fl ia).2 _ m ⟨g, hg.2⟩ g rfl).symm.trans (h _ hg.1)
theorem fin_tw (w : AutomorphicTensorProduct.Pl L) (h : ∀ g : Gal L, (g : G) ∈ Dec (ptV L w).P → ψ g = 1) (X : AutomorphicTensorProduct.Isob L) :
    (isobaricFamily (twI η X)).fin w = (isobaricFamily X).fin w := by
  show (twI η X).bind _ = X.bind _
  rw [twI, Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ((LocalCoefficients.Det.parOps H.Z _ (ptV L w) π.f).2.1 η).trans ?_
  have e : η.loc w = 1 := PolarisedDeformation.ka.place_point_of_place w ▸ loc_one H fl ia (ptV L w).max h
  rw [show η.loc (ptV L w).v = 1 from e]
  exact (congrArg _ (parameter_trivial _)).trans ((LocalCoefficients.wlf.laws _).tensorParameter_one _)
include uh
theorem isCharacterSumWithValue_character (hP : P.IsMaximal) (u : Gal L) (hu : (u : G) ∈ LocalInertiaGroup L P) : IsCharacterSumWithValue (PolarisedDeformation.pt L P hP) u (ψ u) (cS L ψ P) := by
  have v : ∀ g (hg : g ∈ WW L P), cS L ψ P g = ψ ⟨g, (SolubleTowers.DeepCharacterCliffordTheory.w_le hP hg).2⟩ := fun g hg => by
    rw [cS, if_pos hP, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, subgroupExtendByZero_of_mem₂ _ (SolubleTowers.DeepCharacterCliffordTheory.w_le hP hg).2]
  have b : IsSmoothCharacterBounded True L P 1 (cS L ψ P) := by
    obtain ⟨ρ, a, e⟩ := ((H.syA L L le_rfl 0 0 0 0).2.2.1 ψ fl).1 P hP
    refine ⟨ρ, a, fun _ => ⟨1, fun g i j => ?_⟩, e⟩
    have := v g g.2
    rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_coe, ((H.art L).2.2 ψ η fl ia).2 _ hP _ g rfl, Hecke.loc_apply] at this
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ((congrArg (‖·‖) ((Matrix.trace_fin_one _).symm.trans this)).trans (uh _)).le
  have := IsCharacterSumWithValue.one (x := PolarisedDeformation.pt L P hP) (u := u) b
  rwa [v _ ((LocalCoefficients.wlf.weil.le (PolarisedDeformation.pt L P hP)).1 hu)] at this
theorem term (gal : GalOver k L) (hs : s ∈ Gal k) {σ : L ≃+* L} (hσ : ∀ a : L, (σ a : Qb) = s a) (X : AutomorphicTensorProduct.Isob L) (w : AutomorphicTensorProduct.Pl L)
    (hX : ∀ y, und gal.1 y = und gal.1 w → OnUnramifiedLines ((isobaricFamily X).fin y)) (hu : u ∈ LocalInertiaGroup L (ptV L w).P) (u' : Gal L)
    (e : (u' : G) = s * u * s⁻¹) : MembersAreCharactersWithValue (ptV L w) u (ψ u') ((isobaricFamily (cjI σ (twI η X))).fin w) := by
  refine IsCharacterSumWithValue.members_characters_of_isCharacterSum H ?_
  have m := (ptV L w).max
  have m' := SolubleTowers.DeepCharacterCliffordTheory.mx m s
  have hu' : (u' : G) ∈ LocalInertiaGroup L (s • (ptV L w).P) := e ▸ conj_mem_II_smul gal hs hu
  have a := (unr_at H gal X m' (hX _ (by
    refine (PolarisedDeformation.ka.under_place_point gal.1 _ m').trans (Eq.trans ?_ (placeUnder_eq_point_place gal.1 w).symm)
    exact HeightOneSpectrum.ext (Same.under ⟨s, hs, rfl⟩).symm)) hu').mul H (isCharacterSumWithValue_character H fl ia uh m' u' hu')
  rw [one_mul, e] at a
  have b := trg gal hs m m' hu a
  rw [pt_eq] at b
  rw [← wS_finite_place_eq, funext ((H.ws L _ 0).2.2.2.2.2.2 s σ hσ _), (H.ws L X 0).2.2.2.1 ψ η fl ia]
  exact b
theorem abelianParameter_twist_of_onUnramifiedLines (gal : GalOver k L) (X : AutomorphicTensorProduct.Isob L) (w : AutomorphicTensorProduct.Pl L) (hX : OnUnramifiedLines ((isobaricFamily X).fin w)) : AbP ((isobaricFamily (twI η X)).fin w) := by
  have m := (ptV L w).max
  have a := (unr_at H gal X m (by rw [PolarisedDeformation.ka.place_point_of_place]; exact hX) (one_mem _)).mul H (isCharacterSumWithValue_character H fl ia uh m 1 (one_mem _))
  rw [pt_eq, ← Pi.mul_apply, ← (H.ws L X 0).2.2.2.1 ψ η fl ia, wS_finite_place_eq] at a
  exact fun b hb => (a.members_characters_of_isCharacterSum H b hb).1
end AdmissibleField.CharacterValuedParameters
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.CharacterValuedParameters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS)
variable {k L : Fld} [NumberField k] [NumberField L]
theorem unit_add {A B : AutomorphicTensorProduct.Isob L} (a : AutomorphicTensorProduct.Unit A) (b : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (A + B) := fun π h =>
  (Multiset.mem_add.1 h).elim (a π) (b π)
theorem membersAreCharactersWithValue_sum {ι : Type} (S : Finset ι) (Y : ι → AutomorphicTensorProduct.Isob L) (w : AutomorphicTensorProduct.Pl L) (u c)
    (h : ∀ i ∈ S, MembersAreCharactersWithValue (ptV L w) u c ((isobaricFamily (Y i)).fin w)) : MembersAreCharactersWithValue (ptV L w) u c ((isobaricFamily (∑ i ∈ S, Y i)).fin w) := by
  induction S using Finset.induction_on with
  | empty => exact fun a ha => absurd ha (Multiset.notMem_zero a)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, fin_add]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem res_mem {Θ : SolubleTowers.N.PrimeIndexedFunctionSystem} {P g} (hg : g ∈ WW L P) : CharacterSystemRestriction L Θ P g = Θ P g := by
  rw [CharacterSystemRestriction, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
theorem mackey (H : Prerequisites₂) (gal : GalOver k L) {X A : AutomorphicTensorProduct.Isob L} (uX : AutomorphicTensorProduct.Unit X) (e : wS A = CharacterSystemRestriction L (IndS k L (wS X))) :
    ∃ R, A = X + R ∧ AutomorphicTensorProduct.Unit R ∧ ∀ w u c, (∀ s ∈ Gal k, s ∉ Gal L → ∀ σ : L ≃+* L, (∀ a : L, (σ a : Qb) = s a) →
      MembersAreCharactersWithValue (ptV L w) u c ((isobaricFamily (cjI σ X)).fin w)) → MembersAreCharactersWithValue (ptV L w) u c ((isobaricFamily R).fin w) := by
  let _ := SolubleTowers.DeepCharacterCliffordTheory.ft k L
  have ex : ∀ i : Gal k ⧸ (Gal L).subgroupOf (Gal k), ∃ σ : L ≃+* L, ∀ a, (σ a : Qb) = ((i.out : G)⁻¹ : G) a := fun i =>
    LocalLanglandsCorrespondence.fx.ex_sig (gal.2 _ (inv_mem i.out.2)) fun t ht => by simpa using gal.2 _ i.out.2 t ht
  choose σ hσ using ex
  let o : Gal k ⧸ (Gal L).subgroupOf (Gal k) := QuotientGroup.mk 1
  have ho : ∀ i : Gal k ⧸ (Gal L).subgroupOf (Gal k), i = o ↔ (i.out : G)⁻¹ ∈ Gal L := fun i => by
    conv_lhs => rw [← i.out_eq]
    refine QuotientGroup.eq.trans (Subgroup.mem_subgroupOf.trans ?_)
    simp
  refine ⟨∑ i ∈ Finset.univ.erase o, cjI (σ i) X, eq_of_weilTrace_eq H fun P hP g hg => ?_, fun π h => ?_, fun w u c h => ?_⟩
  · rw [e, res_mem hg, SolubleTowers.DeepCharacterCliffordTheory.ind_sum, w_add H, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    show _ = wS X P g + wS _ P g
    rw [w_sum H]
    congr 1
    · have := (H.ws L X X).1.2.2 _ ((ho o).1 rfl) P g
      rwa [inv_inv] at this
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [(H.ws L X X).2.2.2.2.2.2 _ _ (hσ i), inv_inv]
      rfl
  · obtain ⟨i, -, h⟩ := Multiset.mem_sum.1 h
    exact AutomorphicTensorProduct.unitary_galoisConj uX _ π h
  · exact membersAreCharactersWithValue_sum _ _ _ _ _ fun i hi => h _ (inv_mem i.out.2) (mt (ho i).2 (Finset.ne_of_mem_erase hi)) _ (hσ i)
theorem down (gal : GalOver k L) (w : AutomorphicTensorProduct.Pl L) (sp : SplitIn gal.1 (und gal.1 w)) :
    ∃ s, WeilDeligneTheory.Ov (ptV k (und gal.1 w)) (ptV L w) s ∧ (∀ g ∈ (ptV k (und gal.1 w)).D, s * g * s⁻¹ ∈ Gal L) ∧
      ∀ (A : AutomorphicTensorProduct.Isob k) (A' : AutomorphicTensorProduct.Isob L), ResFin gal.1 (isobaricFamily A) (isobaricFamily A') →
        (isobaricFamily A').fin w = resP _ _ s ((isobaricFamily A).fin (und gal.1 w)) := by
  have m := LocalCoefficients.wlf.weil.mv (ptV k (und gal.1 w)) (ptV L w) gal.1 (congrArg (·.asIdeal) (placeUnder_eq_point_place gal.1 w)).symm
  refine ⟨_, ⟨gal.1, m.1, m.2⟩, fun g hg => gal.2 _ m.1 g ?_, fun A A' r => r _ w (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm⟩
  have := (PolarisedDeformation.ke.splitIn_iff k L _ (ptV k (und gal.1 w)).max gal.1).1 (by rw [PolarisedDeformation.ka.place_point_of_place]; exact sp) 1 (one_mem _)
  rw [one_smul] at this
  exact this hg
theorem lift (H : Prerequisites₂) (hL : Lifts) (hE : ExRes) (ak : SolubleTowers.Adm k) (aL : SolubleTowers.Adm L) (sol : SolStep k L)
    {ψ : Gal L →* ℂˣ} {η : Hecke L} (fl : SolubleTowers.HasFiniteLevel₅ ψ) (ia : AutomorphicRepresentationsGL.IsArt ψ η) (uh : UH η) {X : AutomorphicTensorProduct.Isob L} (uX : AutomorphicTensorProduct.Unit X) (x : AutomorphicTensorProduct.Pl L)
    {u : Gal L} {ζ : ℂˣ} (hu : (u : G) ∈ Ine (ptV L x).P)
    (hζ : ∀ t ∈ Gal k, t ∉ Gal L → ∀ g : Gal L, (g : G) = t * u * t⁻¹ → ψ g = ζ)
    (hX : ∀ y, und sol.1 y = und sol.1 x → OnUnramifiedLines ((isobaricFamily X).fin y)) :
    ∃ (A : AutomorphicTensorProduct.Isob k) (R : AutomorphicTensorProduct.Isob L), AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.Unit R ∧ rank A = rank X * k.relfinrank L ∧
      wS (twI η X + R) = CharacterSystemRestriction L (wS A) ∧ ResFin sol.1 (isobaricFamily A) (isobaricFamily (twI η X + R)) ∧ MembersAreCharactersWithValue (ptV L x) u ζ ((isobaricFamily R).fin x) ∧
      ∀ w, (∀ y, und sol.1 y = und sol.1 w → OnUnramifiedLines ((isobaricFamily X).fin y)) → AbP ((isobaricFamily (twI η X + R)).fin w) := by
  have gal := WeilDeligneTheory.SolStep.galOver sol
  have uX' := AutomorphicTensorProduct.Ar.unit_tw uh uX
  obtain ⟨A, uA, eA⟩ := (H.ex k L ak ⟨sol.1, L, le_rfl, sol⟩).1 _ uX'
  obtain ⟨A', bc, -⟩ := (hL k L sol.1 ak aL).1 A
  obtain ⟨e1, e2⟩ := hE k L sol.1 ak aL A A' bc
  obtain ⟨R, rfl, uR, hR⟩ := mackey H gal uX' (eA ▸ e1)
  refine ⟨A, R, uA, uR, ?_, e1, e2, hR _ _ _ fun s hs hs' σ hσ => ?_, fun w hw => ?_⟩
  · have m := (ptV L x).max
    have a := (isWeilCharacter_iff.1 (((H.syA k L sol.1 _ 0 _ 0).1 (H.ws L (twI η X) 0).1).1.1 _ m)).one
    rw [← eA, w_one H A m] at a
    rw [Nat.cast_injective a, twI, rank, rank, Multiset.map_map]
    rfl
  · have := term H fl ia uh gal hs hσ X x hX ⟨hu, u.2⟩ ⟨_, gal.2 s hs _ u.2⟩ rfl
    rwa [hζ s hs hs' _ rfl] at this
  · rw [fin_add]
    intro a ha
    refine (Multiset.mem_add.1 ha).elim (abelianParameter_twist_of_onUnramifiedLines H fl ia uh gal X w (hw w rfl) a) fun ha => (hR w 1 1 (fun s hs _ σ hσ => ?_) a ha).1
    simpa using term H fl ia uh gal hs hσ X w hw (one_mem _) 1 (by simp)
theorem mbr_mul_of_tensor (H : Prerequisites₂) {X Z B : AutomorphicTensorProduct.Isob L} (e : wS B = wS X * wS Z) {w : AutomorphicTensorProduct.Pl L} {u c c'}
    (a : MembersAreCharactersWithValue (ptV L w) u c ((isobaricFamily X).fin w)) (b : MembersAreCharactersWithValue (ptV L w) u c' ((isobaricFamily Z).fin w)) :
    MembersAreCharactersWithValue (ptV L w) u (c * c') ((isobaricFamily B).fin w) := by
  refine IsCharacterSumWithValue.members_characters_of_isCharacterSum H ?_
  rw [← wS_finite_place_eq, e, Pi.mul_apply, wS_finite_place_eq, wS_finite_place_eq]
  exact IsCharacterSumWithValue.mul H ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
theorem abelianParameter_add {x : Pt} {φ ψ : WeilDeligneTheory.Par x} (a : AbP φ) (b : AbP ψ) : AbP (φ + ψ) := fun c h =>
  (Multiset.mem_add.1 h).elim (a c) (b c)
theorem MembersAreCharactersWithValue.abP {x : Pt} {φ : WeilDeligneTheory.Par x} {u c} (a : MembersAreCharactersWithValue x u c φ) : AbP φ := fun d h => (a d h).1
end AdmissibleField.CharacterValuedParameters
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In AdmissibleField.CharacterValuedParameters
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS)
theorem dominanceOverSolubleExtension_holds (H : Prerequisites₂) (hTL : In.TensorDominanceUnramifiedLines) (hTQ : In.TensorDominanceAbelianParameters) (hC : In.PrescribedCharacterExists) (hR : In.ParameterRestrictionLaws) (hL : In.Lifts) (hE : In.ExRes) (h3 : In.T3A)
    (hT : In.WeakTensorProductsExist) :
    AdmissibleField.In.DominanceOverSolubleExtension := by
  intro k L _ _ _ h x X Z B bk sol sp sp' uX uZ W hU
  have gal := WeilDeligneTheory.SolStep.galOver sol
  have ak : SolubleTowers.Adm k := (H.twF.2.2.2.2.2.1 k).1 (Or.inr inferInstance)
  obtain ⟨n, tw⟩ := H.twF.2.1 k L inferInstance sol
  have aL : SolubleTowers.Adm L := (H.twF.1 n k L tw).2.2.2.2.2 inferInstance ak
  have hX : ∀ y, und h y = und h x ∨ und h y = AutomorphicTensorProduct.cv (und h x) → OnUnramifiedLines ((isobaricFamily X).fin y) := fun y hy a ha =>
    hU y hy a (by rw [fin_add]; exact Multiset.mem_add.2 (.inl ha))
  have hZ : ∀ y, und h y = und h x ∨ und h y = AutomorphicTensorProduct.cv (und h x) → OnUnramifiedLines ((isobaricFamily Z).fin y) := fun y hy a ha =>
    hU y hy a (by rw [fin_add]; exact Multiset.mem_add.2 (.inr ha))
  have m := (ptV L x).max
  obtain ⟨ψ, u, ζ, fl, hu, ho, h1, hζ⟩ := hC k L h _ m (2 * (rank X * k.relfinrank L * (rank Z * k.relfinrank L)) + 2) gal
    (by rw [PolarisedDeformation.ka.place_point_of_place]; exact sp)
  have hu' : (u : G) ∈ LocalInertiaGroup (ptV L x).k (ptV L x).P := ⟨hu, u.2⟩
  have z1 : (ζ : ℂ) ≠ 1 := fun e => pow_ne_one_of_lt_orderOf (x := ζ) (n := 1) (by omega) (by omega) (Units.ext (by simpa using e))
  have z2 : (ζ : ℂ) * ζ ≠ 1 := fun e =>
    pow_ne_one_of_lt_orderOf (x := ζ) (n := 2) (by omega) (by omega) (Units.ext (by simpa [sq] using e))
  obtain ⟨η, ia, fo⟩ := (H.art L).1 ψ fl
  have uh := SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity H.art fl ia
  obtain ⟨A, R, uA, uR, rA, eA, fA, mR, abA⟩ := lift H hL hE ak aL sol fl ia uh uX x hu hζ fun y hy => hX y (.inl hy)
  obtain ⟨A', R', uA', uR', rA', eA', fA', mR', abA'⟩ := lift H hL hE ak aL sol fl ia uh uZ x hu hζ fun y hy => hZ y (.inl hy)
  have uX' := AutomorphicTensorProduct.Ar.unit_tw uh uX
  have uZ' := AutomorphicTensorProduct.Ar.unit_tw uh uZ
  obtain ⟨C, rC, wC⟩ := hT k ak A A' uA uA'
  obtain ⟨C', bc, rC', -⟩ := (hL k L h ak aL).1 C
  obtain ⟨eC, fC⟩ := hE k L h ak aL C C' bc
  obtain ⟨D₁, -, w₁⟩ := hT L aL _ _ uX' uR'
  obtain ⟨D₂, -, w₂⟩ := hT L aL _ _ uR uZ'
  obtain ⟨D₃, -, w₃⟩ := hT L aL _ _ uR uR'
  have e₁ := h3 L aL _ _ _ uX' uR' w₁
  have e₂ := h3 L aL _ _ _ uR uZ' w₂
  have e₃ := h3 L aL _ _ _ uR uR' w₃
  have eB := h3 L aL _ _ _ uX uZ W
  have tw : ∀ Y : AutomorphicTensorProduct.Isob L, wS (twI η Y) = wS Y * cS L ψ := fun Y => (H.ws L Y 0).2.2.2.1 ψ η fl ia
  obtain rfl : C' = twI η (twI η B) + (D₁ + D₂ + D₃) := eq_of_weilTrace_eq H fun P hP g hg => by
    have a := congrFun (congrFun eA P) g
    have a' := congrFun (congrFun eA' P) g
    rw [res_mem hg] at a a'
    rw [eC, res_mem hg, h3 k ak _ _ _ uA uA' wC, Pi.mul_apply, Pi.mul_apply, ← a, ← a']
    simp only [w_add H, e₁, e₂, e₃, tw, eB, Pi.add_apply, Pi.mul_apply]
    ring
  have ft := fin_tw H fl ia x h1
  have lX := hX x (.inl rfl)
  have lZ := hZ x (.inl rfl)
  have lB : OnUnramifiedLines ((isobaricFamily B).fin x) := onUnramifiedLines_of_inertia_trivial fun g hg => by simpa using mbr_mul_of_tensor H eB (lX.members_characters_of_onUnramifiedLines hg) (lZ.members_characters_of_onUnramifiedLines hg)
  have m₁ : MembersAreCharactersWithValue _ u ζ ((isobaricFamily D₁).fin x) := one_mul (ζ : ℂ) ▸ mbr_mul_of_tensor H e₁ (by rw [ft]; exact lX.members_characters_of_onUnramifiedLines hu') mR'
  have m₂ : MembersAreCharactersWithValue _ u ζ ((isobaricFamily D₂).fin x) := mul_one (ζ : ℂ) ▸ mbr_mul_of_tensor H e₂ mR (by rw [ft]; exact lZ.members_characters_of_onUnramifiedLines hu')
  have m₃ := mbr_mul_of_tensor H e₃ mR mR'
  have pC : (isobaricFamily (twI η (twI η B) + (D₁ + D₂ + D₃))).fin x =
      (isobaricFamily B).fin x + ((isobaricFamily D₁).fin x + (isobaricFamily D₂).fin x + (isobaricFamily D₃).fin x) := by simp only [fin_add, ft]
  have ab : ∀ w, und h w = und h x ∨ und h w = AutomorphicTensorProduct.cv (und h x) → SplitIn h (und h w) → AbP ((isobaricFamily (A + A')).fin (und h w)) :=
    fun w hw s => by
      obtain ⟨s, o, hs, r⟩ := down gal w s
      have K := fun φ => (((hR _ _ s o φ 0).2.2.2 hs).2.1).1
      rw [fin_add]
      exact abelianParameter_add (K _ (r _ _ fA ▸ abA w fun y hy => hX y (hy ▸ hw))) (K _ (r _ _ fA' ▸ abA' w fun y hy => hZ y (hy ▸ hw)))
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ h (AutomorphicTensorProduct.cv (und h x))
  obtain ⟨s, o, hs, r⟩ := down gal x sp
  have K := fun φ ψ => hR _ _ s o φ ψ
  have M := (hTQ k bk A A' C (und h x) uA uA' wC (ab x (.inl rfl) sp) (hw ▸ ab w (.inr hw) (hw ▸ sp'))).2 hTL (by
    refine ((K _ 0).2.2.2 hs).2.2.1 ?_
    rw [← r _ _ fC, pC]
    refine ramifiedSupportIndependent_of_order lB hu' (m₁.add m₂) m₃ (le_of_eq ?_) ((Nat.le_add_right _ 2).trans_lt ho)
    refine Nat.cast_injective (R := ℂ) ?_
    rw [card_sup (abelianParameter_add (lB.members_characters_of_onUnramifiedLines hu').abP (abelianParameter_add (m₁.add m₂).abP m₃.abP)), ← pC, ← wS_finite_place_eq, w_one H _ m, rC', rC, rA, rA'])
  intro θ
  have M := M θ
  rw [← (K _ 0).1 θ, ← (K (unramifiedLinePart ((isobaricFamily C).fin _)) 0).1 θ, ← ((K _ 0).2.2.2 hs).1, ← ((K _ 0).2.2.2 hs).1, (K _ _).2.1,
    ← r _ _ fA, ← r _ _ fA', ← r _ _ fC, pC, fin_add, fin_add, ft, ft] at M
  simp only [tensorParameter_add, add_tensorParameter, unramifiedLinePart_add, lB.unramifiedLinePart_eq_self, (lX.tensor₈ lZ).unramifiedLinePart_eq_self, m₁.unramifiedLinePart_eq_zero hu' z1, m₂.unramifiedLinePart_eq_zero hu' z1, m₃.unramifiedLinePart_eq_zero hu' z2,
    (mR.tensor₇ mR').unramifiedLinePart_eq_zero hu' z2, (mR.tensor₇ (lZ.members_characters_of_onUnramifiedLines hu')).unramifiedLinePart_eq_zero hu' (by simpa using z1),
    ((lX.members_characters_of_onUnramifiedLines hu').tensor₇ mR').unramifiedLinePart_eq_zero hu' (by simpa using z1), add_zero] at M
  exact M
end AdmissibleField
end
end
section
open NumberField IsDedekindDomain SolubleTowers
noncomputable section
namespace AdmissibleField
namespace AdmissibleKernelField

theorem closure_of_adm (K : Type) [Field K] [NumberField K] (h : AdmissibleFieldTheorem.Adm K) :
    SolubleClosure (maximalRealSubfield K) K := by
  have fdK : FiniteDimensional (maximalRealSubfield K) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have nfR : NumberField (maximalRealSubfield K) := inferInstance
  have fdT : FiniteDimensional (maximalRealSubfield K)
      (IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K)) :=
    normalClosure.is_finiteDimensional _ _ _
  have nfT : NumberField
      (IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K)) :=
    NumberField.of_module_finite (maximalRealSubfield K) _
  have gT : IsGalois (maximalRealSubfield K)
      (IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K)) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  exact ⟨_, inferInstance, nfT, inferInstance, gT, h,
    ⟨(IsScalarTower.toAlgHom (maximalRealSubfield K) K (AlgebraicClosure K)).codRestrict
      (IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K)).toSubalgebra
      fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩⟩⟩

theorem adm (hC : CheckFields) (K : Type) [Field K] [NumberField K] (h : AdmissibleFieldTheorem.Adm K) : Admissible K :=
  (hC.2.2.2 K).2 (closure_of_adm K h)

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem fd_fixed (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) (hc : Continuous ρ) :
    FiniteDimensional K (IntermediateField.fixedField ρ.ker) := by
  obtain ⟨E, fd, hE⟩ := ArtinSatoTate.Ok.finLev_of_cont ρ hc
  have hle : IntermediateField.fixedField ρ.ker ≤ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact IntermediateField.fixedField_antitone fun σ hσ => hE σ hσ
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).toRingHom.injective

theorem fix_ker (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) (hc : Continuous ρ)
    (σ : Gal(AlgebraicClosure K/K))
    (hσ : ∀ x : IntermediateField.fixedField ρ.ker, σ x = x) : ρ σ = 1 := by
  have hcl : IsClosed (ρ.ker : Set Gal(AlgebraicClosure K/K)) := by
    have : (ρ.ker : Set Gal(AlgebraicClosure K/K)) = ρ ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]
    exact isClosed_singleton.preimage hc
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨ρ.ker, hcl⟩ : ClosedSubgroup _)
  have m : σ ∈ (IntermediateField.fixedField ρ.ker).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hσ ⟨x, hx⟩
  rw [e] at m
  exact m

end AdmissibleKernelField
end AdmissibleField
end
end
section
open NumberField IsDedekindDomain SolubleTowers
noncomputable section
namespace AdmissibleField
namespace AdmissibleKernelField

theorem adm_kernel (hC : CheckFields) {K : Type} [Field K] [NumberField K] {N : ℕ}
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) (hc : Continuous ρ)
    (hM : AdmissibleFieldTheorem.Adm (IntermediateField.fixedField ρ.ker)) : AdmKernel K N ρ := by
  have fd := fd_fixed ρ hc
  have nf : NumberField (IntermediateField.fixedField ρ.ker) := NumberField.of_module_finite K _
  exact ⟨IntermediateField.fixedField ρ.ker, inferInstance, nf, inferInstance,
    (IntermediateField.fixedField ρ.ker).val, adm hC _ hM, fun σ hσ => fix_ker ρ hc σ hσ⟩

end AdmissibleKernelField

theorem admissibleFieldTheorem_of_functoriality (hC : CheckFields) (h : TransfersOverAdmissibleFields) : AdmissibleFieldTheorem.Thm := by
  intro K _ _ hK
  obtain ⟨h2, hT, hR, h3, -, h4, hAr⟩ := h K (AdmissibleKernelField.adm hC K hK)
  refine ⟨fun K' _ _ _ hK' => hT K' (AdmissibleKernelField.adm hC K' hK'), ⟨h2, h3, h4⟩,
    fun f hf => hR f (Or.inl hf), ?_⟩
  intro N ρ hc hi hM
  obtain ⟨⟨f, hn, hS, -⟩, hL⟩ := hAr N ρ hc hi (AdmissibleKernelField.adm_kernel hC ρ hc hM)
  exact ⟨⟨f, hn, fun v Φ hI => hS v Φ.P Φ.σ Φ.prime Φ.lies.over.symm hI Φ.frob⟩, hL⟩

end AdmissibleField
end
end
section
namespace AdmissibleField

theorem admissibleFieldTheorem_of_mainTheorem (h : TransfersOverAdmissibleFields) : AdmissibleFieldTheorem.Thm := admissibleFieldTheorem_of_functoriality SolubleGaloisTower.checkFields h

end AdmissibleField
end
section
namespace AdmissibleField.AdmissibleFieldTransfers
open AdmissibleField.In
variable (H : Prerequisites₂)
include H
theorem dominance_on_unramified_lines : DominanceOverSolubleExtension := dominanceOverSolubleExtension_holds H (tensor_dominance_unramified_lines H) (tensor_products_of_sums H) (prescribedCharacterExists_of_prerequisites H) parameterRestrictionLaws_holds (lift H) (exactRestriction_holds H) (t3A H) (weakTensorProductsExist_holds H)
theorem theoremD : TransfersOverAdmissibleFields := functorialityOverAdmissibleFields_holds H (dominance_on_unramified_lines H)
theorem tensorExactOfMonodromyZero_holds₃ : TensorExactOfMonodromyZero := clause2x H (dominance_on_unramified_lines H)
theorem dominance : TensorDominanceAdmissible := domAll H (dominance_on_unramified_lines H)
theorem oneFinite : TemperedOfOneFinitePlace := oneFin H (dominance_on_unramified_lines H)
theorem topInf (O : BaseFieldArchimedeanResults) : ComplexExponentBound := top_statement_of_exact_lifts H O (lift H) (exactA H ArchimedeanWeilGroup.infAll)
end AdmissibleField.AdmissibleFieldTransfers
end
