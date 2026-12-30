import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicTensorProduct AutomorphicTensorProduct.Sl
theorem symPowWeights_succ_left (a b : ℂ) (j : ℕ) : TensorProductLocalParameters.hsym a b (j + 1) = a ^ (j + 1) ::ₘ (TensorProductLocalParameters.hsym a b j).map (b * ·) := by
  have e : Multiset.range (j + 1 + 1) = 0 ::ₘ (Multiset.range (j + 1)).map Nat.succ := by
    show ((List.range (j + 1 + 1) : List ℕ) : Multiset ℕ) = _
    rw [List.range_succ_eq_map]; rfl
  simp only [TensorProductLocalParameters.hsym, Finset.range_val, e, Multiset.map_cons, Multiset.map_map, Function.comp]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_eq_add_one, Nat.add_sub_add_right, pow_succ]
  congr 1
  exact Multiset.map_congr rfl fun i _ => by ring
theorem symPowWeights_succ_right (a b : ℂ) (j : ℕ) : TensorProductLocalParameters.hsym a b (j + 1) = b ^ (j + 1) ::ₘ (TensorProductLocalParameters.hsym a b j).map (a * ·) := by
  simp only [TensorProductLocalParameters.hsym, Finset.range_val, Multiset.range_succ (j + 1), Multiset.map_cons, Multiset.map_map, Function.comp]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Multiset.map_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by
    have := Multiset.mem_range.1 hi; omega
  rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ]; ring
theorem tens_pair (a b : ℂ) (h : Multiset ℂ) : tens {a, b} h = h.map (a * ·) + h.map (b * ·) := by
  simp [tens, Multiset.insert_eq_cons]
theorem clebschGordan_tens_hsym (a b : ℂ) (j : ℕ) :
    tens {a, b} (TensorProductLocalParameters.hsym a b (j + 1)) = TensorProductLocalParameters.hsym a b (j + 2) + (TensorProductLocalParameters.hsym a b j).map (· * (a * b)) := by
  rw [tens_pair, symPowWeights_succ_left a b (j + 1)]
  conv_lhs => rw [show (TensorProductLocalParameters.hsym a b (j + 1)).map (a * ·) = a * a ^ (j + 1) ::ₘ (TensorProductLocalParameters.hsym a b j).map (· * (a * b)) by
    rw [symPowWeights_succ_left, Multiset.map_cons, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp]; ring]
  rw [Multiset.cons_add, Multiset.cons_add, ← pow_succ' a (j + 1), add_comm (Multiset.map (· * (a * b)) (TensorProductLocalParameters.hsym a b j))]
theorem finsupp_sum_eq_sum_map_toMultiset {R : Type} (f : R →₀ ℕ) (g : R → ℕ) :
    f.sum (fun ρ n => n * g ρ) = ((Finsupp.toMultiset f).map g).sum := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' a b =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), a, b, map_add, Multiset.map_add, Multiset.sum_add]
  | single a n =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul]; simp
theorem toMultiset_finsupp_sum_smul {R : Type} (f : R →₀ ℕ) (N : R → R →₀ ℕ) :
    Finsupp.toMultiset (f.sum fun ρ c => c • N ρ) = (Finsupp.toMultiset f).bind fun ρ => Finsupp.toMultiset (N ρ) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' a b =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), map_add, a, b, map_add, Multiset.add_bind]
  | single a n =>
    rw [Finsupp.sum_single_index (by simp), map_nsmul, Finsupp.toMultiset_single]
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, Multiset.add_bind, ← ih]; simp
theorem tens_inv (s t : Multiset ℂ) : (tens s t).map (·⁻¹) = tens (s.map (·⁻¹)) (t.map (·⁻¹)) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_inv]
theorem tens_sing (s : Multiset ℂ) (c : ℂ) : s.map (· * c) = tens s {c} := by
  simp [tens, Multiset.bind_singleton]
theorem sym_id {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (t t' : Multiset ℂ) :
    tens (tens {a, b} t) (t'.map (·⁻¹)) = tens ((tens {a, b} t').map (·⁻¹)) (t.map (· * (a * b))) := by
  have e : tens (({a, b} : Multiset ℂ).map (·⁻¹)) {a * b} = {a, b} := by
    rw [← tens_sing]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [show a⁻¹ * (a * b) = b by field_simp, show b⁻¹ * (a * b) = a by field_simp]
    exact Multiset.pair_comm b a
  rw [tens_inv, tens_sing t, tens_assoc (({a, b} : Multiset ℂ).map (·⁻¹)), tens_assoc {a, b}, ← tens_assoc (Multiset.map _ t') t,
    tens_comm (tens (Multiset.map _ t') t), ← tens_assoc _ {a * b}, e, tens_comm (Multiset.map _ t') t]
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem sat_ne (I : In) (π : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) {α : ℂ} (h : α ∈ sat (π.f.loc v)) : α ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨-, Z, hZ, -⟩ := hs s
  rw [hZ] at h
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 h
  rw [Complex.cpow_def_of_ne_zero (BaseChangeAndInduction.LocalBaseChange₃.qne v)]
  exact Complex.exp_ne_zero _
theorem sph_tw (I : In) (π : CF k) (u : π.f.Unitary) (η : Hecke k) {v : AutomorphicTensorProduct.Pl k} {t : ℂ} (h : lch η v = nu _ t)
    (s : (π.f.loc v).Sph) : ((π.f.tw η).loc v).Sph ∧
      sat ((π.f.tw η).loc v) = (sat (π.f.loc v)).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t)) := by
  obtain ⟨-, -, -, d, -, -, -, ht, -, hs, -, -, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨-, Z, hZ, hp⟩ := hs s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hz, -, -⟩ := I.glob k π.rk (π.f.tw η) v π.2
  obtain ⟨b, -⟩ := (I.exp k π.rk π.f v π.2 u).1 s
  have sm : ∀ z ∈ Z, |z.re| < 1 / 2 := fun z hzZ => by
    have m : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) ∈ sat (π.f.loc v) := by
      rw [hZ]; exact Multiset.mem_map_of_mem _ hzZ
    exact re_small (b _ m).1 (b _ m).2
  have dp : 0 < dm (localComponentClass π.f v) := by rw [d]; exact π.2
  have e : supp (localComponentClass (π.f.tw η) v) = (Z.map (t + ·)).map fun z => ch (nu _ z) := by
    rw [(ht η).1, show lch η v = nu _ t from h, supp_tw (nu_cont t) dp, hp, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [twist_charClass, nu_add]
  have sp : ∀ z ∈ Z.map (t + ·), ∀ z' ∈ Z.map (t + ·), |(z - z').re| < 1 := fun z h1 z' h2 => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h1
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h2
    have := abs_lt.1 (sm a ha)
    have := abs_lt.1 (sm c hc)
    simp only [Complex.sub_re, Complex.add_re]
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨s', e'⟩ := hz _ e sp
  refine ⟨s', e'.trans ?_⟩
  rw [hZ, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  rw [neg_add, Complex.cpow_add _ _ (BaseChangeAndInduction.LocalBaseChange₃.qne v), mul_comm]
abbrev om (P : CF k) : Hecke k := BaseChangeAndInduction.LocalBaseChange₃.om1 P
theorem UH_om_of_unitary {P : CF k} (hu : P.f.Unitary) : UH (om P) := by
  have hω : P.f.IsCC (om P) := P.f.exists_cc.choose_spec
  obtain ⟨s, s0, hs⟩ := hu
  obtain ⟨φ, hφ, g, h0⟩ := P.f.exists_ne
  have h1 := hs φ hφ 1 g
  rw [hω φ hφ] at h1
  have h3 : ((om P).χ (aI 1) : ℂ) = Complex.exp s := by
    have := mul_right_cancel₀ h0 h1
    simpa using this
  exact (Hecke.unitary_iff (om P)).1 (Hecke.unitary_of (om P) (by rw [h3, Complex.norm_exp]; simp [s0]))
theorem centralCharacter_spherical (I : In) (P : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (P.f.loc v).Sph) : ∃ t : ℂ, lch (om P) v = nu _ t ∧
    ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = (sat (P.f.loc v)).prod := by
  obtain ⟨t, h, e⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph I.glob P v s
  exact ⟨t, (BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar P v).trans h, e⟩
theorem rank_one (P : CF k) : rank {P} = P.rk := by simp [rank]
theorem sat_pair (I : In) {P : CF k} (h2 : P.rk = 2) {v : AutomorphicTensorProduct.Pl k} (s : (P.f.loc v).Sph) :
    ∃ a b, sat (P.f.loc v) = {a, b} := by
  have c := card_isobaricSatake_of_spherical I (A := {P}) (v := v) (isobaric_spherical_singleton_iff.2 s)
  rw [isobaric_satake_singleton, rank_one] at c
  exact Multiset.card_eq_two.1 (c.trans h2)
abbrev RR (k : Fld) [NumberField k] : Type := {ρ : CF k // ρ.f.Unitary ∧ IsTemperedAlmostEverywhere₃ {ρ}}
def twC (η : Hecke k) (ρ : CF k) : CF k := cf (ρ.f.tw η) ρ.2
theorem twist_isTemperedAlmostEverywhere (I : In) {η : Hecke k} (hη : UH η) {ρ : CF k} (h : IsTemperedAlmostEverywhere₃ {ρ}) : IsTemperedAlmostEverywhere₃ {twC η ρ} := by
  filter_upwards [h, sph_ev I {twC η ρ}] with v a s'
  refine ⟨s', fun α hα => ?_⟩
  rw [isobaric_satake_singleton] at hα
  have s1 := isobaric_spherical_singleton_iff.1 a.1
  have s2 := isobaric_spherical_singleton_iff.1 s'
  have e : sat ((twC η ρ).f.loc v) = _ := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob ρ.f ρ.2 η s1 s2
  rw [e] at hα
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
  rw [norm_mul, a.2 β (by rw [isobaric_satake_singleton]; exact hβ), one_mul]
  exact norm_localCharacter_eq_one hη v _
def twR (I : In) (η : Hecke k) (hη : UH η) (ρ : RR k) : RR k :=
  ⟨twC η ρ.1, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ η hη ρ.2.1, twist_isTemperedAlmostEverywhere I hη ρ.2.2⟩
theorem twist_twist_of_mul_eq_one (η η' : Hecke k) (h : ∀ x, (η.mul η').χ x = 1) (ρ : CF k) : twC η' (twC η ρ) = ρ := by
  show cf ((ρ.f.tw η).tw η') ρ.2 = ρ
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.tw_mul, Cusp.tw_triv ρ.f h]; rfl
def twE (I : In) (η : Hecke k) (hη : UH η) : RR k ≃ RR k where
  toFun := twR I η hη
  invFun := twR I (η.pow (-1)) (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_pow hη _)
  left_inv ρ := Subtype.ext (twist_twist_of_mul_eq_one _ _ (fun x => by simp [Hecke.mul, Hecke.pow]) ρ.1)
  right_inv ρ := Subtype.ext (twist_twist_of_mul_eq_one _ _ (fun x => by simp [Hecke.mul, Hecke.pow]) ρ.1)
variable [IsCMField k]
theorem eventually_cofinite_conjPlace₂ {p : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ v in cofinite, p (cv v) :=
  Filter.eventually_cofinite.2 ((Filter.eventually_cofinite.1 h).preimage (f := cv)
    (Function.LeftInverse.injective conjPlace_conjPlace₂).injOn)
theorem eventually_goodPlace (I : In) (A : Isob k) : ∀ᶠ v in cofinite, Gd A v := (sph_ev I A).and (eventually_cofinite_conjPlace₂ (sph_ev I A))
theorem ex_place {p : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ v, p v := by
  obtain ⟨v, -, hv⟩ := ((split_infinite k).sdiff (Filter.eventually_cofinite.1 h)).nonempty
  exact ⟨v, by simpa using hv⟩
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem unit_s {x : CF k} (h : x.f.Unitary) : AutomorphicTensorProduct.Unit {x} := fun π e => by
  obtain rfl := Multiset.mem_singleton.1 e; exact h
theorem innerProduct_singleton_eq_count₄ (X : Isob k) (c : CF k) : ipI X {c} = X.count c := by
  rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm]; simp [ipI]
theorem sym_core (hP : PoleOrderAtOneComparison) {X Y : Isob k} {c d : CF k} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) (uc : c.f.Unitary)
    (ud : d.f.Unitary) (h : ∀ᶠ v in cofinite, tens (satI X v) (satI {BaseChangeAndInduction.UnitarityOfLifts.D c} v) = tens (satI (Y.map BaseChangeAndInduction.UnitarityOfLifts.D) v) (satI {d} v)) :
    X.count c = Y.count d := by
  have uY' := BaseChangeAndInduction.UnitarityOfLifts.unit_D Y uY
  have uDc : AutomorphicTensorProduct.Unit {BaseChangeAndInduction.UnitarityOfLifts.D c} := unit_s uc.dual
  have ud' := unit_s ud
  have e := hP k _ _ (BaseChangeAndInduction.UnitarityOfLifts.fam X {BaseChangeAndInduction.UnitarityOfLifts.D c} uX uDc) (BaseChangeAndInduction.UnitarityOfLifts.fam (Y.map BaseChangeAndInduction.UnitarityOfLifts.D) {d} uY' ud')
    (h.mono fun v hv => by rw [BaseChangeAndInduction.UnitarityOfLifts.fam_eul, BaseChangeAndInduction.UnitarityOfLifts.fam_eul, hv])
  beta_reduce at e
  rw [BaseChangeAndInduction.UnitarityOfLifts.fam_card, BaseChangeAndInduction.UnitarityOfLifts.fam_card] at e
  have e1 : BaseChangeAndInduction.UnitarityOfLifts.N X {BaseChangeAndInduction.UnitarityOfLifts.D c} = ipI X {c} := by rw [← BaseChangeAndInduction.UnitarityOfLifts.N_dual, Multiset.map_singleton]
  have e2 : BaseChangeAndInduction.UnitarityOfLifts.N (Y.map BaseChangeAndInduction.UnitarityOfLifts.D) {d} = ipI (Y.map BaseChangeAndInduction.UnitarityOfLifts.D) {BaseChangeAndInduction.UnitarityOfLifts.D d} := by
    rw [← BaseChangeAndInduction.UnitarityOfLifts.N_dual, Multiset.map_singleton, BaseChangeAndInduction.UnitarityOfLifts.D_D]
  rw [e1, e2, innerProduct_singleton_eq_count₄, innerProduct_singleton_eq_count₄] at e
  rwa [Multiset.count_map_eq_count' _ _ (fun _ _ h => BaseChangeAndInduction.UnitarityOfLifts.D_inj.1 h)] at e
theorem satake_map_dual (I : In) {Y : Isob k} (uY : AutomorphicTensorProduct.Unit Y) {v : AutomorphicTensorProduct.Pl k} (s : SphI Y v) :
    satI (Y.map BaseChangeAndInduction.UnitarityOfLifts.D) v = (satI Y v).map (·⁻¹) := by
  simp only [satI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => (sat_dual I.glob I.exp π.2 (uY π m) (s π m)).2
theorem unit_val (M : Multiset (RR k)) : AutomorphicTensorProduct.Unit (M.map Subtype.val) := fun π m => by
  obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 m; exact ρ.2.1
variable [IsCMField k]
theorem isobaric_spherical_add_iff {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} : SphI (X + Z) v ↔ SphI X v ∧ SphI Z v := by
  simp only [SphI, Multiset.mem_add]
  exact ⟨fun h => ⟨fun π m => h π (.inl m), fun π m => h π (.inr m)⟩, fun h π m => m.elim (h.1 π) (h.2 π)⟩
theorem tensorAtGoodPlaces_of_satakeTensor {X Z B : Isob k} (h : AutomorphicTensorProduct.IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X Z B) : IsTensorAtGoodPlaces X Z B :=
  ⟨h.1, fun v hX hZ =>
    have a := h.2.1 v (isobaric_spherical_add_iff.2 ⟨hX.2, hZ.2⟩) hX.1 hZ.1
    have c := h.2.1 (cv v) (by show SphI (X + Z) (cv (cv v)); rw [conjPlace_conjPlace₂]; exact isobaric_spherical_add_iff.2 ⟨hX.1, hZ.1⟩) hX.2 hZ.2
    ⟨⟨a.1, c.1⟩, a.2⟩⟩
theorem weakTensor_of_isTensorAtGoodPlaces₂ (I : In) {X Z B : Isob k} (h : IsTensorAtGoodPlaces X Z B) : IsWeakTensorProduct₂ X Z B := by
  filter_upwards [eventually_goodPlace I X, eventually_goodPlace I Z] with v a b using (h.2 v a b).2
theorem unitaryPrincipalSeries_support_of_tempered (I : In) {ρ : CF k} {v : AutomorphicTensorProduct.Pl k} (h : Tp {ρ} v) : AllUnitaryChars (isobaricSupport {ρ} v) := by
  rw [support_singleton_eq_local_support]
  exact unitarySupport_of_satake_norm_one I.glob ρ.2 (isobaric_spherical_singleton_iff.1 h.1) fun α m => h.2 α (by rw [isobaric_satake_singleton]; exact m)
theorem exists_tempered_isTensorAtGoodPlaces (I : In) (t : AutomorphicTensorProduct.T1) (hb : Base k) {X Z : CF k} (uX : X.f.Unitary) (uZ : Z.f.Unitary) (hX : IsTemperedAlmostEverywhere₃ {X})
    (hZ : IsTemperedAlmostEverywhere₃ {Z}) : ∃ B : Isob k, IsTensorAtGoodPlaces {X} {Z} B ∧ AutomorphicTensorProduct.Unit B ∧ ∀ b ∈ B, IsTemperedAlmostEverywhere₃ {b} := by
  obtain ⟨B, hB⟩ := t k {X} {Z} hb (unit_s uX) (unit_s uZ)
  have H := tensorAtGoodPlaces_of_satakeTensor hB
  obtain ⟨u, hu⟩ := ex_place (hX.and hZ)
  refine ⟨B, H, (b70 I k u {X} {Z} B (unit_s uX) (unit_s uZ) (unitaryPrincipalSeries_support_of_tempered I hu.1) (unitaryPrincipalSeries_support_of_tempered I hu.2) (weakTensor_of_isTensorAtGoodPlaces₂ I H)).1, fun b m => ?_⟩
  filter_upwards [hX, hZ, eventually_goodPlace I {X}, eventually_goodPlace I {Z}] with v a c g g'
  obtain ⟨h1, h2⟩ := H.2 v g g'
  refine ⟨isobaric_spherical_singleton_iff.2 (h1.1 b m), fun α hα => ?_⟩
  rw [isobaric_satake_singleton] at hα
  have m' : α ∈ satI B v := Multiset.mem_bind.2 ⟨b, m, hα⟩
  rw [h2] at m'
  obtain ⟨x, hx, m'⟩ := Multiset.mem_bind.1 m'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m'
  rw [norm_mul, a.2 x hx, c.2 y hy, one_mul]
theorem exists_isTensorAtGoodPlaces_map_val (I : In) (t : AutomorphicTensorProduct.T1) (hb : Base k) {P : CF k} (uP : P.f.Unitary) (hP : IsTemperedAlmostEverywhere₃ {P}) (ρ : RR k) :
    ∃ M : Multiset (RR k), IsTensorAtGoodPlaces {P} {ρ.1} (M.map Subtype.val) := by
  obtain ⟨B, h1, h2, h3⟩ := exists_tempered_isTensorAtGoodPlaces I t hb uP ρ.2.1 hP ρ.2.2
  refine ⟨B.attach.map fun b => ⟨b.1, h2 _ b.2, h3 _ b.2⟩, ?_⟩
  rwa [Multiset.map_map, show Multiset.map (Subtype.val ∘ fun b : {x // x ∈ B} => (⟨b.1, h2 _ b.2, h3 _ b.2⟩ : RR k)) B.attach = B from
    Multiset.attach_map_val B]
theorem sym_R (I : In) {P : CF k} (h2 : P.rk = 2) (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, IsTensorAtGoodPlaces {P} {ρ.1} ((M ρ).map Subtype.val)) (ρ ρ' : RR k) :
    (M ρ).count ρ' = (M ρ').count (twE I (om P) (UH_om_of_unitary uP) ρ) := by
  have e := sym_core (BaseChangeAndInduction.poleOrderAtOneComparison_of_partial I.part I.glob) (X := (M ρ).map Subtype.val) (Y := (M ρ').map Subtype.val) (c := ρ'.1)
    (d := (twE I (om P) (UH_om_of_unitary uP) ρ).1) (unit_val _) (unit_val _) ρ'.2.1 (twE I (om P) (UH_om_of_unitary uP) ρ).2.1 ?_
  · rwa [Multiset.count_map_eq_count' _ _ Subtype.val_injective, Multiset.count_map_eq_count' _ _ Subtype.val_injective] at e
  filter_upwards [eventually_goodPlace I {P}, eventually_goodPlace I {ρ.1}, eventually_goodPlace I {ρ'.1}] with v gP g1 g2
  have sP := isobaric_spherical_singleton_iff.1 gP.1
  obtain ⟨a, b, hab⟩ := sat_pair I h2 sP
  obtain ⟨t, ht, hq⟩ := centralCharacter_spherical I P sP
  have a0 : a ≠ 0 := sat_ne I P sP (by rw [hab]; simp)
  have b0 : b ≠ 0 := sat_ne I P sP (by rw [hab]; simp)
  have hq' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by rw [hq, hab]; simp [Multiset.insert_eq_cons]
  obtain ⟨hG1, e1⟩ := (hM ρ).2 v gP g1
  obtain ⟨hG2, e2⟩ := (hM ρ').2 v gP g2
  have d1 : satI {BaseChangeAndInduction.UnitarityOfLifts.D ρ'.1} v = (sat (ρ'.1.f.loc v)).map (·⁻¹) := by
    rw [isobaric_satake_singleton]; exact (sat_dual I.glob I.exp ρ'.1.2 ρ'.2.1 (isobaric_spherical_singleton_iff.1 g2.1)).2
  have d2 := satake_map_dual I (unit_val (M ρ')) hG2.1
  have d3 : satI {(twE I (om P) (UH_om_of_unitary uP) ρ).1} v = (sat (ρ.1.f.loc v)).map (· * (a * b)) := by
    rw [isobaric_satake_singleton, ← hq']; exact (sph_tw I ρ.1 ρ.2.1 (om P) ht (isobaric_spherical_singleton_iff.1 g1.1)).2
  rw [e1, d1, d2, e2, d3, isobaric_satake_singleton, isobaric_satake_singleton, isobaric_satake_singleton, hab]
  exact sym_id a0 b0 _ _
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
def trivialCharacterMember (I : In) : RR k := ⟨cf (Hecke.one k).cusp one_pos, AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one, .of_forall fun v =>
  ⟨isobaric_spherical_singleton_iff.2 (one_sat I.glob v).1, fun α h => by
    rw [isobaric_satake_singleton] at h
    have e : sat (((cf (Hecke.one k).cusp one_pos : CF k)).f.loc v) = {1} := (one_sat I.glob v).2
    rw [e, Multiset.mem_singleton] at h
    rw [h, norm_one]⟩⟩
variable [IsCMField k]
theorem goodPlace_conjPlace {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : Gd X v) : Gd X (cv v) := ⟨h.2, by rw [conjPlace_conjPlace₂]; exact h.1⟩
theorem goodPlace_trivialCharacter (I : In) (v : AutomorphicTensorProduct.Pl k) : Gd {(trivialCharacterMember I : RR k).1} v :=
  ⟨isobaric_spherical_singleton_iff.2 (one_sat I.glob v).1, isobaric_spherical_singleton_iff.2 (one_sat I.glob (cv v)).1⟩
def HasSymmetricPowerParameters (P : CF k) (W : ℕ → Multiset (RR k)) (j : ℕ) : Prop := (∀ v, Gd {P} v → ∀ ρ ∈ W j, (ρ.1.f.loc v).Sph) ∧
  ∀ v a b, Gd {P} v → sat (P.f.loc v) = {a, b} → satI ((W j).map Subtype.val) v = TensorProductLocalParameters.hsym a b j
theorem satake_map_val (W : Multiset (RR k)) (v : AutomorphicTensorProduct.Pl k) : satI (W.map Subtype.val) v = W.bind fun ρ => sat (ρ.1.f.loc v) := by
  simp [satI, Multiset.bind_map]
theorem isobaric_satake_bind {ι : Type} (A : Multiset ι) (f : ι → Isob k) (w : AutomorphicTensorProduct.Pl k) : satI (A.bind f) w = A.bind fun ρ => satI (f ρ) w := by
  simp [satI, Multiset.bind_assoc]
theorem satake_add_isobaric (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem q_zero (I : In) {P : CF k} {W : ℕ → Multiset (RR k)} (h0 : W 0 = {trivialCharacterMember I}) : HasSymmetricPowerParameters P W 0 := by
  refine ⟨fun v _ ρ m => ?_, fun v a b _ _ => ?_⟩
  · rw [h0, Multiset.mem_singleton] at m
    subst m; exact (one_sat I.glob v).1
  · rw [h0, Multiset.map_singleton, isobaric_satake_singleton]
    exact (one_sat I.glob v).2.trans (by simp [TensorProductLocalParameters.hsym])
theorem q_one {P : CF k} {W : ℕ → Multiset (RR k)} (h1 : (W 1).map Subtype.val = {P}) : HasSymmetricPowerParameters P W 1 := by
  refine ⟨fun v g ρ m => ?_, fun v a b _ hab => ?_⟩
  · have m' := Multiset.mem_map_of_mem Subtype.val m
    rw [h1, Multiset.mem_singleton] at m'
    rw [m']; exact isobaric_spherical_singleton_iff.1 g.1
  · rw [h1, isobaric_satake_singleton, hab, symPowWeights_succ_left]
    simp [TensorProductLocalParameters.hsym, Multiset.insert_eq_cons]
theorem q_step (I : In) {P : CF k} (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, IsTensorAtGoodPlaces {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)} {j : ℕ}
    (hr : (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (qa : HasSymmetricPowerParameters P W j) (qb : HasSymmetricPowerParameters P W (j + 1)) :
    HasSymmetricPowerParameters P W (j + 2) := by
  have gρ : ∀ v, Gd {P} v → ∀ ρ ∈ W (j + 1), Gd {ρ.1} v := fun v g ρ hρ =>
    ⟨isobaric_spherical_singleton_iff.2 (qb.1 v g ρ hρ), isobaric_spherical_singleton_iff.2 (qb.1 (cv v) (goodPlace_conjPlace g) ρ hρ)⟩
  refine ⟨fun v g ρ' m => ?_, fun v a b g hab => ?_⟩
  · have m1 : ρ' ∈ (W (j + 1)).bind M := by rw [hr]; exact Multiset.mem_add.2 (.inl m)
    obtain ⟨ρ, hρ, m'⟩ := Multiset.mem_bind.1 m1
    exact ((hM ρ).2 v g (gρ v g ρ hρ)).1.1 ρ'.1 (Multiset.mem_map_of_mem _ m')
  · have sP := isobaric_spherical_singleton_iff.1 g.1
    obtain ⟨t, ht, hq⟩ := centralCharacter_spherical I P sP
    have hq' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by rw [hq, hab]; simp [Multiset.insert_eq_cons]
    have E1 : satI (((W (j + 1)).bind M).map Subtype.val) v = tens {a, b} (TensorProductLocalParameters.hsym a b (j + 1)) := by
      rw [← qb.2 v a b g hab, Multiset.map_bind, isobaric_satake_bind, satake_map_val, AutomorphicTensorProduct.Sl.tens_comm, AutomorphicTensorProduct.Sl.tens_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [((hM ρ).2 v g (gρ v g ρ hρ)).2, isobaric_satake_singleton, isobaric_satake_singleton, hab, AutomorphicTensorProduct.Sl.tens_comm]
    have E2 : satI (((W j).map (twE I (om P) (UH_om_of_unitary uP))).map Subtype.val) v = (TensorProductLocalParameters.hsym a b j).map (· * (a * b)) := by
      rw [← qa.2 v a b g hab, satake_map_val, satake_map_val, Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [← hq']
      exact (sph_tw I ρ.1 ρ.2.1 (om P) ht (qa.1 v g ρ hρ)).2
    rw [hr, Multiset.map_add, satake_add_isobaric, E2, clebschGordan_tens_hsym] at E1
    exact add_right_cancel E1
theorem q_all (I : In) {P : CF k} (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, IsTensorAtGoodPlaces {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)} (h0 : W 0 = {trivialCharacterMember I})
    (h1 : (W 1).map Subtype.val = {P})
    (hr : ∀ j, (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (j : ℕ) : HasSymmetricPowerParameters P W j := by
  have key : ∀ j, HasSymmetricPowerParameters P W j ∧ HasSymmetricPowerParameters P W (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨q_zero I h0, q_one h1⟩
    | succ j ih => exact ⟨ih.2, q_step I uP hM (hr j) ih.1 ih.2⟩
  exact (key j).1
theorem M_one (I : In) {P : CF k} (uP : P.f.Unitary) {B : Multiset (RR k)} (h : IsTensorAtGoodPlaces {P} {(trivialCharacterMember I : RR k).1} (B.map Subtype.val)) :
    B.map Subtype.val = {P} := by
  refine I.smo k _ _ (unit_val _) (unit_s uP) ?_
  filter_upwards [eventually_goodPlace I {P}] with v g
  have e : satI {(trivialCharacterMember I : RR k).1} v = {1} := by rw [isobaric_satake_singleton]; exact (one_sat I.glob v).2
  rw [(h.2 v g (goodPlace_trivialCharacter I v)).2, e, AutomorphicTensorProduct.Ar.tens_one]
theorem c4k (I : In) (t : AutomorphicTensorProduct.T1) (d3 : TemperedAlmostEverywhereRankThree) : TensorProductLocalParameters.C4k := by
  intro k _ _ hb π j u
  let P : CF k := cf π two_pos
  have uP : P.f.Unitary := u
  have hP : IsTemperedAlmostEverywhere₃ {P} := d3 k hb P uP (by show 2 ≤ 3; norm_num)
  choose M hM using exists_isTensorAtGoodPlaces_map_val I t hb uP hP
  have tm : ∀ ρ, Finsupp.toMultiset (Multiset.toFinsupp (M ρ)) = M ρ := fun ρ => Multiset.toFinsupp_toMultiset _
  obtain ⟨V, h0, h1, hr, hk⟩ := DirichletSeriesPositivity.main_symPower.{0} (RR k) (twE I (om P) (UH_om_of_unitary uP)) (fun ρ => Multiset.toFinsupp (M ρ))
    (fun ρ => ρ.1.rk) (trivialCharacterMember I) (fun ρ ρ' => by
      rw [Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]; exact sym_R I rfl uP hM ρ ρ') (fun ρ => ρ.1.2)
    (fun ρ => rfl) (fun ρ => by
      rw [finsupp_sum_eq_sum_map_toMultiset, tm]
      have e := (hM ρ).1
      rw [rank_one, rank_one] at e
      rw [← show rank ((M ρ).map Subtype.val) = ((M ρ).map fun ρ => ρ.1.rk).sum by simp [rank, Multiset.map_map], e]) rfl
  have h0W : Finsupp.toMultiset (V 0) = {trivialCharacterMember I} := by rw [h0, Finsupp.toMultiset_single, one_smul]
  have h1W : (Finsupp.toMultiset (V 1)).map Subtype.val = {P} := by
    rw [h1, tm]; exact M_one I uP (hM _)
  have hrW : ∀ j, (Finsupp.toMultiset (V (j + 1))).bind M =
      Finsupp.toMultiset (V (j + 2)) + (Finsupp.toMultiset (V j)).map (twE I (om P) (UH_om_of_unitary uP)) := fun j => by
    have e := congrArg Finsupp.toMultiset (hr j)
    rw [toMultiset_finsupp_sum_smul, map_add, ← Finsupp.toMultiset_map] at e
    simpa only [tm] using e
  have Q := q_all I uP hM (W := fun j => Finsupp.toMultiset (V j)) h0W h1W hrW j
  refine ⟨(Finsupp.toMultiset (V j)).map Subtype.val, unit_val _, ?_, fun v a b s1 s2 hab => ?_⟩
  · have e := hk j
    rw [finsupp_sum_eq_sum_map_toMultiset] at e
    rw [← e]; simp [rank, Multiset.map_map]
  · have g : Gd {P} v := ⟨isobaric_spherical_singleton_iff.2 s1, isobaric_spherical_singleton_iff.2 s2⟩
    refine ⟨fun x m => ?_, Q.2 v a b g hab⟩
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact Q.1 v g ρ hρ
end CMBaseChange
end
end
