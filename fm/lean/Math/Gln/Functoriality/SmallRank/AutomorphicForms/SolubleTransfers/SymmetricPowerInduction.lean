import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.TensorAtSplitPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.SymmetricPowerInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
def trivialTemperedCharacter (I : AutomorphicTensorProduct.In) : RR k := ⟨cf (Hecke.one k).cusp one_pos, AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one, .of_forall fun v =>
  ⟨isobaric_spherical_singleton_iff.2 (one_sat I.glob v).1, fun α h => by
    rw [isobaric_satake_singleton] at h
    have e : sat (((cf (Hecke.one k).cusp one_pos : CF k)).f.loc v) = {1} := (one_sat I.glob v).2
    rw [e, Multiset.mem_singleton] at h
    rw [h, norm_one]⟩⟩
theorem satake_map_val_eq_bind (W : Multiset (RR k)) (v : AutomorphicTensorProduct.Pl k) : satI (W.map Subtype.val) v = W.bind fun ρ => sat (ρ.1.f.loc v) := by
  simp [satI, Multiset.bind_map]
theorem satake_isobaric_bind {ι : Type} (A : Multiset ι) (f : ι → Isob k) (w : AutomorphicTensorProduct.Pl k) : satI (A.bind f) w = A.bind fun ρ => satI (f ρ) w := by
  simp [satI, Multiset.bind_assoc]
theorem satake_isobaric_add₂ (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem tempered_ae_of_weakTensor (I : AutomorphicTensorProduct.In) {X Z B : Isob k} (hX : CMBaseChange.IsTemperedAlmostEverywhere₃ X) (hZ : CMBaseChange.IsTemperedAlmostEverywhere₃ Z) (h : IsWeakTensorProduct₂ X Z B) (b : CF k) (m : b ∈ B) :
    CMBaseChange.IsTemperedAlmostEverywhere₃ {b} := by
  filter_upwards [hX, hZ, h, sph_ev I B] with v a c e s
  refine ⟨isobaric_spherical_singleton_iff.2 (s b m), fun α hα => ?_⟩
  rw [isobaric_satake_singleton] at hα
  have m' : α ∈ satI B v := Multiset.mem_bind.2 ⟨b, m, hα⟩
  rw [e] at m'
  obtain ⟨x, hx, m'⟩ := Multiset.mem_bind.1 m'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m'
  rw [norm_mul, a.2 x hx, c.2 y hy, one_mul]
theorem exists_tempered_weakTensor (I : AutomorphicTensorProduct.In) (hw : TPw k) {P : CF k} (uP : P.f.Unitary) (hP : CMBaseChange.IsTemperedAlmostEverywhere₃ {P}) (ρ : RR k) :
    ∃ M : Multiset (RR k), IsWeakTensorProduct₂ {P} {ρ.1} (M.map Subtype.val) := by
  obtain ⟨B, uB, H⟩ := hw {P} {ρ.1} (unit_s uP) (unit_s ρ.2.1) hP
  refine ⟨B.attach.map fun b => ⟨b.1, uB _ b.2, tempered_ae_of_weakTensor I hP ρ.2.2 H _ b.2⟩, ?_⟩
  rwa [Multiset.map_map, show Multiset.map (Subtype.val ∘ fun b : {x // x ∈ B} => (⟨b.1, uB _ b.2, tempered_ae_of_weakTensor I hP ρ.2.2 H _ b.2⟩ : RR k)) B.attach = B from
    Multiset.attach_map_val B]
theorem rank_weakTensor (I : AutomorphicTensorProduct.In) {X Z B : Isob k} (h : IsWeakTensorProduct₂ X Z B) : rank B = rank X * rank Z := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, a, b, c⟩ := (h.and ((sph_ev I X).and ((sph_ev I Z).and (sph_ev I B)))).exists
  have := congrArg Multiset.card e
  rwa [card_isobaricSatake_of_spherical I c, AutomorphicTensorProduct.card_tens, card_isobaricSatake_of_spherical I a, card_isobaricSatake_of_spherical I b] at this
theorem sym_W (I : AutomorphicTensorProduct.In) {P : CF k} (h2 : P.rk = 2) (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, IsWeakTensorProduct₂ {P} {ρ.1} ((M ρ).map Subtype.val)) (ρ ρ' : RR k) :
    (M ρ).count ρ' = (M ρ').count (twE I (om P) (UH_om_of_unitary uP) ρ) := by
  have e := sym_core (BaseChangeAndInduction.poleOrderAtOneComparison_of_partial I.part I.glob) (X := (M ρ).map Subtype.val) (Y := (M ρ').map Subtype.val) (c := ρ'.1)
    (d := (twE I (om P) (UH_om_of_unitary uP) ρ).1) (unit_val _) (unit_val _) ρ'.2.1 (twE I (om P) (UH_om_of_unitary uP) ρ).2.1 ?_
  · rwa [Multiset.count_map_eq_count' _ _ Subtype.val_injective, Multiset.count_map_eq_count' _ _ Subtype.val_injective] at e
  filter_upwards [sph_ev I {P}, sph_ev I {ρ.1}, sph_ev I {ρ'.1}, hM ρ, hM ρ', sph_ev I ((M ρ').map Subtype.val)] with v gP g1 g2 e1 e2 hG2
  have sP := isobaric_spherical_singleton_iff.1 gP
  obtain ⟨a, b, hab⟩ := sat_pair I h2 sP
  obtain ⟨t, ht, hq⟩ := centralCharacter_spherical I P sP
  have a0 : a ≠ 0 := sat_ne I P sP (by rw [hab]; simp)
  have b0 : b ≠ 0 := sat_ne I P sP (by rw [hab]; simp)
  have hq' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by rw [hq, hab]; simp [Multiset.insert_eq_cons]
  have d1 : satI {BaseChangeAndInduction.UnitarityOfLifts.D ρ'.1} v = (sat (ρ'.1.f.loc v)).map (·⁻¹) := by
    rw [isobaric_satake_singleton]; exact (sat_dual I.glob I.exp ρ'.1.2 ρ'.2.1 (isobaric_spherical_singleton_iff.1 g2)).2
  have d2 := satake_map_dual I (unit_val (M ρ')) hG2
  have d3 : satI {(twE I (om P) (UH_om_of_unitary uP) ρ).1} v = (sat (ρ.1.f.loc v)).map (· * (a * b)) := by
    rw [isobaric_satake_singleton, ← hq']; exact (sph_tw I ρ.1 ρ.2.1 (om P) ht (isobaric_spherical_singleton_iff.1 g1)).2
  rw [e1, d1, d2, e2, d3, isobaric_satake_singleton, isobaric_satake_singleton, isobaric_satake_singleton, hab]
  exact sym_id a0 b0 _ _
def HasSymmetricPowerParameters₂ (P : CF k) (W : ℕ → Multiset (RR k)) (j : ℕ) : Prop := (∀ v, (P.f.loc v).Sph → ∀ ρ ∈ W j, (ρ.1.f.loc v).Sph) ∧
  ∀ v a b, (P.f.loc v).Sph → sat (P.f.loc v) = {a, b} → satI ((W j).map Subtype.val) v = TensorProductLocalParameters.hsym a b j
theorem q_zero (I : AutomorphicTensorProduct.In) {P : CF k} {W : ℕ → Multiset (RR k)} (h0 : W 0 = {trivialTemperedCharacter I}) : HasSymmetricPowerParameters₂ P W 0 := by
  refine ⟨fun v _ ρ m => ?_, fun v a b _ _ => ?_⟩
  · rw [h0, Multiset.mem_singleton] at m
    subst m; exact (one_sat I.glob v).1
  · rw [h0, Multiset.map_singleton, isobaric_satake_singleton]
    exact (one_sat I.glob v).2.trans (by simp [TensorProductLocalParameters.hsym])
theorem q_one {P : CF k} {W : ℕ → Multiset (RR k)} (h1 : (W 1).map Subtype.val = {P}) : HasSymmetricPowerParameters₂ P W 1 := by
  refine ⟨fun v g ρ m => ?_, fun v a b _ hab => ?_⟩
  · have m' := Multiset.mem_map_of_mem Subtype.val m
    rw [h1, Multiset.mem_singleton] at m'
    rw [m']; exact g
  · rw [h1, isobaric_satake_singleton, hab, symPowWeights_succ_left]
    simp [TensorProductLocalParameters.hsym, Multiset.insert_eq_cons]
theorem q_step (I : AutomorphicTensorProduct.In) (ht : WXt) {P : CF k} (uP : P.f.Unitary) (hT : ∀ v, (P.f.loc v).Sph → CMBaseChange.Tp {P} v)
    {M : RR k → Multiset (RR k)} (hM : ∀ ρ, IsWeakTensorProduct₂ {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)} {j : ℕ}
    (hr : (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (qa : HasSymmetricPowerParameters₂ P W j) (qb : HasSymmetricPowerParameters₂ P W (j + 1)) :
    HasSymmetricPowerParameters₂ P W (j + 2) := by
  have X : ∀ v, (P.f.loc v).Sph → ∀ ρ ∈ W (j + 1), SphI ((M ρ).map Subtype.val) v ∧
      satI ((M ρ).map Subtype.val) v = tens (satI {P} v) (satI {ρ.1} v) := fun v g ρ hρ =>
    ht k {P} {ρ.1} _ v (unit_s uP) (unit_s ρ.2.1) (unit_val _) (hM ρ) (hT v g) (isobaric_spherical_singleton_iff.2 (qb.1 v g ρ hρ))
  refine ⟨fun v g ρ' m => ?_, fun v a b g hab => ?_⟩
  · have m1 : ρ' ∈ (W (j + 1)).bind M := by rw [hr]; exact Multiset.mem_add.2 (.inl m)
    obtain ⟨ρ, hρ, m'⟩ := Multiset.mem_bind.1 m1
    exact (X v g ρ hρ).1 ρ'.1 (Multiset.mem_map_of_mem _ m')
  · obtain ⟨t, ht', hq⟩ := centralCharacter_spherical I P g
    have hq' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by rw [hq, hab]; simp [Multiset.insert_eq_cons]
    have E1 : satI (((W (j + 1)).bind M).map Subtype.val) v = tens {a, b} (TensorProductLocalParameters.hsym a b (j + 1)) := by
      rw [← qb.2 v a b g hab, Multiset.map_bind, satake_isobaric_bind, satake_map_val_eq_bind, AutomorphicTensorProduct.Sl.tens_comm, AutomorphicTensorProduct.Sl.tens_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [(X v g ρ hρ).2, isobaric_satake_singleton, isobaric_satake_singleton, hab, AutomorphicTensorProduct.Sl.tens_comm]
    have E2 : satI (((W j).map (twE I (om P) (UH_om_of_unitary uP))).map Subtype.val) v = (TensorProductLocalParameters.hsym a b j).map (· * (a * b)) := by
      rw [← qa.2 v a b g hab, satake_map_val_eq_bind, satake_map_val_eq_bind, Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [← hq']
      exact (sph_tw I ρ.1 ρ.2.1 (om P) ht' (qa.1 v g ρ hρ)).2
    rw [hr, Multiset.map_add, satake_isobaric_add₂, E2, clebschGordan_tens_hsym] at E1
    exact add_right_cancel E1
theorem q_all (I : AutomorphicTensorProduct.In) (ht : WXt) {P : CF k} (uP : P.f.Unitary) (hT : ∀ v, (P.f.loc v).Sph → CMBaseChange.Tp {P} v)
    {M : RR k → Multiset (RR k)} (hM : ∀ ρ, IsWeakTensorProduct₂ {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)}
    (h0 : W 0 = {trivialTemperedCharacter I}) (h1 : (W 1).map Subtype.val = {P})
    (hr : ∀ j, (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (j : ℕ) : HasSymmetricPowerParameters₂ P W j := by
  have key : ∀ j, HasSymmetricPowerParameters₂ P W j ∧ HasSymmetricPowerParameters₂ P W (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨q_zero I h0, q_one h1⟩
    | succ j ih => exact ⟨ih.2, q_step I ht uP hT hM (hr j) ih.1 ih.2⟩
  exact (key j).1
theorem M_one (I : AutomorphicTensorProduct.In) {P : CF k} (uP : P.f.Unitary) {B : Multiset (RR k)} (h : IsWeakTensorProduct₂ {P} {(trivialTemperedCharacter I : RR k).1} (B.map Subtype.val)) :
    B.map Subtype.val = {P} := by
  refine I.smo k _ _ (unit_val _) (unit_s uP) ?_
  filter_upwards [h] with v e
  have e1 : satI {(trivialTemperedCharacter I : RR k).1} v = {1} := by rw [isobaric_satake_singleton]; exact (one_sat I.glob v).2
  rw [e, e1, AutomorphicTensorProduct.Ar.tens_one]
end SolubleTowers.SymmetricPowerInduction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

theorem deg_zpow (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (ha : a ∈ WW k P) (n : ℤ) :
    deg k P (a ^ n) = n * deg k P a := by
  have e := map_zpow (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ (PolarisedDeformation.pt k P hP)) (⟨a, ha⟩ : (PolarisedDeformation.pt k P hP).W) n
  have e2 := congrArg Multiplicative.toAdd e
  rw [toAdd_zpow] at e2
  have e3 : deg k P (a ^ n) = n • deg k P a := e2
  rwa [smul_eq_mul] at e3
theorem deg_inv (P : Ideal Zb) (hP : P.IsMaximal) {a : G} (ha : a ∈ WW k P) : deg k P a⁻¹ = - deg k P a := by
  have := deg_zpow P hP ha (-1)
  simpa using this
theorem ex_deg (P : Ideal Zb) (hP : P.IsMaximal) (j : ℤ) : ∃ g ∈ WW k P, deg k P g = j := by
  obtain ⟨h1, h2, -⟩ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)
  have h1' : Phi k P ∈ WW k P := h1
  have h2' : deg k P (Phi k P) = -1 := h2
  refine ⟨Phi k P ^ (-j), zpow_mem h1' _, ?_⟩
  rw [deg_zpow P hP h1', h2']; ring
theorem W_le (P : Ideal Zb) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW k P) : g ∈ Gal k :=
  ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt k P hP)).2 hg).2
theorem sat_eq (P : Ideal Zb) (hP : P.IsMaximal) {s t : Multiset ℂ}
    (h : ∀ g ∈ WW k P, (s.map (· ^ (-deg k P g))).sum = (t.map (· ^ (-deg k P g))).sum) : s = t := by
  refine AutomorphicRepresentationsGL.psum_inj fun j => ?_
  obtain ⟨g, hg, d⟩ := ex_deg (k := k) P hP (-(j : ℤ))
  have := h g hg
  rw [d, neg_neg] at this
  simpa only [zpow_natCast] using this
theorem satake_add_isobaric_sum (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := by
  simp [satI]
theorem matchesAlmostEverywhere_congr {A : Isob k} {θ θ' : G → ℂ} (h : MatchesAlmostEverywhere₂ A θ) (e : ∀ g ∈ Gal k, θ' g = θ g) : MatchesAlmostEverywhere₂ A θ' := by
  obtain ⟨u, B, hB⟩ := h
  exact ⟨u, B, fun P hP o g hg => by rw [e g (W_le P hP hg)]; exact hB P hP o g hg⟩
theorem rank_eq_of_matchesAlmostEverywhere (I : In) {A : Isob k} {θ : G → ℂ} (h : MatchesAlmostEverywhere₂ A θ) : (rank A : ℂ) = θ 1 := by
  obtain ⟨-, B, hB⟩ := h
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, s, o⟩ := ((sph_ev I A).and (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem).exists
  have o' := LB.not_mem_badPlaces_iff.1 o
  have e := hB _ (ptV k v).max o' 1 (one_mem _)
  rw [LocalLanglandsCorrespondence.pg.place_point_of_placePoint, LocalLanglandsCorrespondence.pg.deg1 _ (ptV k v).max] at e
  simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, card_isobaricSatake_of_spherical I s, nsmul_eq_mul, mul_one] at e
  exact e.symm
theorem eq_of_matchesAlmostEverywhere (I : In) {A B : Isob k} {θ : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ B θ) : A = B := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  refine I.smo k A B ua ub (LocalLanglandsCorrespondence.pg.ev_of_off (B := Ba ∪ Bb) fun P hP o => sat_eq (k := k) P hP fun g hg => ?_)
  rw [← ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg, ← hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg]
theorem matchesAlmostEverywhere_add {A B : Isob k} {θ θ' : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ B θ') : MatchesAlmostEverywhere₂ (A + B) (θ + θ') := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  refine ⟨fun π m => (Multiset.mem_add.1 m).elim (ua π) (ub π), Ba ∪ Bb, fun P hP o g hg => ?_⟩
  rw [Pi.add_apply, ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg, hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg,
    satake_add_isobaric_sum, Multiset.map_add, Multiset.sum_add]
theorem matchesAlmostEverywhere_of_add {A B : Isob k} {θ θ' : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ (A + B) (θ + θ')) : MatchesAlmostEverywhere₂ B θ' := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  refine ⟨fun π m => ub π (Multiset.mem_add.2 (.inr m)), Ba ∪ Bb, fun P hP o g hg => ?_⟩
  have e1 := ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg
  have e2 := hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg
  rw [Pi.add_apply, e1, satake_add_isobaric_sum, Multiset.map_add, Multiset.sum_add] at e2
  exact add_left_cancel e2
theorem matchesAlmostEverywhere_zero : MatchesAlmostEverywhere₂ (0 : Isob k) 0 :=
  ⟨fun π m => absurd m (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [satI]⟩
theorem satake_isobaric_map₂ (F : CF k → CF k) (T : ℂ → ℂ) (A : Isob k) (v w : AutomorphicTensorProduct.Pl k)
    (h : ∀ π ∈ A, sat ((F π).f.loc v) = (sat (π.f.loc w)).map T) : satI (A.map F) v = (satI A w).map T := by
  simp only [satI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => h π m
theorem matchesAlmostEverywhere_dual (I : In) {A : Isob k} {θ : G → ℂ} (h : MatchesAlmostEverywhere₂ A θ) : MatchesAlmostEverywhere₂ (dualI A) fun g => θ g⁻¹ := by
  obtain ⟨u, B, hB⟩ := h
  obtain ⟨B', hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A)
  refine ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u, B ∪ B', fun P hP o g hg => ?_⟩
  have s := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
  have e1 : θ g⁻¹ = ((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g⁻¹))).sum :=
    hB P hP (fun p m => o p (Finset.mem_union_left _ m)) _ (inv_mem hg)
  show θ g⁻¹ = _
  rw [e1, deg_inv P hP hg]
  have e : satI (dualI A) (PolarisedDeformation.pt k P hP).v = (satI A (PolarisedDeformation.pt k P hP).v).map (·⁻¹) :=
    satake_isobaric_map₂ _ _ _ _ _ fun π m => (AutomorphicTensorProduct.sat_dual I.glob I.exp π.2 (u π m) (s π m)).2
  rw [e, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp
theorem weakTensor_iff_Mt_mul {A B Z : Isob k} {θ θ' : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ B θ') (u : AutomorphicTensorProduct.Unit Z) :
    IsWeakTensorProduct₂ A B Z ↔ MatchesAlmostEverywhere₂ Z (θ * θ') := by
  obtain ⟨ua, Ba, ha⟩ := a
  obtain ⟨ub, Bb, hb⟩ := b
  constructor
  · intro W
    obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev W
    refine ⟨u, Ba ∪ Bb ∪ C, fun P hP o g hg => ?_⟩
    have o1 : Off Ba P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have o2 : Off Bb P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have o3 : Off C P := fun p m => o p (Finset.mem_union_right _ m)
    rw [Pi.mul_apply, ha P hP o1 g hg, hb P hP o2 g hg, hC P hP o3, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor]
  · rintro ⟨-, C, hC⟩
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Ba ∪ Bb ∪ C) fun P hP o => sat_eq (k := k) P hP fun g hg => ?_
    have o1 : Off Ba P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have o2 : Off Bb P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have o3 : Off C P := fun p m => o p (Finset.mem_union_right _ m)
    rw [← hC P hP o3 g hg, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, Pi.mul_apply, ha P hP o1 g hg, hb P hP o2 g hg]
end SolubleTowers.InductionMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

open Polynomial in
theorem roots_S (S : Multiset ℂ) (hS : ∀ a ∈ S, a ≠ 0) (f : ℕ) (f0 : 0 < f) : ∃ t : Multiset ℂ, 0 ∉ t ∧
    AutomorphicTensorProduct.eulerPolynomial₂ t = expand ℂ f (AutomorphicTensorProduct.eulerPolynomial₂ S) ∧ ∀ d : ℤ, (t.map (· ^ (-d))).sum =
      f * (if (f : ℤ) ∣ d then (S.map (· ^ (-(d / f)))).sum else 0) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [AutomorphicTensorProduct.eulerPolynomial₂], fun d => by simp⟩
  | cons a S ih =>
    obtain ⟨t, t0, te, ts⟩ := ih fun b m => hS b (Multiset.mem_cons_of_mem m)
    obtain ⟨r, r0, re, rs⟩ := LocalLanglandsCorrespondence.ml.exists_eulP_eq_expand a (hS a (Multiset.mem_cons_self _ _)) f f0
    refine ⟨r + t, fun m => (Multiset.mem_add.1 m).elim r0 t0, ?_, fun d => ?_⟩
    · have e1 : AutomorphicTensorProduct.eulerPolynomial₂ (r + t) = AutomorphicTensorProduct.eulerPolynomial₂ r * AutomorphicTensorProduct.eulerPolynomial₂ t := by simp [AutomorphicTensorProduct.eulerPolynomial₂, Multiset.map_add]
      have e2 : AutomorphicTensorProduct.eulerPolynomial₂ (a ::ₘ S) = AutomorphicTensorProduct.eulerPolynomial₂ {a} * AutomorphicTensorProduct.eulerPolynomial₂ S := by simp [AutomorphicTensorProduct.eulerPolynomial₂]
      rw [e1, e2, map_mul, re, te]
    · rw [Multiset.map_add, Multiset.sum_add, rs, ts]
      by_cases h : (f : ℤ) ∣ d
      · simp only [if_pos h, Multiset.map_cons, Multiset.sum_cons]; ring
      · simp only [if_neg h]; ring
theorem res1 {H : Subgroup G} {θ : G → ℂ} {g : G} (h : g ∈ H) : restrictConjCharacter H 1 θ g = θ g := by
  rw [restrictConjCharacter_of_mem h]; simp
theorem real_iff {A : Isob k} {θ : G → ℂ} : MatchesAlmostEverywhere₂ A θ ↔ LocalLanglandsCorrespondence.Real A fun P => restrictConjCharacter (WW k P) 1 θ := by
  constructor
  · rintro ⟨u, B, hB⟩
    refine ⟨u, B, fun P hP o g hg => ?_⟩
    exact (res1 hg).trans (hB P hP o g hg)
  · rintro ⟨u, B, hB⟩
    refine ⟨u, B, fun P hP o g hg => ?_⟩
    exact (res1 hg).symm.trans (hB P hP o g hg)
theorem sub_data (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : ∃ f : ℕ, 0 < f ∧ fd h (PolarisedDeformation.pt K P hP).v = f ∧
    WW K P = WW k P ⊓ Gal K ∧ ∀ g ∈ WW K P, deg k P g = f * deg K P g := by
  obtain ⟨e, f, f0, q, d, -⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩
  refine ⟨f, f0, ?_, e, d⟩
  have p1 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)).2.2
  have p2 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K P hP)).2.2
  rw [fd, PolarisedDeformation.ka.under_place_point h P hP]
  exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
theorem weakBaseChange_iff_Mt (h : k ≤ K) {A : Isob k} {A' : Isob K} {θ : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (u : AutomorphicTensorProduct.Unit A') :
    WBC h A A' ↔ MatchesAlmostEverywhere₂ A' θ := by
  constructor
  · intro W
    refine real_iff.2 (LocalLanglandsCorrespondence.realises_restrict_of_weakBaseChange h W u (real_iff.1 a) fun P hP => funext fun g => ?_)
    obtain ⟨f, -, -, e, -⟩ := sub_data h P hP
    by_cases hg : g ∈ WW K P
    · have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal K).1
      exact (res1 hg).trans ((res1 hk).symm.trans (res1 (H := (PolarisedDeformation.pt K P hP).W) hg).symm)
    · exact (restrictConjCharacter_of_not_mem hg).trans (restrictConjCharacter_of_not_mem (H := (PolarisedDeformation.pt K P hP).W) hg).symm
  · rintro ⟨-, Bb, hb⟩
    obtain ⟨-, Ba, ha⟩ := a
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Ba ∪ Bb) fun P hP o => sat_eq (k := K) P hP fun g hg => ?_
    obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
    have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal K).1
    have e1 := ha P hP (fun p m => o p (Finset.mem_union_left _ m)) g hk
    have e2 := hb P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg
    rw [← e2, e1, PolarisedDeformation.ka.under_place_point h P hP, fe, d g hg, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp]
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
theorem ind_term {x y : Pt} (h : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ Gal y.k) (φ : G → ℂ) (F : ℤ → ℂ)
    (hc : ∀ u ∈ y.W, ∀ g, φ (u⁻¹ * g * u) = φ g) (h1 : ∀ a ∈ y.W, φ a = F (deg y.k y.P a))
    (h0 : ∀ a, a ∉ Gal y.k → φ a = 0) :
    ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧ ∀ g ∈ x.W, induceCharacter x.W y.W φ g =
      f * (if (f : ℤ) ∣ deg x.k x.P g then F (deg x.k x.P g / f) else 0) := by
  obtain ⟨hyW, f, f0, hq, hdeg, hfi, hidx⟩ := WeilDeligneTheory.weil.sub x y h
  refine ⟨f, f0, hq, fun g hg => ?_⟩
  have key : ∀ a ∈ x.W, φ a = if (f : ℤ) ∣ deg x.k x.P a then F (deg x.k x.P a / f) else 0 := by
    intro a ha
    by_cases hy : a ∈ y.W
    · rw [h1 a hy, hdeg a hy, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by exact_mod_cast f0.ne')]
    · have hn : a ∉ Gal y.k := fun e => hy (hyW ▸ Subgroup.mem_inf.2 ⟨ha, e⟩)
      rw [h0 a hn, if_neg]
      rintro ⟨m, hm⟩
      apply hy
      obtain ⟨hΦ, hΦd, -⟩ := WeilDeligneTheory.weil.phi y
      have hΦx : Phi y.k y.P ∈ x.W := by
        have := hΦ; rw [hyW] at this; exact (Subgroup.mem_inf.1 this).1
      have hdΦ : deg x.k x.P (Phi y.k y.P) = -f := by rw [hdeg _ hΦ, hΦd]; ring
      let a' : x.W := ⟨a, ha⟩ * ⟨Phi y.k y.P, hΦx⟩ ^ m
      have h0' : deg x.k x.P (a' : G) = 0 := by
        have e1 : LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x a' = LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x ⟨a, ha⟩ * (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x ⟨Phi y.k y.P, hΦx⟩) ^ m := by
          simp only [a', map_mul, map_zpow]
        have e2 := congrArg Multiplicative.toAdd e1
        rw [toAdd_mul, toAdd_zpow] at e2
        change deg x.k x.P a' = deg x.k x.P a + m • deg x.k x.P (Phi y.k y.P) at e2
        rw [e2, hm, hdΦ, smul_eq_mul]; ring
      have hII : (a' : G) ∈ LocalInertiaGroup x.k x.P := (WeilDeligneTheory.weil.ker x (a' : G) a'.2).1.1 h0'
      have ha'y : (a' : G) ∈ y.W := by rw [hyW]; exact Subgroup.mem_inf.2 ⟨a'.2, hI hII⟩
      have : a = (a' : G) * Phi y.k y.P ^ (-m) := by simp [a']
      rw [this]; exact y.W.mul_mem ha'y (zpow_mem hΦ _)
  obtain ⟨T, _, r, hr⟩ := exists_reps x.W y.W hfi
  rw [induceCharacter_eq_sum hr _ (fun u _ hu a => hc u hu a) hg]
  have hcc : ∀ τ, (r τ)⁻¹ * g * r τ ∈ x.W ∧ deg x.k x.P ((r τ)⁻¹ * g * r τ) = deg x.k x.P g := fun τ => by
    have hrx : r τ ∈ x.W := hr.mem τ
    refine ⟨mul_mem (mul_mem (inv_mem hrx) hg) hrx, ?_⟩
    have : LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x ((⟨r τ, hrx⟩ : x.W)⁻¹ * ⟨g, hg⟩ * ⟨r τ, hrx⟩) = LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x ⟨g, hg⟩ := by
      rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
    exact congrArg Multiplicative.toAdd this
  have h1' : (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) = 1 := Subgroup.relIndex_eq_one.2 (fun a ha => Subgroup.mem_inf.2
      ⟨by rw [← h.2]; exact (Subgroup.mem_inf.1 ha).1, hI ha⟩)
  rw [Finset.sum_congr rfl fun τ _ => by rw [key _ (hcc τ).1, (hcc τ).2], Finset.sum_const, Finset.card_univ,
    hr.card, hidx, h1', one_mul, nsmul_eq_mul]
end SolubleTowers.InductionMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

theorem exists_s (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl K) :
    ∃ s : G, w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v → s ∈ Gal k ∧ (s • P).under (𝓞 K) = w.asIdeal := by
  by_cases hw : w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v
  swap; · exact ⟨1, fun e => (hw e).elim⟩
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  have hQ : (WeilDeligneTheory.ptV K w).P.IsMaximal := (WeilDeligneTheory.ptV K w).max
  have e2 := PolarisedDeformation.ka.under_place_point h _ hQ
  rw [PolarisedDeformation.ka.place_point_of_place, hu] at e2
  have e3 : P.under (𝓞 k) = (WeilDeligneTheory.ptV K w).P.under (𝓞 k) := congrArg (·.asIdeal) e2
  have := hP.isPrime; have := hQ.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k P _ e3
  exact ⟨s, fun _ => ⟨hs, by rw [← e]; exact (WeilDeligneTheory.ptV K w).ov⟩⟩
theorem decomp_f (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (s : AutomorphicTensorProduct.Pl K → G)
    (hs : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 K) = w.asIdeal)
    (φ : G → ℂ) (hφ : ∀ u ∈ Gal K, ∀ g, φ (u⁻¹ * g * u) = φ g) {g : G} (hg : g ∈ WW k P) :
    ∑ᶠ t : Gal k ⧸ (Gal K).subgroupOf (Gal k), φ ((t.out : G)⁻¹ * g * (t.out : G)) =
      ∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, induceCharacter (WW k (s w • P)) (WW K (s w • P)) φ (s w * g * (s w)⁻¹) := by
  generalize hV : BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v = V at hs ⊢
  have hW := WeilDeligneTheory.weil
  have hm : ∀ w : V, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul _ hP
  have o : ∀ w : V, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K (s w • P) (hm w)) (s w) := fun w => ⟨h, (hs w w.2).1, rfl⟩
  choose T fT ρ hρ using fun w => (o w).reps hW
  have hD : ∀ (w : V) τ, ρ w τ • (s w • P) = s w • P := fun w τ =>
    mem_Dec.1 (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k (s w • P) (hm w))).2 ((hρ w).mem τ))).1
  have eP : ∀ (w : V) τ, ((s w)⁻¹ * ρ w τ)⁻¹ • P = s w • P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff, hD]
  have H' : Reps (Gal k) (Gal K) fun p : Σ w : V, T w => (s p.1)⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (hs p.1 p.1.2).1)
      (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k _ (hm p.1))).2 ((hρ p.1).mem p.2))).2, fun γ hγ => ?_, ?_⟩
    · have hQ' : (γ⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
      have hw0 : (PolarisedDeformation.pt K (γ⁻¹ • P) hQ').v ∈ V := hV ▸ BaseChangeAndInduction.mem_placesOver₆.2 (by
        rw [PolarisedDeformation.ka.under_place_point h _ hQ']
        exact IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul (inv_mem hγ)))
      let w : V := ⟨_, hw0⟩
      have e1 : (s w • P).under (𝓞 K) = (γ⁻¹ • P).under (𝓞 K) := (hs w hw0).2
      have := (hm w).isPrime; have := hQ'.isPrime
      obtain ⟨u, hu, e⟩ := trans_primes K _ _ e1
      have hd : s w * γ * u ∈ (PolarisedDeformation.pt k (s w • P) (hm w)).D := Subgroup.mem_inf.2
        ⟨mem_Dec.2 (show (s w * γ * u) • (s w • P) = s w • P by rw [mul_smul, mul_smul, ← e, smul_inv_smul]),
          (Gal k).mul_mem ((Gal k).mul_mem (hs w hw0).1 hγ) (Gal_anti h hu)⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense _ K inferInstance _ hd
      obtain ⟨τ, hτ⟩ := (hρ w).ex ω h1
      refine ⟨⟨w, τ⟩, ?_⟩
      have hyW : (ρ w τ)⁻¹ * ω ∈ Gal K := (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt K _ (hm w))).2 hτ)).2
      have := (Gal K).mul_mem ((Gal K).mul_mem hyW h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ hx
      have e : s w' • P = (((s w)⁻¹ * ρ w τ)⁻¹ * ((s w')⁻¹ * ρ w' τ'))⁻¹ • (s w • P) := by
        rw [← eP w τ, ← mul_smul, ← eP w' τ']
        congr 1
        group
      have hww : (w : AutomorphicTensorProduct.Pl K) = w' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [← (hs w w.2).2, ← (hs w' w'.2).2, e, LocalLanglandsCorrespondence.ml.under_smul (inv_mem hx)]
      obtain rfl : w = w' := Subtype.ext hww
      obtain rfl := (hρ w).inj τ τ' (by
        rw [(o w).eqW hW]
        refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hρ w).mem τ)) ((hρ w).mem τ'), ?_⟩
        show _ ∈ Gal K
        simpa [mul_assoc] using hx)
      rfl
  obtain ⟨e, -⟩ := H'.equiv (reps_out (Gal k) (Gal K))
  have := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort V]
  refine ((reps_out (Gal k) (Gal K)).sum_eq H' (fun u => φ (u⁻¹ * g * u)) (fun a _ u _ hu => ?_)).trans ?_
  · have := hφ u hu (a⁻¹ * g * a)
    simp only [mul_inv_rev, mul_assoc] at this ⊢
    exact this
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) (hs w w.2).1
  have hg' : s w * g * (s w)⁻¹ ∈ WW k (s w • P) := hc.1.2 (by
    have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
    rw [e0]; exact hg)
  refine Eq.trans ?_ (induceCharacter_eq_sum (hρ w) _ (fun u _ hu a => hφ u (W_le (k := K) _ (hm w) hu) a) hg').symm
  refine Finset.sum_congr rfl fun τ _ => ?_
  show φ _ = φ _
  congr 1
theorem res_cls {θ : G → ℂ} {n : ℕ} {ρ : Gal K →* Mat n ℂ} (tr : ∀ g : Gal K, θ g = (ρ g).trace) :
    ∀ u ∈ Gal K, ∀ g, restrictConjCharacter (Gal K) 1 θ (u⁻¹ * g * u) = restrictConjCharacter (Gal K) 1 θ g := fun u hu g => by
  by_cases hg : g ∈ Gal K
  · have h2 : u⁻¹ * g * u ∈ Gal K := mul_mem (mul_mem (inv_mem hu) hg) hu
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem h2]
    simp only [inv_one, one_mul, mul_one]
    have a1 := tr ⟨_, h2⟩
    have a2 := tr ⟨_, hg⟩
    refine a1.trans (Eq.trans ?_ a2.symm)
    have e : (⟨u⁻¹ * g * u, h2⟩ : Gal K) = ((⟨u, hu⟩ : Gal K)⁻¹ * ⟨g, hg⟩) * ⟨u, hu⟩ := rfl
    rw [e, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_inv_cancel_left]
  · have h2 : u⁻¹ * g * u ∉ Gal K := fun e => hg (by
      have := mul_mem (mul_mem hu e) (inv_mem hu)
      simpa [mul_assoc] using this)
    rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem h2]
theorem ind_main (I : In) (h : k ≤ K) {A' : Isob K} {θ : G → ℂ} (c : Chf K θ) (m : MatchesAlmostEverywhere₂ A' θ) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧ eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h A' (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ) g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨n', ρ, -, tr⟩ := c
  obtain ⟨u, Bm, hBm⟩ := m
  obtain ⟨Bs, hBs⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A')
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  have hφ := res_cls tr
  refine ⟨Bm ∪ Bs ∪ n.primeFactors, fun P hP o => ?_⟩
  have o1 : Off Bm P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have o2 : Off Bs P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have o3 : Off n.primeFactors P := fun p m => o p (Finset.mem_union_right _ m)
  choose s hs using exists_s h P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A' w)) ∧ ∀ g ∈ WW k P,
        induceCharacter (WW k (s w • P)) (WW K (s w • P)) (restrictConjCharacter (Gal K) 1 θ) (s w * g * (s w)⁻¹) = (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have oQ1 : Off Bm (s w • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o1
    have sph : SphI A' w := hyv ▸ hBs _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)
    obtain ⟨f, f0, hq', hind⟩ := ind_term (x := PolarisedDeformation.pt k (s w • P) hQ) (y := PolarisedDeformation.pt K (s w • P) hQ) ⟨h, rfl⟩
      (fun a ha => hn _ (LocalLanglandsCorrespondence.ml.off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o3)) (Subgroup.mem_inf.1 ha).1)
      (restrictConjCharacter (Gal K) 1 θ) (fun d => ((satI A' w).map (· ^ (-d))).sum)
      (fun a ha g => hφ a (W_le (k := K) _ hQ ha) g)
      (fun a ha => by
        have ak : a ∈ Gal K := W_le (k := K) _ hQ ha
        rw [restrictConjCharacter_of_mem ak]
        simp only [inv_one, one_mul, mul_one]
        have := hBm _ hQ oQ1 a ha
        rw [hyv] at this
        exact this)
      (fun a ha => restrictConjCharacter_of_not_mem ha)
    have hfd : AutomorphicTensorProduct.fd h w = f := by
      have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s w • P) hQ)
      have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K (s w • P) hQ)
      rw [← hyv, AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point h _ hQ]
      have := Nat.log_pow p1.2.2.1 f
      rw [← hq', p1.2.2.2, p2.2.2.2] at this
      exact this
    obtain ⟨t, t0, te, tsum⟩ := roots_S (satI A' w) (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I sph) f f0
    refine ⟨t, t0, by rw [hfd, te], fun g hg => ?_⟩
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) hsk
    have hg' : s w * g * (s w)⁻¹ ∈ (PolarisedDeformation.pt k (s w • P) hQ).W := hc.1.2 (by
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; exact hg)
    have hdg : deg k (s w • P) (s w * g * (s w)⁻¹) = deg k P g := by
      refine hc.2.trans ?_
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; rfl
    have hdg' : deg (PolarisedDeformation.pt k (s w • P) hQ).k (PolarisedDeformation.pt k (s w • P) hQ).P (s w * g * (s w)⁻¹) = deg k P g := hdg
    refine (hind _ hg').trans ?_
    rw [hdg', tsum]
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, e⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 e
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, CMBaseChange.inducedEulerFactor]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
  · have gk := W_le P hP hg
    rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ gk, LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    refine (decomp_f h P hP s hs _ hφ hg).trans (Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg)
theorem fin_eq (h : k ≤ K) (A' : Isob K) (v : AutomorphicTensorProduct.Pl k) :
    ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) = CMBaseChange.inducedEulerFactor h A' v := by
  rw [CMBaseChange.inducedEulerFactor]
  simp only [← BaseChangeAndInduction.mem_placesOver₆, Set.mem_ofPred_eq, finprod_mem_finset_eq_prod]
theorem isWeakInduction_iff_matchesAlmostEverywhere (I : In) (h : k ≤ K) {A : Isob k} {A' : Isob K} {θ : G → ℂ} (c : Chf K θ) (m : MatchesAlmostEverywhere₂ A' θ) (u : AutomorphicTensorProduct.Unit A) :
    IsWeakAutomorphicInduction h A' A ↔ MatchesAlmostEverywhere₂ A (induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ)) := by
  obtain ⟨B, hB⟩ := ind_main (k := k) I h c m
  constructor
  · intro W
    obtain ⟨B', hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev ((sph_ev I A).and W)
    refine ⟨u, B ∪ B', fun P hP o g hg => ?_⟩
    obtain ⟨t, t0, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
    obtain ⟨s, e⟩ := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
    rw [tg g hg]
    have e2 : eulerPolynomial₂ (satI A (PolarisedDeformation.pt k P hP).v) = eulerPolynomial₂ t := by rw [e, te, fin_eq]
    rw [BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I s) (fun a m z => t0 (z ▸ m)) e2]
  · rintro ⟨-, B', hB'⟩
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ B') fun P hP o => ?_
    obtain ⟨t, t0, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
    have e : satI A (PolarisedDeformation.pt k P hP).v = t := sat_eq (k := k) P hP fun g hg => by
      rw [← hB' P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg, tg g hg]
    rw [e, te, fin_eq]
end SolubleTowers.InductionMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

theorem deg_conj {x x' : Pt} {s : G} {σ : x.k ≃+* x'.k} {F : x.K ≃+* x'.K} (t : WeilDeligneTheory.A.Tp x x' s σ F) {g : G} (hg : g ∈ x.W) :
    deg x'.k x'.P (s * g * s⁻¹) = deg x.k x.P g := by
  obtain ⟨n, hn⟩ := (WeilDeligneTheory.weil.mem x g).1 hg
  rw [WeilDeligneTheory.weil.uniq x g n hn]
  refine WeilDeligneTheory.weil.uniq x' _ n ?_
  obtain ⟨hk, a, b, e, h⟩ := hn
  have hq : GaloisComparison.qq x'.k x'.P = GaloisComparison.qq x.k x.P := t.q.symm
  refine ⟨t.gal.2 (by simpa [mul_assoc] using hk), a, b, e, fun y => ?_⟩
  rw [hq, t.pl, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have := h (s⁻¹ • y)
  simpa [smul_sub, smul_pow', mul_smul] using this
theorem unitary_hecke_of_artin_reciprocity (h : ArtinReciprocityForCharacters) {χ : Gal k →* ℂˣ} {η : Hecke k} (hχ : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) : UH η := by
  obtain ⟨η', a', f⟩ := (h k).1 χ hχ
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  intro x
  have e : η.χ x = η'.χ x := (a x).trans (a' x).symm
  have e1 : (η'.χ x) ^ n = 1 := by
    have := DFunLike.congr_fun hn x
    simpa using this
  rw [e]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, e1, Units.val_one]) n0.ne'
theorem sat_one (η : Hecke k) {v : AutomorphicTensorProduct.Pl k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v)) :
    satI (CMBaseChange.heckeCharIsobaric η) v = {((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
  rw [CMBaseChange.heckeCharIsobaric, LocalLanglandsCorrespondence.pg.satake_isobaric_singleton₂]; exact PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton η u
theorem matchesAlmostEverywhere_character (h : ArtinReciprocityForCharacters) {χ : Gal k →* ℂˣ} {η : Hecke k} (hχ : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) :
    MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) (subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (LocalCoefficients.BaseChangeRankOne.unr_ae η)
  refine ⟨fun π m => ?_, B, fun P hP o g hg => ?_⟩
  · have m' : π = cf η.cusp one_pos := Multiset.mem_singleton.1 m
    rw [m']; exact (Hecke.unitary_iff _).2 (unitary_hecke_of_artin_reciprocity h hχ a)
  · have U := hB P hP o
    have c := LocalLanglandsCorrespondence.ml.chQ_unramified (PolarisedDeformation.pt k P hP) (η.loc _) U hg
    rw [chQ, subgroupExtendByZero_of_mem₂ _ hg] at c
    have gk := W_le P hP hg
    have e := ((h k).2.2 χ η hχ a).2 P hP ⟨g, gk⟩ ⟨g, hg⟩ rfl
    rw [subgroupExtendByZero_of_mem₂ _ gk, sat_one η U]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    show ((χ ⟨g, gk⟩ : ℂˣ) : ℂ) = _
    rw [e]
    exact c
theorem matchesAlmostEverywhere_twist (I : In) {A : Isob k} {θ φ : G → ℂ} {η : Hecke k} (a : MatchesAlmostEverywhere₂ A θ) (hη : UH η) (b : MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) φ) :
    MatchesAlmostEverywhere₂ (twI η A) (θ * φ) := by
  obtain ⟨u, B, hB⟩ := a
  obtain ⟨-, B₁, hB₁⟩ := b
  obtain ⟨B₂, hB₂⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (((LocalCoefficients.BaseChangeRankOne.unr_ae η).and (sph_ev I A)).and (sph_ev I (twI η A)))
  refine ⟨fun π m => ?_, B ∪ B₁ ∪ B₂, fun P hP o g hg => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ hη (u p hp)
  · have o1 : Off B P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have o2 : Off B₁ P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have o3 : Off B₂ P := fun p m => o p (Finset.mem_union_right _ m)
    obtain ⟨⟨U, s⟩, s'⟩ := hB₂ P hP o3
    have e := hB₁ P hP o2 g hg
    rw [sat_one η U] at e
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at e
    have e2 : satI (twI η A) (PolarisedDeformation.pt k P hP).v = (satI A (PolarisedDeformation.pt k P hP).v).map (· * ((η.loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ)) :=
      satake_isobaric_map₂ _ _ _ _ _ fun π m => BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π.f π.2 η (s π m) (s' _ (Multiset.mem_map_of_mem _ m))
    rw [Pi.mul_apply, hB P hP o1 g hg, e, e2, Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp [mul_zpow]
    exact mul_comm _ _
theorem matchesAlmostEverywhere_conj (I : In) {A : Isob k} {θ : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) {s : G} {σ : k ≃+* k} (hs : ∀ a : k, (σ a : Qb) = s a) :
    MatchesAlmostEverywhere₂ (cjI σ A) fun g => θ (s * g * s⁻¹) := by
  obtain ⟨u, B, hB⟩ := a
  obtain ⟨B', hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A)
  refine ⟨BaseChangeAndInduction.LocalBaseChange₃.unitary_isobaricConj₂ u σ, B ∪ B', fun P hP o g hg => ?_⟩
  have o1 : Off B P := fun p m => o p (Finset.mem_union_left _ m)
  have o2 : Off B' P := fun p m => o p (Finset.mem_union_right _ m)
  have hQ := WeilDeligneTheory.max_smul s hP
  obtain ⟨F, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt k P hP) (x' := PolarisedDeformation.pt k (s • P) hQ) (s := s) (σ := σ) hs rfl
  have hm : s * g * s⁻¹ ∈ WW k (s • P) := (ClassFieldsTheory.X.mem_weilGroup_transport_iff ClassFieldsTheory.classFieldTheory_of_reciprocity t _).2 (by
    have e : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [e]; exact hg)
  have e := hB _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o1) _ hm
  have d : deg k (s • P) (s * g * s⁻¹) = deg k P g := deg_conj t hg
  have S := hB' _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)
  have e2 : satI (cjI σ A) (PolarisedDeformation.pt k P hP).v = (satI A (PolarisedDeformation.pt k (s • P) hQ).v).map id := by
    rw [← ((below_eq_iff _ _ _).2 t.ov : below σ.toRingHom (PolarisedDeformation.pt k (s • P) hQ).v = (PolarisedDeformation.pt k P hP).v)]
    exact satake_isobaric_map₂ _ _ _ _ _ fun π m => by
      rw [Multiset.map_id]
      exact (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp π.f π.2 (u π m) σ _ (S π m)).2
  rw [Multiset.map_id] at e2
  show θ (s * g * s⁻¹) = _
  rw [e, d, e2]
end SolubleTowers.InductionMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]

theorem tempered_almost_everywhere_of_Mt (I : In) {A : Isob k} {θ : G → ℂ} (c : Chf k θ) (h : MatchesAlmostEverywhere₂ A θ) : CMBaseChange.IsTemperedAlmostEverywhere₃ A := by
  obtain ⟨n, ρ, ⟨N, fN, hN⟩, tr⟩ := c
  obtain ⟨u, B, hB⟩ := h
  have key : ∀ᶠ v in cofinite, ∀ α ∈ satI A v, ‖α‖ = 1 := LocalLanglandsCorrespondence.pg.ev_of_off (B := B) fun P hP o α hα => by
    obtain ⟨h1, h2, -⟩ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)
    have h1' : Phi k P ∈ WW k P := h1
    have h2' : deg k P (Phi k P) = -1 := h2
    have := WeilDeligneTheory.gal_fi fN
    obtain ⟨m, m0, -, hm⟩ := (Gal N).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (Phi k P)
    have M : (satI A (PolarisedDeformation.pt k P hP).v).map (· ^ m) = Multiset.replicate n 1 := AutomorphicRepresentationsGL.psum_inj fun j => by
      have hg : Phi k P ^ (m * j) ∈ WW k P := pow_mem h1' _
      have hgN : Phi k P ^ (m * j) ∈ Gal N := by rw [pow_mul]; exact pow_mem hm _
      have gk := W_le P hP hg
      have e := hB P hP o _ hg
      have d : deg k P (Phi k P ^ (m * j)) = -((m * j : ℕ) : ℤ) := by
        have := deg_zpow P hP h1' ((m * j : ℕ) : ℤ)
        rw [zpow_natCast, h2'] at this
        rw [this]; ring
      rw [d, neg_neg, tr ⟨_, gk⟩, hN ⟨_, gk⟩ hgN, Matrix.trace_one] at e
      simp only [Fintype.card_fin, zpow_natCast] at e
      rw [Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate]
      simp only [Function.comp_def, ← pow_mul, one_pow, nsmul_eq_mul, mul_one]
      exact e.symm
    have : α ^ m ∈ Multiset.replicate n (1 : ℂ) := M ▸ Multiset.mem_map_of_mem _ hα
    exact Complex.norm_eq_one_of_pow_eq_one (Multiset.eq_of_mem_replicate this) m0.ne'
  filter_upwards [sph_ev I A, key] with v a b using ⟨a, b⟩
theorem trace_function_eq_of_inv_mul_mem_gal {θ : G → ℂ} {n : ℕ} {ρ : Gal k →* Mat n ℂ} {N : Fld} (hN : ∀ g : Gal k, (g : G) ∈ Gal N → ρ g = 1)
    (tr : ∀ g : Gal k, θ g = (ρ g).trace) {g φ : G} (hg : g ∈ Gal k) (hφ : φ ∈ Gal k) (e : φ⁻¹ * g ∈ Gal N) : θ g = θ φ := by
  have : ρ ⟨g, hg⟩ = ρ ⟨φ, hφ⟩ := by
    have h1 := hN ((⟨φ, hφ⟩ : Gal k)⁻¹ * (⟨g, hg⟩ : Gal k)) (by rw [Subgroup.coe_mul, Subgroup.coe_inv]; exact e)
    calc ρ ⟨g, hg⟩ = ρ ((⟨φ, hφ⟩ : Gal k) * ((⟨φ, hφ⟩ : Gal k)⁻¹ * (⟨g, hg⟩ : Gal k))) := by rw [mul_inv_cancel_left]
      _ = ρ ⟨φ, hφ⟩ := by rw [map_mul, h1, mul_one]
  rw [tr ⟨g, hg⟩, tr ⟨φ, hφ⟩, this]
theorem chebotarev_eq_of_matchesAlmostEverywhere {A : Isob k} {θ θ' : G → ℂ} (c : Chf k θ) (c' : Chf k θ') (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ A θ') :
    ∀ g ∈ Gal k, θ g = θ' g := by
  obtain ⟨n, ρ, ⟨N, fN, hN⟩, tr⟩ := c
  obtain ⟨n', ρ', ⟨N', fN', hN'⟩, tr'⟩ := c'
  obtain ⟨-, Ba, ha⟩ := a
  obtain ⟨-, Bb, hb⟩ := b
  intro g hg
  have fk : FiniteDimensional ℚ k := inferInstance
  have : FiniteDimensional ℚ ((k ⊔ N ⊔ N' : Fld)) := inferInstance
  obtain ⟨L, le, fL, gL⟩ := PolarisedDeformation.kb.gal_closure (k ⊔ N ⊔ N' : Fld)
  have l1 : k ≤ L := le_sup_left.trans (le_sup_left.trans le)
  have l2 : N ≤ L := le_sup_right.trans (le_sup_left.trans le)
  have l3 : N' ≤ L := le_sup_right.trans le
  obtain ⟨P, hP, off, -, φ, hφ, e⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ k L fL (PolarisedDeformation.b6.galOver_of l1 gL) g hg ((Ba ∪ Bb).filter Nat.Prime)
    fun p m => (Finset.mem_filter.1 m).2
  have o : Off (Ba ∪ Bb) P := fun p m pp => off p (Finset.mem_filter.2 ⟨m, pp⟩)
  have hw : φ ∈ WW k P := Subgroup.subset_closure hφ
  rw [trace_function_eq_of_inv_mul_mem_gal hN tr hg hφ.1 (Gal_anti l2 e), trace_function_eq_of_inv_mul_mem_gal hN' tr' hg hφ.1 (Gal_anti l3 e),
    ha P hP (fun p m => o p (Finset.mem_union_left _ m)) φ hw, hb P hP (fun p m => o p (Finset.mem_union_right _ m)) φ hw]
end SolubleTowers.InductionMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.InductionMatching

theorem mtA (I : AutomorphicTensorProduct.In) (h : ArtinReciprocityForCharacters) : MtA := by
  intro k _ A B θ θ' a
  refine ⟨fun e => matchesAlmostEverywhere_congr a e, rank_eq_of_matchesAlmostEverywhere I a, fun b => eq_of_matchesAlmostEverywhere I a b, fun b => matchesAlmostEverywhere_add a b, fun b => matchesAlmostEverywhere_of_add a b, matchesAlmostEverywhere_dual I a,
    fun c => tempered_almost_everywhere_of_Mt I c a, fun Z b u => weakTensor_iff_Mt_mul a b u, fun χ η hχ ar => ?_, fun s σ hs => matchesAlmostEverywhere_conj I a hs,
    fun c c' b => chebotarev_eq_of_matchesAlmostEverywhere c c' a b, matchesAlmostEverywhere_zero⟩
  have u := unitary_hecke_of_artin_reciprocity h hχ ar
  have o := matchesAlmostEverywhere_character h hχ ar
  exact ⟨u, o, matchesAlmostEverywhere_twist I a u o⟩
theorem mtB (I : AutomorphicTensorProduct.In) (h : ArtinReciprocityForCharacters) : MtB := by
  intro k K _ _ l A A' θ
  exact ⟨fun a u => weakBaseChange_iff_Mt l a u, fun c m u => isWeakInduction_iff_matchesAlmostEverywhere I l c m u⟩
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace ArtinChebotarevVanishing
variable {F k : Fld} [NumberField F] [NumberField k]

theorem trace_function_heckeCharacter_eq_inv_ae (hA : SolubleTowers.ArtinReciprocityForCharacters) (hW : ∀ P : Ideal Zb, P.IsMaximal → WW F P ⊓ Gal k = WW k P) {χ : Gal k →* ℂˣ} {η : Hecke k}
    (hχ : SolubleTowers.HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) : AgreeAtAlmostAllPrimes F (tf k {o1 η}) (exF fun g => ((χ⁻¹ g : ℂˣ) : ℂ)) := by
  obtain ⟨-, B₁, h₁⟩ := SolubleTowers.InductionMatching.matchesAlmostEverywhere_character hA hχ a
  obtain ⟨B₂, h₂⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (LocalCoefficients.BaseChangeRankOne.unr_ae η)
  refine ⟨B₁ ∪ B₂, fun P hP o g hg => ?_⟩
  have o₁ : Off B₁ P := fun p m => o p (Finset.mem_union_left _ m)
  have o₂ : Off B₂ P := fun p m => o p (Finset.mem_union_right _ m)
  have s := SolubleTowers.InductionMatching.sat_one η (h₂ P hP o₂)
  by_cases gk : g ∈ Gal k
  · have hw : g ∈ WW k P := (hW P hP).le ⟨hg, gk⟩
    have e := h₁ P hP o₁ g hw
    rw [s, subgroupExtendByZero_of_mem₂ _ gk] at e
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at e
    have s' : satI {o1 η} (PolarisedDeformation.pt k P hP).v = _ := s
    simp only [tf, multisetTrace, exF]
    rw [dif_pos ⟨hP, hw⟩, s', subgroupExtendByZero_of_mem₂ _ gk]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, e, zpow_neg, inv_inv]
  · have hw : g ∉ WW k P := fun m => gk (SolubleTowers.InductionMatching.W_le P hP m)
    simp only [tf, multisetTrace, exF]
    rw [dif_neg fun h => hw h.2, subgroupExtendByZero_of_not_mem _ gk]

theorem finiteLevel_character_inv {χ : Gal k →* ℂˣ} (h : SolubleTowers.HasFiniteLevel₅ χ) : SolubleTowers.HasFiniteLevel₅ χ⁻¹ := by
  obtain ⟨N, f, hN⟩ := h
  exact ⟨N, f, fun g m => by rw [MonoidHom.inv_apply, hN g m, inv_one]⟩

theorem cheb_zero (M : Fld) (f : Gal F → ℂ) (fM : FiniteDimensional ℚ M) (gM : GalOver F M)
    (hf : ∀ g h : Gal F, (h : G) ∈ Gal M → f (g * h) = f g) (z : AgreeAtAlmostAllPrimes F (exF f) 0) : f = 0 := by
  obtain ⟨B, hB⟩ := z
  funext ⟨g, hg⟩
  obtain ⟨P, hP, off, -, φ, hφ, e⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F M fM gM g hg (B.filter Nat.Prime)
    fun p m => (Finset.mem_filter.1 m).2
  have o : Off B P := fun p m pp => off p (Finset.mem_filter.2 ⟨m, pp⟩)
  have hw : φ ∈ WW F P := Subgroup.subset_closure hφ
  have v := hB P hP o φ hw
  simp only [exF] at v
  rw [subgroupExtendByZero_of_mem₂ _ hφ.1] at v
  have d : (⟨g, hg⟩ : Gal F) = ⟨φ, hφ.1⟩ * (⟨φ, hφ.1⟩⁻¹ * ⟨g, hg⟩) := by rw [mul_inv_cancel_left]
  have gh : ((⟨φ, hφ.1⟩⁻¹ * ⟨g, hg⟩ : Gal F) : G) ∈ Gal M := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]; exact e
  rw [d, hf _ _ gh]
  simpa using v
end ArtinChebotarevVanishing

theorem auG (hA : SolubleTowers.ArtinReciprocityForCharacters) (hF : FsA) : AuG := by
  intro F k _ _ l
  have hW := (hF F k l).2.1
  refine ⟨fun ψ hψ => ?_, fun η hη => ?_, fun M f fM gM hf z => ArtinChebotarevVanishing.cheb_zero M f fM gM hf z⟩
  · obtain ⟨η, a, -⟩ := (hA k).1 ψ⁻¹ (ArtinChebotarevVanishing.finiteLevel_character_inv hψ)
    refine ⟨η, SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity hA (ArtinChebotarevVanishing.finiteLevel_character_inv hψ) a, ?_⟩
    have := ArtinChebotarevVanishing.trace_function_heckeCharacter_eq_inv_ae hA hW (ArtinChebotarevVanishing.finiteLevel_character_inv hψ) a
    have e : (fun g => ((ψ⁻¹⁻¹ g : ℂˣ) : ℂ)) = fun g => ((ψ g : ℂˣ) : ℂ) :=
      funext fun g => by rw [MonoidHom.inv_apply, MonoidHom.inv_apply, inv_inv]
    rwa [e] at this
  · obtain ⟨χ, hχ, a⟩ := (hA k).2.1 η hη
    exact ⟨χ⁻¹, ArtinChebotarevVanishing.finiteLevel_character_inv hχ, ArtinChebotarevVanishing.trace_function_heckeCharacter_eq_inv_ae hA hW hχ a⟩
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent.SupercuspidalWeilCharacters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction AutomorphicRepresentationsGL.La

theorem tr_of {k : Fld} [NumberField k] {c : G} (hc : IsCx c) (H : CMBaseChange.complexConjAgreeOn c k) : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := by
  by_cases h : ∀ x ∈ k, c x = x
  · left
    refine ⟨fun v => ?_⟩
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext a
    obtain ⟨φ₁, e⟩ := ext_emb (k := k) v.embedding
    obtain ⟨c₁, h₁⟩ := exists_conj φ₁
    have x1 : c₁ (a : Qb) = a := (H c₁ ⟨φ₁, h₁⟩ _ a.2).trans (h _ a.2)
    show (starRingEnd ℂ) (v.embedding a) = v.embedding a
    rw [← e, ← h₁, x1]
  · right
    simp only [not_forall] at h
    obtain ⟨x, hx, ne⟩ := h
    have : IsTotallyComplex k := ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff] at r
      obtain ⟨φ₁, e⟩ := ext_emb (k := k) v.embedding
      obtain ⟨c₁, h₁⟩ := exists_conj φ₁
      have a : (starRingEnd ℂ) (v.embedding ⟨x, hx⟩) = v.embedding ⟨x, hx⟩ := RingHom.congr_fun r ⟨x, hx⟩
      have b : φ₁ (c₁ x) = φ₁ x := by
        rw [h₁, show φ₁ x = v.embedding ⟨x, hx⟩ from e ⟨x, hx⟩, a]
      exact ne ((H c₁ ⟨φ₁, h₁⟩ x hx).symm.trans (φ₁.injective b))⟩
    exact CMBaseChange.isCMField_of_complexConjAgreeOn hc H

theorem cm_of {k : Fld} [NumberField k] {c : G} (hc : IsCx c) (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) : CMBaseChange.complexConjAgreeOn c k := by
  rcases t with t | t
  · intro c' h' x hx
    have p := plus_self (k := k) inferInstance t
    rw [mem_Gal.1 (P.cx p h') x hx, mem_Gal.1 (P.cx p hc) x hx]
  · haveI := t
    exact CMBaseChange.complexConjAgreeOn_of_isCMField hc

def FixedByComplexConjugations (E : Fld) : Prop := ∀ c, IsCx c → c ∈ Gal E

theorem tr_le {k k' : Fld} [NumberField k] [NumberField k'] (le : k ≤ k') (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k') : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := by
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  exact tr_of hc fun c' h' x hx => cm_of hc t c' h' x (le hx)

theorem tr_sup {k E M : Fld} [NumberField k] [NumberField M] (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (r : FixedByComplexConjugations E) (e : M = k ⊔ E) : TotallyRealFunctoriality.IsTotallyRealOrCM₂ M := by
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have : M ≤ CMBaseChange.complexConjAgreeField c := e ▸ sup_le (fun x hx c' h' => cm_of hc t c' h' x hx) fun x hx c' h' => by
    rw [mem_Gal.1 (r c' h') x hx, mem_Gal.1 (r c hc) x hx]
  exact tr_of hc fun c' h' x hx => this hx c' h'

theorem ex_plus' {K F' : Fld} [NumberField K] [NumberField F'] (g : GalOver K F') (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F') :
    ∃ K₀ : Fld, FiniteDimensional ℚ K₀ ∧ K₀ ≤ K ∧ FixedByComplexConjugations K₀ ∧ GalOver K₀ F' := by
  obtain ⟨K₀, p⟩ := ex_plus (k := K) inferInstance (tr_le g.1 t)
  obtain ⟨F₀, q⟩ := ex_plus (k := F') inferInstance t
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  refine ⟨K₀, P.fd p, P.le p, fun c h => P.cx p h, (P.le p).trans g.1, fun s hs h hh => ?_⟩
  by_cases a : s ∈ Gal K
  · exact g.2 s a h hh
  · have := g.2 _ (P.two p hc hs a) _ (P.nml q (inv_mem (P.cx q hc)) hh)
    simpa [mul_assoc] using this

theorem exists_field_prescribed_at_two_places (a21 : SolvableExtPrescribedCompletions) (F A M M' : Fld) [NumberField F] (r : FixedByComplexConjugations F) (fA : FiniteDimensional ℚ A) (gA : GalOver F A)
    (fM : FiniteDimensional ℚ M) (fM' : FiniteDimensional ℚ M') (gM : GalOver F M) (gM' : GalOver F M')
    (P P' : Ideal Zb) (hP : P.IsMaximal) (hP' : P'.IsMaximal) : ∃ E : Fld, FiniteDimensional ℚ E ∧ GalOver F E ∧ LinearlyDisjointFromGalois F E A ∧ FixedByComplexConjugations E ∧
      AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc M P ∧ ((PolarisedDeformation.pt F P' hP').v ≠ (PolarisedDeformation.pt F P hP).v → AutomorphyLiftingStatement.loc E P' = AutomorphyLiftingStatement.loc M' P') := by
  have nm : ∀ (N : Fld) (Q : Ideal Zb), GalOver F N → ∀ g ∈ AutomorphyLiftingStatement.loc F Q, ∀ h ∈ AutomorphyLiftingStatement.loc N Q, g * h * g⁻¹ ∈ AutomorphyLiftingStatement.loc N Q :=
    fun N Q gN g hg h hh => ⟨(Dec Q).mul_mem ((Dec Q).mul_mem hg.1 hh.1) ((Dec Q).inv_mem hg.1), gN.2 g hg.2 h hh.2⟩
  obtain ⟨E, ⟨le, fE, nE, -⟩, dE, lE, rE⟩ := a21 F A fA gA {(PolarisedDeformation.pt F P hP).v, (PolarisedDeformation.pt F P' hP').v} Finset.univ
    (fun v => if v = (PolarisedDeformation.pt F P hP).v then P else P') (fun v => if v = (PolarisedDeformation.pt F P hP).v then M else M') (fun _ => True)
    (fun v hv => by
      by_cases e : v = (PolarisedDeformation.pt F P hP).v
      · rw [if_pos e, if_pos e]
        exact ⟨hP, by rw [e]; rfl, gM.1, fM, nm M P gM⟩
      · rw [if_neg e, if_neg e]
        have e' : v = (PolarisedDeformation.pt F P' hP').v := by simpa [e] using hv
        exact ⟨hP', by rw [e']; rfl, gM'.1, fM', nm M' P' gM'⟩)
  refine ⟨E, fE, ⟨le, fun g hg h hh => ?_⟩, dE, fun c hc => ?_, ?_, fun ne => ?_⟩
  · exact nE.conj_mem ⟨h, Gal_anti le hh⟩ hh ⟨g, hg⟩
  · have m := r c hc
    obtain ⟨φ, hc⟩ := hc
    refine (rE _ (Finset.mem_univ _) ?_ c ⟨φ, rfl, hc⟩).2 trivial
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext a
    show (starRingEnd ℂ) (φ a) = φ a
    rw [← hc, mem_Gal.1 m a a.2]
  · simpa using lE (PolarisedDeformation.pt F P hP).v (by simp)
  · simpa [ne] using lE (PolarisedDeformation.pt F P' hP').v (by simp)

theorem gal_self (F : Fld) : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩

theorem fields (a21 : SolvableExtPrescribedCompletions) {K F' : Fld} [NumberField K] [NumberField F'] (g : GalOver K F') (t : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F')
    (P : Ideal Zb) (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal K) (ns : s ∉ Gal F') :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ FixedByComplexConjugations E ∧ (∃ s' ∈ Gal E, s'⁻¹ * s ∈ Gal F') ∧ AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc F' P ∧
      ∃ t ∈ Gal F', AutomorphyLiftingStatement.loc E (t • P) = AutomorphyLiftingStatement.loc F' (t • P) ∧ ∀ g ∈ Gal E, t • P ≠ g • P := by
  obtain ⟨K₀, f₀, l₀, r₀, g₀⟩ := ex_plus' g t
  haveI := nf K₀
  obtain ⟨E₁, f₁, g₁, d₁, r₁, e₁, -⟩ := exists_field_prescribed_at_two_places a21 K₀ F' F' F' r₀ inferInstance g₀ inferInstance inferInstance g₀ g₀ P P hP hP
  haveI := nf E₁
  obtain ⟨h₁, m₁, n₁⟩ := d₁ s (Gal_anti l₀ hs)
  have gN : GalOver E₁ (F' ⊔ E₁) := ⟨le_sup_right, fun a ha h hh => by
    obtain ⟨x, y⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨g₀.2 a (Gal_anti g₁.1 ha) h x, mul_mem (mul_mem ha y) (inv_mem ha)⟩⟩
  obtain ⟨p, pp, hp⟩ := LocalLanglandsCorrespondence.pg.ex_prime (PolarisedDeformation.pt E₁ P hP).v
  obtain ⟨P', hP', off, -, φ, hφ, eφ⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ E₁ (F' ⊔ E₁) inferInstance gN h₁ m₁ {p} (by simpa using pp)
  have ne : (PolarisedDeformation.pt E₁ P' hP').v ≠ (PolarisedDeformation.pt E₁ P hP).v := fun e => off p (by simp) (by
    rw [← e] at hp
    have : algebraMap (𝓞 E₁) Zb (p : 𝓞 E₁) ∈ P' := hp
    simpa using this)
  obtain ⟨E, fE, gE, dE, rE, eE, eE'⟩ := exists_field_prescribed_at_two_places a21 E₁ (F' ⊔ E₁) E₁ (F' ⊔ E₁) r₁ inferInstance gN f₁ inferInstance
    (gal_self _) gN P P' hP hP'
  have φD : φ ∈ AutomorphyLiftingStatement.loc E₁ P' := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt E₁ P' hP')).2 (Subgroup.subset_closure hφ)
  have φE : φ ∉ Gal E := fun m => by
    have a : φ ∈ AutomorphyLiftingStatement.loc (F' ⊔ E₁) P' := eE' ne ▸ (⟨φD.1, m⟩ : φ ∈ AutomorphyLiftingStatement.loc E P')
    have b : h₁ ∈ Gal F' := by simpa using mul_mem (mem_Gal_sup.1 a.2).1 (mem_Gal_sup.1 eφ).1
    exact ns (by simpa using mul_mem b n₁)
  obtain ⟨h₂, m₂, n₂⟩ := dE h₁ m₁
  obtain ⟨h₃, m₃, n₃⟩ := dE φ φD.2
  obtain ⟨tF, tE⟩ := mem_Gal_sup.1 n₃
  have tn : h₃⁻¹ * φ ∉ Gal E := fun m => φE (by simpa using mul_mem m₃ m)
  generalize h₃⁻¹ * φ = τ at tF tE tn
  have eP := eE.trans e₁
  refine ⟨E, fE, rE, ⟨h₂, m₂, by simpa [mul_assoc] using mul_mem (mem_Gal_sup.1 n₂).1 n₁⟩, eP, τ, tF, ?_, fun a ha e => tn ?_⟩
  · have dc : ∀ x : G, x ∈ Dec (τ • P) ↔ τ⁻¹ * x * τ ∈ Dec P := fun x => by
      simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    have cE : ∀ x : G, x ∈ Gal E ↔ τ⁻¹ * x * τ ∈ Gal E := fun x =>
      ⟨fun m => by simpa using gE.2 _ (inv_mem tE) x m, fun m => by simpa [mul_assoc] using gE.2 _ tE _ m⟩
    have cF : ∀ x : G, x ∈ Gal F' ↔ τ⁻¹ * x * τ ∈ Gal F' := fun x => by
      rw [mul_mem_cancel_right tF, mul_mem_cancel_left (inv_mem tF)]
    ext x
    have := SetLike.ext_iff.1 eP (τ⁻¹ * x * τ)
    simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at this ⊢
    rw [dc, cE, cF]
    exact this
  · have d : a⁻¹ * τ ∈ AutomorphyLiftingStatement.loc E₁ P := ⟨by
      show (a⁻¹ * τ) • P = P
      rw [mul_smul, e, inv_smul_smul], (Gal E₁).mul_mem ((Gal E₁).inv_mem (Gal_anti gE.1 ha)) tE⟩
    rw [← eE] at d
    simpa using mul_mem ha d.2
end NonSolubleDescent.SupercuspidalWeilCharacters
end
end
