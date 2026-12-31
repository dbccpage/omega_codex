import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitPlaceIsometry
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Pn
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.UnitarityOfLifts (xu yy uu U unitaryNormalisation_unitary f_eq)
section
variable {K : Fld} [NumberField K]
theorem exponent_twist_of_unitary (y : ℝ) (ξ : CF K) (u : ξ.f.Unitary) : yy (twF y ξ) = y := by
  have : Nonempty (Pl K) := inferInstance
  let w₀ : Pl K := Classical.arbitrary _
  let r : ℝ := y + xu (twF y ξ)
  have e : uu (twF y ξ) = ξ.f.twAbs (r : ℂ) := by
    show (ξ.f.twAbs (y : ℂ)).twAbs (xu (twF y ξ) : ℂ) = _
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw]; simp only [r]; push_cast; rfl
  have p : 0 < dm (localComponentClass ξ.f w₀) := by rw [rank_localComponent]; exact ξ.2
  have e1 := cc_unit (unitaryNormalisation_unitary (twF y ξ)) w₀
  have e2 := ex_tw_nu p (cc_unit u w₀) r
  have e3 : localComponentClass (uu (twF y ξ)) w₀ = tw (nu _ (r : ℂ)) (localComponentClass ξ.f w₀) := by rw [e]; exact localComponent_twAbs _ _ _
  rw [e3] at e1
  have r0 : r = 0 := by
    have := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e1 e2
    linarith
  have : xu (twF y ξ) = -y := by simp only [r] at r0; linarith
  simp only [yy, this, neg_neg]
def pr (A : Isob K) : Multiset (CF K × ℝ) := A.map fun π => (U π, yy π)
def mk (L : Multiset (CF K × ℝ)) : Isob K := L.map fun p => twF p.2 p.1
theorem mk_pr_eq_self (A : Isob K) : mk (pr A) = A := by
  simp only [mk, pr, Multiset.map_map, Function.comp_def, absTwist_unitaryPart, Multiset.map_id']
theorem pr_mk_of_unitary {L : Multiset (CF K × ℝ)} (h : ∀ p ∈ L, p.1.f.Unitary) : pr (mk L) = L := by
  simp only [mk, pr, Multiset.map_map, Function.comp_def]
  refine (Multiset.map_congr rfl fun p m => ?_).trans (Multiset.map_id' L)
  rw [U_twF _ _ (h p m), exponent_twist_of_unitary _ _ (h p m)]
theorem unitary_of_mem_pr (A : Isob K) : ∀ p ∈ pr A, p.1.f.Unitary := fun p m => by
  obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 m
  exact unitaryNormalisation_unitary π
def cjP (σ : K ≃+* K) (p : CF K × ℝ) : CF K × ℝ := (cf (p.1.f.cj σ) p.1.2, p.2)
def pc (L : Multiset (CF K × ℝ)) (y : ℝ) : Isob K := (L.filter fun p => p.2 = y).map Prod.fst
theorem unitary_exponent_piece {L : Multiset (CF K × ℝ)} (h : ∀ p ∈ L, p.1.f.Unitary) (y : ℝ) : Unit (pc L y) := fun π m => by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
  exact h p (Multiset.mem_of_mem_filter hp)
theorem cjI_pc_eq_of_map_cjP_eq {σ : K ≃+* K} {L : Multiset (CF K × ℝ)} (h : L.map (cjP σ) = L) (y : ℝ) : cjI σ (pc L y) = pc L y := by
  conv_rhs => rw [← h]
  simp only [BaseChangeAndInduction.cjI, pc, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  rfl
theorem mk_eq_sum_twist_piece (L : Multiset (CF K × ℝ)) (E : Finset ℝ) (h : ∀ p ∈ L, p.2 ∈ E) : mk L = ∑ y ∈ E, twA y (pc L y) := by
  induction L using Multiset.induction_on with
  | empty => simp [mk, pc, twA]
  | cons a L ih =>
    have e : ∀ y, twA y (pc (a ::ₘ L) y) = (if a.2 = y then {twF a.2 a.1} else 0) + twA y (pc L y) := fun y => by
      by_cases c : a.2 = y
      · subst c; simp [pc, twA]
      · simp [pc, twA, c]
    simp only [e, Finset.sum_add_distrib]
    rw [← ih fun p m => h p (Multiset.mem_cons_of_mem m), Finset.sum_ite_eq, if_pos (h a (Multiset.mem_cons_self _ _))]
    simp [mk]
theorem satake_conj_twist_eventually_eq (I : In) (σ : K ≃+* K) (ξ : CF K) (u : ξ.f.Unitary) (y : ℝ) : ∀ᶠ v in cofinite,
    sat ((twF y (cf (ξ.f.cj σ) ξ.2)).f.loc (plE σ v)) = sat ((twF y ξ).f.loc v) := by
  have e1 := UnitarityOfLifts.glob_sph I.glob ξ
  have e2 := (plE σ).injective.tendsto_cofinite.eventually (UnitarityOfLifts.glob_sph I.glob (cf (ξ.f.cj σ) ξ.2))
  filter_upwards [e1, e2] with v h1 h2
  have s1 := AutomorphicTensorProduct.Sl.sph_abs (π := ξ.f) (y : ℂ) h1
  have s2 := AutomorphicTensorProduct.Sl.sph_abs (π := ξ.f.cj σ) (y : ℂ) h2
  show sat (((ξ.f.cj σ).twAbs (y : ℂ)).loc (plE σ v)) = sat ((ξ.f.twAbs (y : ℂ)).loc v)
  rw [sat_twAbs I ξ.2 _ h2 s2, sat_twAbs I ξ.2 _ h1 s1, satake_conj_loc I.glob I.exp σ ξ.f ξ.2 u v h1,
    show SymplecticTransfer.qv (plE σ v) = SymplecticTransfer.qv v from (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm]
end
section
variable {k k1 : Fld} [NumberField k] [NumberField k1] {d : ℕ} {s : G} {σ : k1 ≃+* k1} {η : Hecke k}
theorem stab (I : In) (SM : StrongMultiplicityOneNonunitary) (C : CycExt k k1 d s σ η) {A1 : Isob k1} (t : Pl k → Multiset ℂ)
    (sat1 : ∀ᶠ w in cofinite, satI A1 w = (t (und C.le w)).map (· ^ fd C.le w)) : (pr A1).map (cjP σ) = pr A1 := by
  set L := pr A1 with hL
  have uL : ∀ p ∈ L.map (cjP σ), p.1.f.Unitary := fun p m => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (unitary_of_mem_pr A1 q hq) σ
  have key : ∀ᶠ v in cofinite, satI (mk (L.map (cjP σ))) (plE σ v) = satI A1 (plE σ v) := by
    have ev : ∀ᶠ v in cofinite, ∀ p ∈ L.toFinset, sat ((twF p.2 (cf (p.1.f.cj σ) p.1.2)).f.loc (plE σ v)) =
        sat ((twF p.2 p.1).f.loc v) := (Filter.eventually_all_finset _).2 fun p m =>
      satake_conj_twist_eventually_eq I σ p.1 (unitary_of_mem_pr A1 p (Multiset.mem_toFinset.1 m)) p.2
    have ev3 := (plE σ).injective.tendsto_cofinite.eventually sat1
    filter_upwards [ev, sat1, ev3] with v h1 h2 h3
    rw [h3, placeUnder_placeEquiv C, residueDegree_placeEquiv C, ← h2]
    conv_rhs => rw [← mk_pr_eq_self A1, ← hL]
    unfold satI mk
    rw [Multiset.map_map, Multiset.bind_map, Multiset.bind_map]
    exact Multiset.bind_congr fun p m => h1 p (Multiset.mem_toFinset.2 m)
  have e : mk (L.map (cjP σ)) = A1 := SM k1 _ _ (by
    have := (plE σ).symm.injective.tendsto_cofinite.eventually key
    simpa using this)
  have := congrArg pr e
  rwa [pr_mk_of_unitary uL] at this
end
end AutomorphicTensorProduct.Pn
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Pn
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k1 : Fld} [NumberField k] [NumberField k1] {d : ℕ} {s : G} {σ : k1 ≃+* k1} {η : Hecke k}
theorem isWeakBaseChange_twist (I : In) (h : k ≤ k1) {X : Isob k} {A : Isob k1} (y : ℝ) (w0 : WBC h X A) : WBC h (twA y X) (twA y A) := by
  filter_upwards [w0, sph_ev I A, sph_ev I (twA y A), eventually_placeUnder (h := h) (sph_ev I X), eventually_placeUnder (h := h) (sph_ev I (twA y X))]
    with w a b c d e
  rw [isobaricSatake_absTwist I y b c, a, isobaricSatake_absTwist I y d e, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_pow]
  rw [qv_eq_qv_placeUnder_pow_residueDegree h w, cpow_pow (SymplecticTransfer.residueCard_pos₃ _)]
theorem spherical_twist_of_spherical {A : Isob k} {v : Pl k} (y : ℝ) (h : SphI A v) : SphI (twA y A) v := fun π m => by
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
  exact AutomorphicTensorProduct.Sl.sph_abs (y : ℂ) (h ρ hρ)
theorem spherical_of_spherical_twist {A : Isob k} {v : Pl k} (y : ℝ) (h : SphI (twA y A) v) : SphI A v := fun π m => by
  have := AutomorphicTensorProduct.Sl.sph_abs (π := (twF y π).f) ((-y : ℝ) : ℂ) (h _ (Multiset.mem_map_of_mem _ m))
  have e : (twF y π).f.twAbs ((-y : ℝ) : ℂ) = π.f := by
    show (π.f.twAbs (y : ℂ)).twAbs ((-y : ℝ) : ℂ) = π.f
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_neg π.f y
  rwa [e] at this
def IsSplitExactDescent (C : CycExt k k1 d s σ η) (X : Isob k) (A : Isob k1) : Prop := WBC C.le X A ∧
  (∀ v w e, und C.le w = v → SplitIn C.le v → IsSplitCompletionIso (incl C.le) v w e → isobaricSupport A w = (isobaricSupport X v).map (pull e.symm.toRingHom)) ∧
  ∀ v w, und C.le w = v → SplitIn C.le v → SphI A w → SphI X v
theorem isSplitExactDescent_zero (C : CycExt k k1 d s σ η) : IsSplitExactDescent C 0 0 :=
  ⟨.of_forall fun w => by simp [satI], fun v w e _ _ _ => by simp [isobaricSupport], fun v w _ _ _ π m => by simp at m⟩
theorem isobaric_support_add {K : Fld} [NumberField K] (A B : Isob K) (v : Pl K) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v := Multiset.add_bind _ _ _
theorem isobaric_spherical_add_iff₂ {A B : Isob k} {v : Pl k} : SphI (A + B) v ↔ SphI A v ∧ SphI B v := by
  simp only [SphI, Multiset.mem_add]
  exact ⟨fun h => ⟨fun π m => h π (Or.inl m), fun π m => h π (Or.inr m)⟩, fun h π m => m.elim (h.1 π) (h.2 π)⟩
theorem isSplitExactDescent_add (C : CycExt k k1 d s σ η) {X X' : Isob k} {A A' : Isob k1} (h : IsSplitExactDescent C X A) (h' : IsSplitExactDescent C X' A') : IsSplitExactDescent C (X + X') (A + A') := by
  refine ⟨?_, fun v w e a b c => ?_, fun v w a b c => ?_⟩
  · filter_upwards [h.1, h'.1] with w a b
    rw [isobaricSatake_add₄, isobaricSatake_add₄, a, b, Multiset.map_add]
  · rw [isobaric_support_add, isobaric_support_add, h.2.1 v w e a b c, h'.2.1 v w e a b c, Multiset.map_add]
  · have := isobaric_spherical_add_iff₂.1 c
    exact isobaric_spherical_add_iff₂.2 ⟨h.2.2 v w a b this.1, h'.2.2 v w a b this.2⟩
theorem isSplitExactDescent_sum (C : CycExt k k1 d s σ η) {ι : Type} (E : Finset ι) (X : ι → Isob k) (A : ι → Isob k1)
    (h : ∀ i ∈ E, IsSplitExactDescent C (X i) (A i)) : IsSplitExactDescent C (∑ i ∈ E, X i) (∑ i ∈ E, A i) := by
  induction E using Finset.induction_on with
  | empty => simpa using isSplitExactDescent_zero C
  | insert a E ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isSplitExactDescent_add C (h a (Finset.mem_insert_self _ _)) (ih fun i m => h i (Finset.mem_insert_of_mem m))
theorem isSplitExactDescent_twist (I : In) (F : Fl) (C : CycExt k k1 d s σ η) (hd : d.Prime) {X : Isob k} {A : Isob k1} (y : ℝ) (h : IsSplitExactDescent C X A) :
    IsSplitExactDescent C (twA y X) (twA y A) := by
  refine ⟨isWeakBaseChange_twist I C.le y h.1, fun v w e a b c => ?_, fun v w a b c => spherical_twist_of_spherical y (h.2.2 v w a b (spherical_of_spherical_twist y c))⟩
  have tp := (TP_of_split_place F.places C hd a b c).symm
  rw [isobaricSupport_absTwist, isobaricSupport_absTwist, h.2.1 v w e a b c, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => (pull_twist_nu tp _ c).symm
variable [IsCMField k] [IsCMField k1]
theorem isSplitExactDescent_of_isWeakBaseChange (I : In) (F : Fl) (C : CycExt k k1 d s σ η) (hd : d.Prime) (uk : IsUnramifiedCMField k) (u1 : IsUnramifiedCMField k1) {X : Isob k} {A : Isob k1}
    (uX : Unit X) (uA : Unit A) (w0 : WBC C.le X A) : IsSplitExactDescent C X A := by
  obtain ⟨ex, sp⟩ := (I.locS k k1 d s σ η C hd uk u1 X A uX uA).2 w0
  refine ⟨w0, fun v w e _ _ c => ex v w e c, fun v w a b c => ?_⟩
  have un : η.Unr v := fun u _ => by
    rw [(splitIn_iff C hd v).1 b]; rfl
  have := (sp w).2.1
  rw [a] at this
  exact this un c
theorem desc (I : In) (F : Fl) (SM : StrongMultiplicityOneNonunitary) (C : CycExt k k1 2 s σ η) (uk : IsUnramifiedCMField k) (u1 : IsUnramifiedCMField k1) {A1 : Isob k1}
    (t : Pl k → Multiset ℂ) (sat1 : ∀ᶠ w in cofinite, satI A1 w = (t (und C.le w)).map (· ^ fd C.le w)) :
    ∃ X : Isob k, IsSplitExactDescent C X A1 := by
  have hst := stab I SM C t sat1
  have uL := unitary_of_mem_pr A1
  have hF : Formal C := I.desc k k1 2 s σ η C Nat.prime_two uk u1
  have ex : ∀ y, ∃ X, Unit X ∧ WBC C.le X (pc (pr A1) y) := fun y =>
    hF.2.2.1 _ (unitary_exponent_piece uL y) (cjI_pc_eq_of_map_cjP_eq hst y)
  choose Xd uX wX using ex
  let E := ((pr A1).map Prod.snd).toFinset
  have e : A1 = ∑ y ∈ E, twA y (pc (pr A1) y) := (mk_pr_eq_self A1).symm.trans (mk_eq_sum_twist_piece (pr A1) E fun p m =>
    Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ m))
  have H := isSplitExactDescent_sum C E (fun y => twA y (Xd y)) (fun y => twA y (pc (pr A1) y)) fun y _ =>
    isSplitExactDescent_twist I F C Nat.prime_two y (isSplitExactDescent_of_isWeakBaseChange I F C Nat.prime_two uk u1 (uX y) (unitary_exponent_piece uL y) (wX y))
  rw [← e] at H
  exact ⟨_, H⟩
end AutomorphicTensorProduct.Pn
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Pn
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def RS (ε1 ε2 : ℂ) (S : Multiset ℂ) : Multiset ℂ := ∑ g : G4, S.map (· * (ε1 ^ g.1.val * ε2 ^ g.2.val))
theorem add_map_neg_eq_of_map_sq_eq {U U' : Multiset ℂ} (h : U.map (· ^ 2) = U'.map (· ^ 2)) : U + U.map Neg.neg = U' + U'.map Neg.neg := by
  have := tensor_add_map_neg_eq_of_sq (S := {1}) (S' := {1}) rfl h
  simpa [tens] using this
theorem RS_eq_two_smul_add_map_neg {ε1 ε2 : ℂ} (e1 : ε1 = 1 ∨ ε1 = -1) (e2 : ε2 = 1 ∨ ε2 = -1) (h : ¬ (ε1 = 1 ∧ ε2 = 1))
    (S : Multiset ℂ) : RS ε1 ε2 S = 2 • (S + S.map Neg.neg) := by
  have t1 : S.map (· * (1 : ℂ)) = S := by simp
  have tn : S.map (· * (-1 : ℂ)) = S.map Neg.neg := by simp
  have e : RS ε1 ε2 S = S.map (· * 1) + S.map (· * ε2) + (S.map (· * ε1) + S.map (· * (ε1 * ε2))) := by
    unfold RS; rw [sum_kleinFour]
    simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one]
  rw [e]
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ h
  · rw [one_mul, t1, tn]; abel
  · rw [mul_one, t1, tn]; abel
  · rw [show (-1 : ℂ) * -1 = 1 by ring, t1, tn]; abel
theorem four_S {ε1 ε2 : ℂ} (e1 : ε1 = 1 ∨ ε1 = -1) (e2 : ε2 = 1 ∨ ε2 = -1) {SX SY T : Multiset ℂ}
    (hX : (ε1 = 1 → SX = T) ∧ SX.map (· ^ 2) = T.map (· ^ 2)) (hY : (ε2 = 1 → SY = T) ∧ SY.map (· ^ 2) = T.map (· ^ 2)) :
    RS ε1 ε2 SX = RS ε1 ε2 SY := by
  by_cases h : ε1 = 1 ∧ ε2 = 1
  · rw [hX.1 h.1, hY.1 h.2]
  · rw [RS_eq_two_smul_add_map_neg e1 e2 h, RS_eq_two_smul_add_map_neg e1 e2 h, add_map_neg_eq_of_map_sq_eq (hX.2.trans hY.2.symm)]
variable {k : Fld} [NumberField k] {η1 η2 : Hecke k}
theorem satake_character_orbit_sum_eventually_eq (hG : Glob) (Y : Isob k) : ∀ᶠ v in cofinite, satI (OrbitSum₃ (biquadraticTwistAction η1 η2) Y) v =
    ∑ g : G4, (satI Y v).map (· * ((hk η1 η2 g).loc v (SymplecticTransfer.unif v) : ℂ)) := by
  have ev : ∀ᶠ v in cofinite, ∀ y ∈ Y.toFinset, ∀ g : G4, (y.f.loc v).Sph ∧ ((y.f.tw (hk η1 η2 g)).loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun y _ => Filter.eventually_all.2 fun g =>
      (UnitarityOfLifts.glob_sph hG y).and (UnitarityOfLifts.glob_sph hG (biquadraticTwistAction η1 η2 g y))
  filter_upwards [ev] with v hv
  unfold OrbitSum₃
  rw [satake_finset_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold satI
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun y hy => ?_
  have hs := hv y (Multiset.mem_toFinset.2 hy) g
  show sat ((y.f.tw (hk η1 η2 g)).loc v) = _
  rw [SupportCharacterSeparation.sat_tw hG y.f y.2 (hk η1 η2 g) hs.1 hs.2]
theorem spherical_twist_of_loc_eq_one {n : ℕ} {π : Cusp k (Fin n)} (χ : Hecke k) {v : Pl k} (hχ : ∀ x, (χ.loc v x : ℂ) = 1) (h : (π.loc v).Sph) :
    ((π.tw χ).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds k n (π.tw χ) v).2.2.1 _ ((LocalCoefficients.locF_holds k n π v).2.2.2.1 χ)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show (((((χ.loc v).comp Matrix.GeneralLinearGroup.det) κ : _) : ℂ) • (π.loc v).π κ) y = y
  rw [MonoidHom.comp_apply, hχ]; simpa using b κ hκ
variable (h1 : ∀ x, (η1.χ x : ℂ) ^ 2 = 1) (h2 : ∀ x, (η2.χ x : ℂ) ^ 2 = 1)
include h1 h2
theorem Gs_actC_eq_of_satI (SM : StrongMultiplicityOneNonunitary) (hG : Glob) {X Y : Isob k} (t : Pl k → Multiset ℂ)
    (hX : ∀ᶠ v in cofinite, ((η1.loc v (SymplecticTransfer.unif v) : ℂ) = 1 → satI X v = t v) ∧ (satI X v).map (· ^ 2) = (t v).map (· ^ 2))
    (hY : ∀ᶠ v in cofinite, ((η2.loc v (SymplecticTransfer.unif v) : ℂ) = 1 → satI Y v = t v) ∧ (satI Y v).map (· ^ 2) = (t v).map (· ^ 2)) :
    OrbitSum₃ (biquadraticTwistAction η1 η2) X = OrbitSum₃ (biquadraticTwistAction η1 η2) Y := SM k _ _ (by
  filter_upwards [hX, hY, satake_character_orbit_sum_eventually_eq hG X, satake_character_orbit_sum_eventually_eq hG Y] with v hx hy sx sy
  rw [sx, sy]
  have c : ∀ g : G4, ((hk η1 η2 g).loc v (SymplecticTransfer.unif v) : ℂ) =
      (η1.loc v (SymplecticTransfer.unif v) : ℂ) ^ g.1.val * (η2.loc v (SymplecticTransfer.unif v) : ℂ) ^ g.2.val := fun g => heckeCharProduct_loc η1 η2 g v _
  simp only [c]
  exact four_S (BaseChangeAndInduction.TwistActionPoleCount.sq_one (loc_sq h1 v _)) (BaseChangeAndInduction.TwistActionPoleCount.sq_one (loc_sq h2 v _)) hx hy)
theorem sph_act (M : Multiset (CF k × G4)) (v : Pl k) (h2v : η2.loc v = 1)
    (hs : SphI (M.map fun p => biquadraticTwistAction η1 η2 p.2 p.1) v) : SphI (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) v := fun π m => by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
  have g : (p.2 + (0, p.2.2) : G4) = (p.2.1, 0) := by
    obtain ⟨a, b⟩ := p.2; revert a b; decide
  have e : biquadraticTwistAction η1 η2 (p.2.1, 0) p.1 = biquadraticTwistAction η1 η2 (0, p.2.2) (biquadraticTwistAction η1 η2 p.2 p.1) := by
    rw [biquadraticTwistAction_add h1 h2, g]
  rw [e]
  refine spherical_twist_of_loc_eq_one (π := (biquadraticTwistAction η1 η2 p.2 p.1).f) (hk η1 η2 (0, p.2.2)) (fun x => ?_)
    (hs _ (Multiset.mem_map_of_mem (fun p : CF k × G4 => biquadraticTwistAction η1 η2 p.2 p.1) hp))
  rw [heckeCharProduct_loc, h2v]; simp
end AutomorphicTensorProduct.Pn
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount AutomorphicTensorProduct.Pn
theorem quadratic_descents_patch (I : In) (F : Fl) (SM : StrongMultiplicityOneNonunitary) : PatchN := by
  intro k _ _ uk G Sp D t H
  obtain ⟨k1, _, _, s1, σ1, η1, C1, A1, u1, sat1, -⟩ := H ∅
  obtain ⟨X, dX⟩ := desc I F SM C1 uk u1 t sat1
  have h1 := BaseChangeAndInduction.TwistActionPoleCount.eta_pow F.places C1 Nat.prime_two
  have hX := sat_cond F.places C1 dX.1 t sat1
  by_contra hne
  have hno : ∀ A : Isob k, ∃ v ∈ G, ¬ (isobaricSupport A v = D v ∧ (v ∈ Sp → SphI A v)) := fun A => by
    by_contra hc
    exact hne ⟨A, fun v hv => by
      by_contra h'
      exact hc ⟨v, hv, h'⟩⟩
  choose f hfG hfD using hno
  obtain ⟨k2, _, _, s2, σ2, η2, C2, A2, u2, sat2, ex2⟩ := H (((X + twI η1 X).powerset.toFinset).image f)
  obtain ⟨Y, dY⟩ := desc I F SM C2 uk u2 t sat2
  have h2 := BaseChangeAndInduction.TwistActionPoleCount.eta_pow F.places C2 Nat.prime_two
  have hY := sat_cond F.places C2 dY.1 t sat2
  have hGs := Gs_actC_eq_of_satI h1 h2 SM I.glob t hX hY
  obtain ⟨M, m1, m2⟩ := match_ (biquadraticTwistAction η1 η2) (fun x => biquadraticTwistAction_zero x) (biquadraticTwistAction_add h1 h2) X Y hGs
  have hZ : (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) ∈ (X + twI η1 X).powerset := by
    rw [Multiset.mem_powerset, isobaricTwist_eq_map_biquadraticTwistAction (η2 := η2), ← m1, Multiset.map_map]
    refine le_map2 M _ _ _ fun p => ?_
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) p.2.1 with h | h
    · left; rw [h]; exact biquadraticTwistAction_zero _
    · right; rw [h]; rfl
  obtain ⟨hs, hD⟩ := ex2 _ (Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 hZ, rfl⟩) (hfG _)
  obtain ⟨w, hw⟩ := exists_placeUnder_eq C2.le (f (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1))
  obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C2 Nat.prime_two hw hs
  obtain ⟨d1, d2⟩ := hD w e he
  have h2v := (AutomorphicTensorProduct.splitIn_iff C2 Nat.prime_two _).1 hs
  refine hfD (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) ⟨?_, fun hp => ?_⟩
  · rw [isobaricSupport_biquadraticTwistAction_of_loc_eq_one I.glob M _ h2v, m2]
    have e1 := dY.2.1 _ w e hw hs he
    rw [d1] at e1
    exact ((Multiset.map_injective (pull_inj (x := ptV k _) (y := ptV k2 w) e.symm)) e1).symm
  · refine sph_act h1 h2 M _ h2v ?_
    rw [m2]
    exact dY.2.2 _ w hw hs (d2 hp)
end AutomorphicTensorProduct
end
end
