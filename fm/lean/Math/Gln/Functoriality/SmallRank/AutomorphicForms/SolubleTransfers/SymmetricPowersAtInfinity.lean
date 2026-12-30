import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.ConjugateSelfDualWeight
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace E3
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (ofUnitaryCusp)
def hs (s t : ℂ) (j : ℕ) : Multiset ℂ := (Multiset.range (j + 1)).map fun i : ℕ => ((j : ℂ) - i) * s + i * t
theorem hs_zero (s t : ℂ) : hs s t 0 = {0} := by simp [hs]
theorem hs_a (s t : ℂ) (j : ℕ) : hs s t (j + 1) = ((j : ℂ) + 1) * s ::ₘ (hs s t j).map (t + ·) := by
  have e : Multiset.range (j + 1 + 1) = 0 ::ₘ (Multiset.range (j + 1)).map Nat.succ := by
    show ((List.range (j + 1 + 1) : List ℕ) : Multiset ℕ) = _
    rw [List.range_succ_eq_map]; rfl
  simp only [hs, e, Multiset.map_cons, Multiset.map_map, Function.comp]
  congr 1
  · push_cast; ring
  · refine Multiset.map_congr rfl fun i _ => ?_
    push_cast; ring
theorem hs_one (s t : ℂ) : hs s t 1 = {s, t} := by
  rw [hs_a, hs_zero]; simp [Multiset.insert_eq_cons]
theorem hs_rec (s t : ℂ) (j : ℕ) : (({s, t} : Multiset ℂ).bind fun p => (hs s t (j + 1)).map (p + ·)) =
    hs s t (j + 2) + (hs s t j).map ((s + t) + ·) := by
  have e1 : (hs s t (j + 1)).map (s + ·) = ((j : ℂ) + 2) * s ::ₘ (hs s t j).map ((s + t) + ·) := by
    rw [hs_a, Multiset.map_cons, Multiset.map_map]
    congr 1
    · ring
    · exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp]; ring
  have e2 : hs s t (j + 2) = ((j : ℂ) + 2) * s ::ₘ (hs s t (j + 1)).map (t + ·) := by
    rw [hs_a s t (j + 1)]; congr 1; push_cast; ring
  simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
  rw [e1, e2, Multiset.cons_add, Multiset.cons_add, add_comm (Multiset.map (fun x => s + t + x) (hs s t j))]
section
variable {K : Fld} [NumberField K]
theorem infChar_isobaric_add (A B : Isob K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter (A + B) φ = isobaricInfinitesimalCharacter A φ + isobaricInfinitesimalCharacter B φ := Multiset.add_bind _ _ _
theorem unitary_singleton_of_unitary₂ {P : CF K} (u : P.f.Unitary) : AutomorphicTensorProduct.Unit {P} := fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u
theorem cen_inf (I : AutomorphicTensorProduct.In) (hi : InfCharTensorAdmissible) (hr : RamanujanSelberg.RkL) (up : RamanujanSelberg.Up) (adm : Adm K) {f : Cusp K (Fin 2)} (u : f.Unitary)
    (uO : (CMBaseChange.om (cf f two_pos)).cusp.Unitary) (τ : K →+* ℂ) {s t : ℂ} (e : f.inf τ = {s, t}) :
    isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric (CMBaseChange.om (cf f two_pos))) τ = {s + t} := by
  set ω := CMBaseChange.om (cf f two_pos) with hω
  have uP : AutomorphicTensorProduct.Unit {cf f two_pos} := unitary_singleton_of_unitary₂ u
  have uO' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric ω) := unitary_singleton_of_unitary₂ uO
  have uD : f.dual.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (A := {cf f two_pos}) uP (cf f.dual two_pos) (by simp [dualI])
  have wt : IsWeakTensorProduct₂ {cf f.dual two_pos} (CMBaseChange.heckeCharIsobaric ω) {cf f two_pos} := by
    filter_upwards [TotallyRealFunctoriality.ae_pair I u] with v h
    obtain ⟨s0, a, b, r, hab, -, -, a0, b0, -, hw⟩ := h
    obtain ⟨-, d2⟩ := AutomorphicTensorProduct.sat_dual I.glob I.exp two_pos u s0
    have e1 : satI (CMBaseChange.heckeCharIsobaric ω) v = {a * b} := by rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton]; exact hw
    rw [e1, isobaric_satake_singleton, isobaric_satake_singleton]
    show sat (f.loc v) = tens (sat (f.dual.loc v)) {a * b}
    rw [d2, hab]
    simp only [tens, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.cons_bind,
      Multiset.singleton_bind]
    rw [inv_mul_cancel_left₀ a0, show b⁻¹ * (a * b) = a by field_simp]
    exact Multiset.cons_swap _ _ _ |>.trans (by simp)
  have key := hi K {cf f.dual two_pos} (CMBaseChange.heckeCharIsobaric ω) {cf f two_pos} adm (unitary_singleton_of_unitary₂ uD) uO' uP wt τ
  have c1 : (isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric ω) τ).card = 1 := by
    have := ((hr up K).1 ⟨⟨1, ω.cusp⟩, one_pos, uO⟩).1 τ
    rw [CMBaseChange.heckeCharIsobaric, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    exact this
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 c1
  have d1 : isobaricInfinitesimalCharacter {cf f.dual two_pos} τ = (f.inf τ).map (-·) :=
    (Multiset.singleton_bind _ _).trans (UnitaryBaseChange.UClW.inf_dual LocalCoefficients.locInf f τ)
  have p1 : isobaricInfinitesimalCharacter {cf f two_pos} τ = f.inf τ := Multiset.singleton_bind _ _
  rw [hc, d1, p1, e] at key
  have sm := congrArg Multiset.sum key
  simp [Multiset.insert_eq_cons] at sm
  rw [hc]
  congr 1
  linear_combination (-1 / 2 : ℂ) * sm
theorem sym_inf (I : AutomorphicTensorProduct.In) (hi : InfCharTensorAdmissible) (hr : RamanujanSelberg.RkL) (up : RamanujanSelberg.Up) (adm : Adm K) (pw : TPw K) {f : Cusp K (Fin 2)} (u : f.Unitary)
    (hT : ∀ v, (f.loc v).Sph → CMBaseChange.Tp {cf f two_pos} v) (S : ℕ → Isob K) (S0 : S 0 = CMBaseChange.heckeCharIsobaric (Hecke.one K))
    (S1 : S 1 = {cf f two_pos}) (hS : ∀ j, AutomorphicTensorProduct.Unit (S j) ∧ rank (S j) = j + 1 ∧ ∀ v a b, (f.loc v).Sph → sat (f.loc v) = {a, b} →
      SphI (S j) v ∧ satI (S j) v = TensorProductLocalParameters.hsym a b j) (τ : K →+* ℂ) {s t : ℂ} (e : f.inf τ = {s, t}) :
    ∀ j, isobaricInfinitesimalCharacter (S j) τ = hs s t j := by
  set ω := CMBaseChange.om (cf f two_pos) with hω
  have cc : f.IsCC ω := f.exists_cc.choose_spec
  have uO : ω.cusp.Unitary := TotallyRealAndCMFunctoriality.cc_unitary u cc
  have uO' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric ω) := unitary_singleton_of_unitary₂ uO
  have uP : AutomorphicTensorProduct.Unit {cf f two_pos} := unitary_singleton_of_unitary₂ u
  have cO := cen_inf I hi hr up adm u uO τ e
  have tO : CMBaseChange.IsTemperedAlmostEverywhere₃ (CMBaseChange.heckeCharIsobaric ω) := by
    filter_upwards [TotallyRealFunctoriality.ae_pair I u] with v h
    obtain ⟨s0, a, b, r, hab, -, -, -, -, sw, hw⟩ := h
    refine ⟨isobaric_spherical_singleton_iff.2 sw, fun α m => ?_⟩
    have tp := hT v s0
    have na := tp.2 a (by rw [isobaric_satake_singleton]; show a ∈ sat (f.loc v); rw [hab]; simp [Multiset.insert_eq_cons])
    have nb := tp.2 b (by rw [isobaric_satake_singleton]; show b ∈ sat (f.loc v); rw [hab]; simp [Multiset.insert_eq_cons])
    rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton] at m
    have m' : α ∈ ({a * b} : Multiset ℂ) := by rw [← hw]; exact m
    rw [Multiset.mem_singleton.1 m', norm_mul, na, nb, one_mul]
  have step : ∀ j, isobaricInfinitesimalCharacter (S (j + 2)) τ + (isobaricInfinitesimalCharacter (S j) τ).map ((s + t) + ·) =
      ({s, t} : Multiset ℂ).bind fun p => (isobaricInfinitesimalCharacter (S (j + 1)) τ).map (p + ·) := fun j => by
    obtain ⟨B, uB, wB⟩ := pw (CMBaseChange.heckeCharIsobaric ω) (S j) uO' (hS j).1 tO
    have Wn : IsWeakTensorProduct₂ {cf f two_pos} (S (j + 1)) (S (j + 2) + B) := by
      filter_upwards [TotallyRealFunctoriality.ae_pair I u, wB] with v h b2
      obtain ⟨s0, a, b, r, hab, -, -, -, -, sw, hw⟩ := h
      have e1 : satI (CMBaseChange.heckeCharIsobaric ω) v = {a * b} := by rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton]; exact hw
      have e2 : satI (S (j + 2) + B) v = satI (S (j + 2)) v + satI B v := Multiset.add_bind _ _ _
      rw [e2, b2, e1, ((hS j).2.2 v a b s0 hab).2, ((hS (j + 1)).2.2 v a b s0 hab).2, ((hS (j + 2)).2.2 v a b s0 hab).2, isobaric_satake_singleton]
      show _ = tens (sat (f.loc v)) _
      rw [hab, CMBaseChange.clebschGordan_tens_hsym]
      simp [tens, mul_comm]
    have uW : AutomorphicTensorProduct.Unit (S (j + 2) + B) := fun ρ m => (Multiset.mem_add.1 m).elim ((hS _).1 ρ) (uB ρ)
    have e1 := hi K {cf f two_pos} (S (j + 1)) (S (j + 2) + B) adm uP (hS _).1 uW Wn τ
    have e2 := hi K (CMBaseChange.heckeCharIsobaric ω) (S j) B adm uO' (hS j).1 uB wB τ
    have p1 : isobaricInfinitesimalCharacter {cf f two_pos} τ = {s, t} := (Multiset.singleton_bind _ _).trans e
    rw [infChar_isobaric_add, e2, p1, cO, Multiset.singleton_bind] at e1
    exact e1
  have two : ∀ j, isobaricInfinitesimalCharacter (S j) τ = hs s t j ∧ isobaricInfinitesimalCharacter (S (j + 1)) τ = hs s t (j + 1) := fun j => by
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [S0, hs_zero, CMBaseChange.heckeCharIsobaric, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
        exact CyclicBaseChange.A.UnitaryCuspFormDual.inf_one τ
      · rw [zero_add, S1, hs_one, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
        exact e
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have := step j
      rw [ih.1, ih.2, hs_rec] at this
      exact add_right_cancel this
  exact fun j => (two j).1
end
theorem symmetricPowers_over_tower (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (hW : TwF) (hU : TPu) (h4 : C4g) (core : UnitaryConverseTheorem.SolubleBaseChangeInduction.Core) (hi : InfCharTensorAdmissible)
    {K : Fld} [NumberField K] (tw : Tow K) : RamanujanSelberg.R4 K := by
  intro π0 h k
  obtain ⟨⟨n, f⟩, hn, u⟩ := π0
  obtain rfl : n = 2 := h
  have adm : Adm K := (hW.2.2.2.2.2.1 K).2.1 (.inl tw)
  have pw : TPw K := hU K (.inl tw)
  have uP : (cf f two_pos).f.Unitary := u
  have hT : ∀ v, (f.loc v).Sph → CMBaseChange.Tp {cf f two_pos} v := fun v s => by
    obtain ⟨F', L, _, tr, le₁, le₂, sol⟩ := adm
    have := tr
    exact AlmostEverywhereTempered.tempered_of_spherical_of_halfIntegral_exponents I uP (isobaric_spherical_singleton_iff.2 s) ((core F' K L le₁ le₂ sol (cf f two_pos) uP (by show 2 ≤ 5; omega)).2 v)
  obtain ⟨S, S0, S1, hS⟩ := h4 K f pw u hT
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S', -, hU', hSat⟩ := c5 (S k)
  obtain ⟨u1, u2⟩ := hU' (hS k).1
  refine ⟨S', u1, fun v α β s e => ?_, fun τ s t e => ?_⟩
  · obtain ⟨b1, b2⟩ := (hS k).2.2 v α β s e
    have := hSat v b1
    rw [b2] at this
    exact this
  · rw [u2, sym_inf I hi (T.rkl) T.up adm pw u hT S S0 S1 hS τ e k]
    rfl
end E3
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
theorem e3 (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (M : ModelsInAlgClosure) (hp : PlaceDictionary₃) (hW : TwF) (tp : TensorProductsOverTowers) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible) : E3 := by
  intro F K _ _ _ _ _ _ hT
  obtain ⟨k, k', _, _, _, s, σ, le, inc, hc, tR, -, tw, -⟩ := M F K
  obtain ⟨n, t⟩ := tw hT
  exact E3.tensor_of T (E3.towerTensorProduct_transport_ringEquiv s σ hc T (E3.tensorTower_fld I T hp hW tp hA hx hi le inc (tR inferInstance) t))
theorem e4 (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (M : ModelsInAlgClosure) (hp : PlaceDictionary₃) (hW : TwF) (hU : TPu) (h4 : C4g) (core : UnitaryConverseTheorem.SolubleBaseChangeInduction.Core) (hi : InfCharTensorAdmissible) : E4 := by
  intro F K _ _ _ _ _ _ hT
  obtain ⟨k, k', _, _, _, s, σ, le, inc, hc, tR, -, tw, -⟩ := M F K
  obtain ⟨n, t⟩ := tw hT
  have r4 : RamanujanSelberg.R4 k' := E3.symmetricPowers_over_tower I T hp hW hU h4 core hi ⟨k, inferInstance, n, tR inferInstance, t⟩
  exact (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.1 ((T.transportAlongFieldIso₂ T.tr k' K σ).2.2.2 r4)
end SolubleTowers
end
end
