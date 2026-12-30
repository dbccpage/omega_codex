import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tc
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F E K : Fld} [NumberField F] [NumberField E] [NumberField K]
theorem gal_self (k : Fld) : GalOver k k :=
  ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
theorem placeBelow_primePoint (h : E ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt E P hP).v :=
  ((CMBaseChange.f1 E E (gal_self E)).2.2.2.1 E K h P hP).1
theorem ex_pt (v : AutomorphicTensorProduct.Pl K) : ∃ P hP, (PolarisedDeformation.pt K P hP).v = v := (CMBaseChange.f1 K K (gal_self K)).2.2.2.2.2.1 v
theorem gal_of {d : ℕ} {s : G} {σ : K ≃+* K} {η : Hecke E} (C : CycExt E K d s σ η) : GalOver E K := by
  refine ⟨C.le, fun g hg h hh => ?_⟩
  obtain ⟨ξ, e, -⟩ := C.hom
  have hk : h ∈ Gal E := IntermediateField.fixingSubgroup_le C.le hh
  have := (e ⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩).1 (by
    have e1 : (⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩ : Gal E) = ⟨g, hg⟩ * ⟨h, hk⟩ * ⟨g, hg⟩⁻¹ := rfl
    rw [e1, map_mul, map_mul, map_inv, (e ⟨h, hk⟩).2 hh]; simp)
  exact this
theorem sph_add {X Z : Isob K} {w : AutomorphicTensorProduct.Pl K} : SphI (X + Z) w ↔ SphI X w ∧ SphI Z w :=
  ⟨fun s => ⟨fun π m => s π (Multiset.mem_add.2 (.inl m)), fun π m => s π (Multiset.mem_add.2 (.inr m))⟩,
    fun s π m => (Multiset.mem_add.1 m).elim (s.1 π) (s.2 π)⟩
theorem spherical_of_goodPlace (h : F ≤ K) {A : Isob K} {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd h A w) : SphI A w := by
  obtain ⟨P, hP, rfl⟩ := ex_pt w
  exact (g P hP (placeBelow_primePoint h P hP).symm).2
theorem inertia_le_and_spherical_of_und_eq (h : F ≤ K) {A : Isob K} {w w' : AutomorphicTensorProduct.Pl K} (e : und h w' = und h w) (g : SolubleTowers.Gd h A w) : ∀ P hP,
    (PolarisedDeformation.pt F P hP).v = und h w' → Ine P ⊓ Gal F ≤ Gal K ∧ SphI A (PolarisedDeformation.pt K P hP).v := fun P hP e' => g P hP (e'.trans e)
theorem eventually_placeBelow₂ (h : F ≤ K) {Q : AutomorphicTensorProduct.Pl F → Prop} (e : ∀ᶠ v in cofinite, Q v) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, Q (und h w) :=
  (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).2 (e.mono fun v hv w hw => by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hv)
theorem eventually_goodPlace₂ (I : AutomorphicTensorProduct.In) (h : F ≤ K) (A : Isob K) : ∀ᶠ w in cofinite, SolubleTowers.Gd h A w := by
  obtain ⟨S, hS⟩ := TotallyRealFunctoriality.QuadraticStepLifting.ex_B₀ F K
  filter_upwards [eventually_placeBelow₂ h S.finite_toSet.eventually_cofinite_notMem,
    eventually_placeBelow₂ h ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I A))] with w h1 h2 P hP e
  refine ⟨fun g hg => hS _ h1 P hP ?_ hg.1, h2 _ (BaseChangeAndInduction.mem_placesOver₆.2 ((placeBelow_primePoint h P hP).trans e))⟩
  rw [← e]; exact (PolarisedDeformation.pt F P hP).ov
theorem complexConj_inclusion_totallyReal [IsCMField K] (h : F ≤ K) (tr : IsTotallyReal F) (x : F) :
    IsCMField.complexConj K (incl h x) = incl h x := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have r : ComplexEmbedding.IsReal (φ.comp (incl h)) :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 r) x
theorem placeBelow_conjPlace₂ [IsCMField K] (h : F ≤ K) (tr : IsTotallyReal F) (w : AutomorphicTensorProduct.Pl K) : und h (cv w) = und h w := by
  show below (incl h) (below _ w) = below (incl h) w
  rw [← AutomorphicTensorProduct.below_comp]
  exact AutomorphicTensorProduct.below_ext (RingHom.ext fun x => complexConj_inclusion_totallyReal h tr x) w
theorem hasTensorProducts_of_isCMField (t : TotallyRealFunctoriality.SatakeTensorOverCMFields) [IsCMField K] (h : F ≤ K) (tr : IsTotallyReal F) : SolubleTowers.HasTensorProducts h := fun X Z uX uZ => by
  obtain ⟨B, -, hB, -⟩ := t K X Z uX uZ
  refine ⟨B, fun w _ g => ?_⟩
  have s := sph_add.1 (spherical_of_goodPlace h g)
  exact hB w (spherical_of_goodPlace h (A := X + Z) (w := cv w) (inertia_le_and_spherical_of_und_eq h (placeBelow_conjPlace₂ h tr w) g)) s.1 s.2
theorem hasTensorProducts_of_eq {M : Fld} [NumberField M] (e : M = K) {hM : F ≤ M} (hK : F ≤ K) (t : SolubleTowers.HasTensorProducts hM) : SolubleTowers.HasTensorProducts hK := by
  subst e; exact t
end SolubleTowers.Tc
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tc
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F k₀ k K : Fld} [NumberField F] [NumberField k₀] [NumberField k] [NumberField K]
theorem fdQ (Y : Fld) [NumberField Y] : FiniteDimensional ℚ Y := inferInstance
theorem multiset_map_pow_one (s : Multiset ℂ) : s.map (· ^ 1) = s := by simp
theorem satake_eq_tensor_of_inert (I : AutomorphicTensorProduct.In) (S1 : Step1) (A2 : AuxiliaryFieldAtInertPlace) (BC : BCt) (Cm : Cmp) (TF : TwF) (SM : SplitSMO)
    {n d : ℕ} {s σ η} (C : CycExt k K d s σ η) (hd : d.Prime) (cm : IsCMField k₀) (h₀ : F ≤ k₀) (tw : PrimeCyclicTowerLe n k₀ k)
    (IH : ∀ (k₁ K₁ : Fld) [NumberField k₁] [NumberField K₁] (h : F ≤ k₁) (h' : k₁ ≤ K₁), IsCMField k₁ → PrimeCyclicTowerLe n k₁ K₁ → HasTensorProducts (h.trans h'))
    (hF : F ≤ K) {X Z B : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (tB : IsTensorAt hF (fun w => SplitIn C.le (und C.le w)) X Z B) {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd hF (X + Z) w) (hs : SphI B w)
    (sp : ¬ SplitIn C.le (und C.le w)) : satI B w = tens (satI X w) (satI Z w) := by
  have k₀k := (TF.1 n k₀ k tw).1
  have hk : F ≤ k := h₀.trans k₀k
  have unr : UnrIn C.le (und C.le w) := by
    obtain ⟨P, hP, e⟩ := ex_pt w
    have g1 := (g P hP (by rw [← e]; exact (placeBelow_primePoint hF P hP).symm)).1
    have := ((CMBaseChange.f1 k K (gal_of C)).2.1 P hP).2 (fun x hx => g1 ⟨hx.1, gal_anti hk hx.2⟩)
    rw [← e, placeBelow_primePoint]; exact this
  obtain ⟨Y, M, K', _, _, _, n₀, a, b, rfl, rfl, trY, twK, hIne, ⟨x, ex, f1, sx⟩, ae⟩ := A2 k K d s σ η C hd w unr sp
  have admK : Adm K := (TF.2.2.2.2.2.1 K).2.1 (.inr ⟨k₀, inferInstance, n + 1, cm, .step n k₀ k K d s σ η C tw hd⟩)
  obtain ⟨_, cmE, -⟩ := TF.2.2.2.2.2.2 k₀ Y
  have cmY := cmE trY cm
  have twM : PrimeCyclicTowerLe n (k₀ ⊔ Y) (k ⊔ Y) := (TF.1 n k₀ k tw).2.2.2.2.1 Y (fdQ Y) (fdQ k₀)
  have hFE : F ≤ k₀ ⊔ Y := h₀.trans le_sup_left
  have T : HasTensorProducts (hFE.trans (TF.1 n _ _ twM).1) := IH _ _ hFE (TF.1 n _ _ twM).1 cmY twM
  have admM : Adm (k ⊔ Y) := (TF.2.2.2.2.2.1 (k ⊔ Y)).2.1 (.inr ⟨k₀ ⊔ Y, inferInstance, n, cmY, twM⟩)
  have hFK' : F ≤ K ⊔ Y := hF.trans a
  obtain ⟨X', -, uX', pX⟩ := BC n₀ K (K ⊔ Y) a admK twK X
  obtain ⟨Z', -, uZ', pZ⟩ := BC n₀ K (K ⊔ Y) a admK twK Z
  obtain ⟨B', -, -, pB⟩ := BC n₀ K (K ⊔ Y) a admK twK B
  replace uX' := (uX' uX).1
  replace uZ' := (uZ' uZ).1
  have ex' : ∃ B'', IsTensorAt hFK' (fun x => SplitIn b (und b x)) X' Z' B'' ∧ ∀ x, SolubleTowers.Gd hFK' (X' + Z') x → SphI B'' x := by
    have eKM : K ⊔ Y = (k ⊔ Y) ⊔ K := le_antisymm (sup_le le_sup_right (le_sup_right.trans le_sup_left))
      (sup_le (sup_le (C.le.trans le_sup_left) le_sup_right) le_sup_left)
    rcases Cm k K d s σ η C hd (k ⊔ Y) (K ⊔ Y) le_sup_left eKM with hKM | ⟨t, τ, -, C'⟩
    · have e : k ⊔ Y = K ⊔ Y := by rw [eKM, sup_eq_left.2 hKM]
      obtain ⟨B'', hB⟩ := hasTensorProducts_of_eq e hFK' T X' Z' uX' uZ'
      exact ⟨B'', fun x _ g => hB x trivial g, fun x g => (hB x trivial g).1⟩
    · exact S1 _ _ d t τ _ C' hd admM F (hFE.trans (TF.1 n _ _ twM).1) T X' Z' uX' uZ'
  obtain ⟨B'', tB'', -⟩ := ex'
  have EQ : B' = B'' := by
    refine SM (K ⊔ Y) d hd B' B'' ?_
    filter_upwards [ae, eventually_goodPlace₂ I hFK' (X' + Z'), eventually_placeBelow₂ a (eventually_goodPlace₂ I hF (X + Z)), eventually_placeBelow₂ a (AutomorphicTensorProduct.sph_ev I B)] with x h1 h2 h3 h4 hn
    obtain ⟨s1, f1', s2⟩ := h1 hn
    have q := tB (und a x) s1 h3
    have sXZ := sph_add.1 (spherical_of_goodPlace hF h3)
    rw [(pB x q.1).2, q.2, f1', (tB'' x s2 h2).2, (pX x sXZ.1).2, (pZ x sXZ.2).2, f1', multiset_map_pow_one, multiset_map_pow_one, multiset_map_pow_one]
  subst EQ
  have gx : SolubleTowers.Gd hFK' (X' + Z') x := fun P hP e => by
    have e' : (PolarisedDeformation.pt F P hP).v = und hF w := by
      rw [e, ← ex]; exact BaseChangeAndInduction.placeUnder_trans₂ hF a x
    obtain ⟨g1, g2⟩ := g P hP e'
    have i : Ine P ≤ Gal Y := hIne P hP (by
      rw [← placeBelow_primePoint (rationals_le F) P hP, e']; exact (BaseChangeAndInduction.placeUnder_trans₂ (rationals_le F) hF w).symm)
    have sXZ := sph_add.1 g2
    have pk : und a (PolarisedDeformation.pt (K ⊔ Y) P hP).v = (PolarisedDeformation.pt K P hP).v := placeBelow_primePoint a P hP
    refine ⟨fun y hy => ?_, sph_add.2 ⟨(pX _ (by rw [pk]; exact sXZ.1)).1, (pZ _ (by rw [pk]; exact sXZ.2)).1⟩⟩
    rw [show Gal (K ⊔ Y) = Gal K ⊓ Gal Y from IntermediateField.fixingSubgroup_sup]
    exact ⟨g1 hy, i hy.1⟩
  have r := (tB'' x sx gx).2
  have sXZ := sph_add.1 (spherical_of_goodPlace hF g)
  rw [(pB x (ex ▸ hs)).2, (pX x (ex ▸ sXZ.1)).2, (pZ x (ex ▸ sXZ.2)).2, f1, multiset_map_pow_one, multiset_map_pow_one, multiset_map_pow_one, ex] at r
  exact r
theorem hasTensorProducts_step (I : AutomorphicTensorProduct.In) (S1 : Step1) (A2 : AuxiliaryFieldAtInertPlace) (BC : BCt) (Cm : Cmp) (TF : TwF) (SM : SplitSMO)
    {n d : ℕ} {s σ η} (C : CycExt k K d s σ η) (hd : d.Prime) (cm : IsCMField k₀) (h₀ : F ≤ k₀) (tw : PrimeCyclicTowerLe n k₀ k)
    (IH : ∀ (k₁ K₁ : Fld) [NumberField k₁] [NumberField K₁] (h : F ≤ k₁) (h' : k₁ ≤ K₁), IsCMField k₁ → PrimeCyclicTowerLe n k₁ K₁ → HasTensorProducts (h.trans h'))
    (hF : F ≤ K) : HasTensorProducts hF := fun X Z uX uZ => by
  have k₀k := (TF.1 n k₀ k tw).1
  have admk : Adm k := (TF.2.2.2.2.2.1 k).2.1 (.inr ⟨k₀, inferInstance, n, cm, tw⟩)
  obtain ⟨B, tB, sB⟩ := S1 k K d s σ η C hd admk F (h₀.trans k₀k) (IH k₀ k h₀ k₀k cm tw) X Z uX uZ
  refine ⟨B, fun w _ g => ⟨sB w g, ?_⟩⟩
  by_cases sp : SplitIn C.le (und C.le w)
  · exact (tB w sp g).2
  · exact satake_eq_tensor_of_inert I S1 A2 BC Cm TF SM C hd cm h₀ tw IH hF uX uZ tB g (sB w g) sp
theorem assembled_auxiliary_statement (I : AutomorphicTensorProduct.In) (t : TotallyRealFunctoriality.SatakeTensorOverCMFields) (S1 : Step1) (A2 : AuxiliaryFieldAtInertPlace) (BC : BCt) (Cm : Cmp) (TF : TwF) (SM : SplitSMO) : TPc := by
  intro n
  induction n with
  | zero =>
    intro F k K _ _ _ h h' tr cm tw
    cases tw
    exact hasTensorProducts_of_isCMField t _ tr
  | succ m ih =>
    intro F k K _ _ _ h h' tr cm tw
    cases tw with
    | refl => exact hasTensorProducts_of_isCMField t _ tr
    | step _ _ k₁ _ d s σ η C tw' hd =>
      exact hasTensorProducts_step I S1 A2 BC Cm TF SM C hd cm h tw' (fun k₂ K₂ _ _ a b c e => ih F k₂ K₂ a b tr c e) _
end SolubleTowers.Tc
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tc
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁]
theorem satake_isobaric_ne_zero (I : AutomorphicTensorProduct.In) {A : Isob K} {v : AutomorphicTensorProduct.Pl K} (hv : SphI A v) : ∀ a ∈ satI A v, a ≠ 0 := fun a ha => by
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 ha
  obtain ⟨-, Z, e, -⟩ := (I.glob K _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (hv π hπ)
  rw [e] at m
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
  have : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  simp [Complex.cpow_eq_zero_iff, this]
theorem tens_nz {s t : Multiset ℂ} (hs : ∀ a ∈ s, a ≠ 0) (ht : ∀ a ∈ t, a ≠ 0) : ∀ a ∈ tens s t, a ≠ 0 := fun a m => by
  obtain ⟨b, hb, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
  exact mul_ne_zero (hs b hb) (ht c hc)
theorem ne_zero_of_mem_dM (c : ℂ) (c0 : c ≠ 0) {T : Multiset ℂ} (h : ∀ a ∈ T, a ≠ 0) : ∀ a ∈ TotallyRealFunctoriality.doubledMultiset c T, a ≠ 0 := fun a m => by
  rcases Multiset.mem_add.1 m with m | m
  · exact h a m
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
    exact mul_ne_zero c0 (h b hb)
theorem tens_pow (s t : Multiset ℂ) (f : ℕ) : tens (s.map (· ^ f)) (t.map (· ^ f)) = (tens s t).map (· ^ f) := by
  simp only [AutomorphicTensorProduct.tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_pow]
theorem half_cancel {s t : Multiset ℂ} (e : s + s = t + t) : s = t := Multiset.ext.2 fun a => by
  have := congrArg (Multiset.count a) e
  simp only [Multiset.count_add] at this
  omega
theorem core (I : AutomorphicTensorProduct.In) {τ₀ τ} {η : Hecke K} (D : CycExt K K₁ 2 τ₀ τ η) (hF : F ≤ K₁) {X Z A : Isob K} {X₁ Z₁ T : Isob K₁}
    (pX : ∀ w, SphI X (und D.le w) → SphI X₁ w ∧ satI X₁ w = (satI X (und D.le w)).map (· ^ fd D.le w))
    (pZ : ∀ w, SphI Z (und D.le w) → SphI Z₁ w ∧ satI Z₁ w = (satI Z (und D.le w)).map (· ^ fd D.le w))
    (tT : IsTensorAt hF (fun _ => True) X₁ Z₁ T)
    (pA : ∀ v, UnrIn D.le v → (∀ w, und D.le w = v → SphI T w) → SphI A v ∧ eulerPolynomial₂ (satI A v) = CMBaseChange.inducedEulerFactor D.le T v)
    {v : AutomorphicTensorProduct.Pl K} (hu : η.Unr v) (sX : SphI X v) (sZ : SphI Z v) (G : ∀ x ∈ ov D.le v, SolubleTowers.Gd hF (X₁ + Z₁) x) :
    SphI A v ∧ satI A v = TotallyRealFunctoriality.doubledMultiset (lch η v (SymplecticTransfer.unif v) : ℂ) (tens (satI X v) (satI Z v)) := by
  have tx : ∀ x ∈ ov D.le v, SphI T x ∧ satI T x = (tens (satI X v) (satI Z v)).map (· ^ fd D.le x) := fun x hx => by
    have e := BaseChangeAndInduction.mem_placesOver₆.1 hx
    obtain ⟨a, b⟩ := tT x trivial (G x hx)
    refine ⟨a, ?_⟩
    rw [b, (pX x (e ▸ sX)).2, (pZ x (e ▸ sZ)).2, e, tens_pow]
  obtain ⟨sA, eA⟩ := pA v ((TotallyRealFunctoriality.V4.unr_iff D v).1 hu) (fun w e => (tx w (BaseChangeAndInduction.mem_placesOver₆.2 e)).1)
  refine ⟨sA, BaseChangeAndInduction.eq_of_eulerPoly_eq (satake_isobaric_ne_zero I sA) (ne_zero_of_mem_dM _ (Units.ne_zero _) (tens_nz (satake_isobaric_ne_zero I sX) (satake_isobaric_ne_zero I sZ))) ?_⟩
  rw [eA, CMBaseChange.inducedEulerFactor, ← TotallyRealFunctoriality.step D hu]
  exact Finset.prod_congr rfl fun x hx => by rw [(tx x hx).2]
end SolubleTowers.Tc
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Tc
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem unramified_of_lch_eq_one {η : Hecke K} {v : AutomorphicTensorProduct.Pl K} (e : lch η v = 1) : η.Unr v := fun u _ => by
  show lch η v u = 1
  rw [e]; rfl
theorem satake_isobaric_map (f : CF K → CF K) (T : ℂ → ℂ) (A : Isob K) (v : AutomorphicTensorProduct.Pl K)
    (h : ∀ π ∈ A, sat ((f π).f.loc v) = (sat (π.f.loc v)).map T) : satI (A.map f) v = (satI A v).map T := by
  simp only [satI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => h π m
def IsDoubledTensorAt (h : F ≤ K) (X Z : Isob K) (B : Finset (AutomorphicTensorProduct.Pl K)) (A : Isob K) : Prop :=
  ∀ w ∈ B, SolubleTowers.Gd h (X + Z) w → SphI A w ∧ satI A w = tens (satI X w) (satI Z w) + tens (satI X w) (satI Z w)
theorem key (I : AutomorphicTensorProduct.In) (TP' : TPc) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) {n : ℕ} (h : F ≤ K)
    (tr : IsTotallyReal F) (tw : PrimeCyclicTowerLe n F K) {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (B : Finset (AutomorphicTensorProduct.Pl K)) :
    ∃ χ A, TotallyRealFunctoriality.Dbl (fun w => tens (satI X w) (satI Z w)) χ A ∧ IsDoubledTensorAt h X Z B A ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hK⟩ := Q K (B.image (und (rationals_le K)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK K le_rfl
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, cm2, -⟩ := TF.2.2.2.2.2.2 E F
  have cm := cm2 tr cmE
  rcases Cm Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E) (rationals_le K) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  have tw' : PrimeCyclicTowerLe n (E ⊔ F) (K ⊔ E) := by
    rw [sup_comm E F]; exact (TF.1 n F K tw).2.2.2.2.1 E (fdQ E) (fdQ F)
  have totC : IsTotallyComplex (K ⊔ E : Fld) := (TF.2.2.2.2.2.1 (K ⊔ E)).2.2 ⟨E ⊔ F, inferInstance, n, cm, tw'⟩
  have admK : Adm K := (TF.2.2.2.2.2.1 K).2.1 (.inl ⟨F, inferInstance, n, tr, tw⟩)
  have hF₁ : F ≤ K ⊔ E := h.trans le_sup_left
  have Tp : HasTensorProducts hF₁ := TP' n F (E ⊔ F) (K ⊔ E) le_sup_right (TF.1 n _ _ tw').1 tr cm tw'
  obtain ⟨aAI, aBC, -⟩ := AO K (K ⊔ E) 2 _ _ _ D Nat.prime_two admK (.inr ⟨rfl, totC⟩)
  obtain ⟨nBC, nAI⟩ := NU K (K ⊔ E) 2 _ _ _ D Nat.prime_two
  obtain ⟨X₁, -, uX₁, pX⟩ := nBC aBC X
  obtain ⟨Z₁, -, uZ₁, pZ⟩ := nBC aBC Z
  obtain ⟨T, tT⟩ := Tp X₁ Z₁ (uX₁ uX) (uZ₁ uZ)
  obtain ⟨A, -, pA⟩ := nAI aAI T
  have tv : ∀ v ∈ B, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ) v = 1 := fun v hv => by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hR _ (Finset.mem_image_of_mem _ hv)]; rfl
  have Gx : ∀ w ∈ B, SolubleTowers.Gd h (X + Z) w → ∀ x ∈ ov D.le w, SolubleTowers.Gd hF₁ (X₁ + Z₁) x := fun w hw g x hx P hP e => by
    have e' : (PolarisedDeformation.pt F P hP).v = und h w := by
      rw [e, ← BaseChangeAndInduction.mem_placesOver₆.1 hx]; exact BaseChangeAndInduction.placeUnder_trans₂ h D.le x
    obtain ⟨g1, g2⟩ := g P hP e'
    have e2 : (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w := by
      rw [← placeBelow_primePoint (rationals_le F) P hP, e']; exact (BaseChangeAndInduction.placeUnder_trans₂ (rationals_le F) h w).symm
    have r := hR _ (Finset.mem_image_of_mem (und (rationals_le K)) hw)
    have ur : UnrIn C.le (PolarisedDeformation.pt Q0 P hP).v := by
      rw [e2]
      exact (TotallyRealFunctoriality.V4.unr_iff C _).1 (unramified_of_lch_eq_one r)
    have i := ((CMBaseChange.f1 Q0 E (gal_of C)).2.1 P hP).1 ur
    have sXZ := sph_add.1 g2
    have pk : und D.le (PolarisedDeformation.pt (K ⊔ E) P hP).v = (PolarisedDeformation.pt K P hP).v := placeBelow_primePoint D.le P hP
    refine ⟨fun y hy => ?_, sph_add.2 ⟨(pX _ (by rw [pk]; exact sXZ.1)).1, (pZ _ (by rw [pk]; exact sXZ.2)).1⟩⟩
    rw [show Gal (K ⊔ E) = Gal K ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
    exact ⟨g1 hy, i ⟨hy.1, gal_anti (rationals_le F) hy.2⟩⟩
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ, A, ⟨TotallyRealFunctoriality.V4.eta_sq D, ?_⟩, fun w hw g => ?_, tv, p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩
  · filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ), AutomorphicTensorProduct.sph_ev I X, AutomorphicTensorProduct.sph_ev I Z,
      (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := D.le)).1 (eventually_goodPlace₂ I hF₁ (X₁ + Z₁))] with v u sX sZ G
    exact (core I D hF₁ pX pZ tT pA u sX sZ G).2
  · have sXZ := sph_add.1 (spherical_of_goodPlace h g)
    have e := tv w hw
    have u : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ).Unr w := unramified_of_lch_eq_one e
    obtain ⟨a, b⟩ := core I D hF₁ pX pZ tT pA u sXZ.1 sXZ.2 (Gx w hw g)
    refine ⟨a, b.trans ?_⟩
    rw [e]; simp [TotallyRealFunctoriality.doubledMultiset]
theorem tpt (I : AutomorphicTensorProduct.In) (TP' : TPc) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) : TensorProductsOverTowers := by
  intro n F K _ _ h tr tw X Z uX uZ
  obtain ⟨U, hU⟩ := TotallyRealFunctoriality.half I.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) K (fun w => tens (satI X w) (satI Z w)) (IsDoubledTensorAt h X Z)
    (fun B B' A s H w m => H w (s m)) (key I TP' Q Cm TF AO NU h tr tw uX uZ)
  refine ⟨U, fun w _ g => ?_⟩
  obtain ⟨χ, tv, -, pU⟩ := hU {w}
  obtain ⟨s, e⟩ := pU w (Finset.mem_singleton_self w) g
  have sU := (sph_add.1 s).1
  have sT := (sph_add.1 s).2
  have t : satI (twI χ U) w = satI U w := by
    have := satake_isobaric_map (fun π => cf (π.f.tw χ) π.2) (· * (χ.loc w (SymplecticTransfer.unif w) : ℂ)) U w fun π m =>
      BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π.f π.2 χ (sU π m) (sT _ (Multiset.mem_map_of_mem _ m))
    refine this.trans ?_
    have e1 : χ.loc w = 1 := tv w (Finset.mem_singleton_self w)
    rw [e1]; simp
  rw [isobaricSatake_add₅, t] at e
  exact ⟨sU, half_cancel e⟩
end SolubleTowers.Tc
end
end
section
noncomputable section
namespace SolubleTowers
theorem tPc (I : AutomorphicTensorProduct.In) (t : TotallyRealFunctoriality.SatakeTensorOverCMFields) (S1 : Step1) (A2 : AuxiliaryFieldAtInertPlace) (BC : BCt) (Cm : Cmp) (TF : TwF) (SM : SplitSMO) : TPc :=
  Tc.assembled_auxiliary_statement I t S1 A2 BC Cm TF SM
theorem tPt (I : AutomorphicTensorProduct.In) (T : TPc) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) : TensorProductsOverTowers :=
  Tc.tpt I T Q Cm TF AO NU
end SolubleTowers
end
end
