import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k K K' : Fld} [NumberField k] [NumberField K] [NumberField K']
theorem prod_expand_placesOver_trans (h : k ≤ K) (h' : K ≤ K') (v : AutomorphicTensorProduct.Pl k) (F : AutomorphicTensorProduct.Pl K' → ℂ[X]) :
    ∏ w ∈ ov h v, expand ℂ (fd h w) (∏ u ∈ ov h' w, expand ℂ (fd h' u) (F u)) =
      ∏ u ∈ ov (h.trans h') v, expand ℂ (fd (h.trans h') u) (F u) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := und h') (t := ov h v) fun u hu =>
    BaseChangeAndInduction.mem_placesOver₆.2 ((BaseChangeAndInduction.placeUnder_trans₂ h h' u).symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 hu))]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_prod]
  refine Finset.prod_congr ?_ fun u hu => ?_
  · ext u
    simp only [Finset.mem_filter, BaseChangeAndInduction.mem_placesOver₆, BaseChangeAndInduction.placeUnder_trans₂ h h']
    exact ⟨fun e => ⟨by rw [e]; exact BaseChangeAndInduction.mem_placesOver₆.1 hw, e⟩, And.right⟩
  · rw [expand_expand, BaseChangeAndInduction.fd_trans h h', (Finset.mem_filter.1 hu).2]
theorem isWeakInduction_cancel {h : k ≤ K} {h' : K ≤ K'} {A : Isob k} {A' : Isob K} {A'' : Isob K'}
    (b : IsWeakAutomorphicInduction (h.trans h') A'' A) (b' : IsWeakAutomorphicInduction h' A'' A') : IsWeakAutomorphicInduction h A' A := by
  rw [PolarisedDeformation.da.isWeakInduction_iff] at b b' ⊢
  filter_upwards [b, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 b'] with v e e'
  rw [e, ← prod_expand_placesOver_trans h h' v fun u => eulerPolynomial₂ (satI A'' u)]
  exact Finset.prod_congr rfl fun w hw => by rw [e' w hw]
theorem isWeakInduction_unique (I : In) {h : k ≤ K} {B : Isob K} {A₁ A₂ : Isob k} (u₁ : AutomorphicTensorProduct.Unit A₁) (u₂ : AutomorphicTensorProduct.Unit A₂)
    (e₁ : IsWeakAutomorphicInduction h B A₁) (e₂ : IsWeakAutomorphicInduction h B A₂) : A₁ = A₂ :=
  I.smo k A₁ A₂ u₁ u₂ (by
    filter_upwards [e₁, e₂, ae_card I.glob A₁, ae_card I.glob A₂] with v a b c d
    exact eq_of_eulerPoly_eq c.2 d.2 (a.trans b.symm))
theorem weakBaseChange_unique₂ (I : In) {h : k ≤ K} {A : Isob k} {B₁ B₂ : Isob K} (u₁ : AutomorphicTensorProduct.Unit B₁) (u₂ : AutomorphicTensorProduct.Unit B₂)
    (e₁ : WBC h A B₁) (e₂ : WBC h A B₂) : B₁ = B₂ :=
  I.smo K B₁ B₂ u₁ u₂ (by filter_upwards [e₁, e₂] with v a b; exact a.trans b.symm)
theorem nmH_pow (h : k ≤ K) (η : Hecke k) (j : ℤ) : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (η.pow j) = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η).pow j :=
  LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun w => by
    show lch _ w = lch _ w
    rw [localCharacter_nmH_eq_characterCompNorm rfl, localCharacter_zpow, localCharacter_zpow, localCharacter_nmH_eq_characterCompNorm rfl, characterCompNorm_zpow])
theorem orbT_succ (η : Hecke k) (d : ℕ) (A : Isob k) : twistOrbitSum η (d + 1) A = twistOrbitSum η d A + twI (η.pow d) A := by
  rw [twistOrbitSum, twistOrbitSum, Finset.sum_range_succ]
theorem isWeakInduction_twistOrbit (I : In) {h : k ≤ K} {Y : Isob K} {Z : Isob k} (H : IsWeakAutomorphicInduction h Y Z) (η : Hecke k) (d : ℕ) :
    IsWeakAutomorphicInduction h (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d Y) (twistOrbitSum η d Z) := by
  induction d with
  | zero =>
    refine PolarisedDeformation.da.isWeakInduction_iff.2 (Eventually.of_forall fun v => ?_)
    simp [twistOrbitSum, satI, eulerPolynomial₂]
  | succ d ih =>
    rw [orbT_succ, orbT_succ]
    have t := BaseChangeAndInduction.isWeakInduction_twist₂ I.glob H (η.pow d)
    rw [nmH_pow] at t
    exact ((I.wops k K h _ _ _ _).1 ih).1 t
theorem weakBaseChange_twistOrbit (I : In) {h : k ≤ K} {Y : Isob k} {Z : Isob K} (H : WBC h Y Z) (η : Hecke k) (d : ℕ) :
    WBC h (twistOrbitSum η d Y) (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d Z) := by
  induction d with
  | zero => exact Eventually.of_forall fun v => by simp [twistOrbitSum, satI]
  | succ d ih =>
    rw [orbT_succ, orbT_succ]
    have t := BaseChangeAndInduction.weakBaseChange_twist I.glob H (η.pow d)
    rw [nmH_pow] at t
    exact ((I.wops k K h _ _ _ _).2 ih).1 t
theorem twI_sum {ι : Type} (χ : Hecke k) (s : Finset ι) (F : ι → Isob k) :
    twI χ (∑ i ∈ s, F i) = ∑ i ∈ s, twI χ (F i) :=
  map_sum (Multiset.mapAddMonoidHom fun π : CF k => cf (π.f.tw χ) π.2) F s
theorem twI_comm (a b : Hecke k) (Y : Isob k) : twI a (twI b Y) = twI b (twI a Y) := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricTwist_isobaricTwist, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricTwist_isobaricTwist]
  congr 1
  exact LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun v => by
    show lch _ v = lch _ v
    rw [localCharacter_mul, localCharacter_mul]
    first | exact mul_comm _ _ | (refine MonoidHom.ext fun u => ?_; exact mul_comm (lch b v u) (lch a v u)))
theorem orbT_comm (a b : Hecke k) (m n : ℕ) (Y : Isob k) : twistOrbitSum a m (twistOrbitSum b n Y) = twistOrbitSum b n (twistOrbitSum a m Y) := by
  simp only [twistOrbitSum, twI_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => twI_comm _ _ _
theorem ae_orbT (I : In) (η : Hecke k) (d : ℕ) (A : Isob k) :
    ∀ᶠ v in cofinite, satI (twistOrbitSum η d A) v = ∑ j ∈ Finset.range d, (satI A v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  filter_upwards [UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.sph_tw (η := η) I.glob A d] with v a b
  exact UnitarityOfLifts.isobaricSatake_twistOrbitSum I.glob A v a b
section cyc
variable {k' : Fld} [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem inertiaDeg_eq_one_of_splitIn (C : CycExt k k' d s σ η) (dp : d.Prime) {w : AutomorphicTensorProduct.Pl k'} (hs : SplitIn C.le (und C.le w)) :
    fd C.le w = 1 :=
  (((AutomorphicTensorProduct.places k k' d s σ η C dp (und C.le w)).2.2.2.2.2.1 w rfl).2.2.2 hs).1
theorem hecke_loc_eq_one_of_splitIn (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn C.le v) : η.loc v = 1 :=
  (AutomorphicTensorProduct.places k k' d s σ η C dp v).2.1.1 hs
theorem hecke_unramified_of_splitIn (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn C.le v) : η.Unr v :=
  fun u _ => by rw [hecke_loc_eq_one_of_splitIn C dp hs]; rfl
end cyc
section sq
variable {h : k ≤ K} (Q : CyclicPrimeStepSquare k K h)
theorem und_und_comm (x : AutomorphicTensorProduct.Pl Q.K') : und h (und Q.D.le x) = und Q.C.le (und Q.h' x) :=
  (BaseChangeAndInduction.placeUnder_trans₂ h Q.D.le x).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ Q.C.le Q.h' x)
theorem inertiaDeg_mul_square_comm (x : AutomorphicTensorProduct.Pl Q.K') : fd h (und Q.D.le x) * fd Q.D.le x = fd Q.C.le (und Q.h' x) * fd Q.h' x :=
  (BaseChangeAndInduction.fd_trans h Q.D.le x).symm.trans (BaseChangeAndInduction.fd_trans Q.C.le Q.h' x)
theorem mem_biUnion_placesOver_iff {R : Finset (AutomorphicTensorProduct.Pl k)} {u : AutomorphicTensorProduct.Pl Q.k'} : u ∈ R.biUnion (ov Q.C.le) ↔ und Q.C.le u ∈ R := by
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨r, hr, hu⟩ => by rwa [BaseChangeAndInduction.mem_placesOver₆.1 hu], fun hu => ⟨_, hu, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩⟩
theorem inducedEulerFactor_eq_of_splitIn (I : In) [IsCMField K] {B : Isob K} {B' : Isob Q.K'} (uB : AutomorphicTensorProduct.Unit B) (uB' : AutomorphicTensorProduct.Unit B')
    (hB : WBC Q.D.le B B') (uK : IsUnramifiedCMField K) (uK' : IsUnramifiedCMField Q.K') {u : AutomorphicTensorProduct.Pl Q.k'} (hs : SplitIn Q.C.le (und Q.C.le u))
    (sB : ∀ w, und h w = und Q.C.le u → SphI B w) : inducedEulerFactor Q.h' B' u = inducedEulerFactor h B (und Q.C.le u) := by
  refine Finset.prod_bij (fun x _ => und Q.D.le x) ?_ ?_ ?_ ?_
  · intro x hx
    exact BaseChangeAndInduction.mem_placesOver₆.2 ((und_und_comm Q x).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hx]))
  · intro x₁ h₁ x₂ h₂ e
    have m : und h (und Q.D.le x₁) = und Q.C.le u := (und_und_comm Q x₁).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 h₁])
    obtain ⟨-, x₀, -, un⟩ := Q.pl u hs _ m
    exact (un x₁ ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₁, rfl⟩).trans (un x₂ ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₂, e.symm⟩).symm
  · intro w hw
    obtain ⟨-, x, ⟨a, b⟩, -⟩ := Q.pl u hs w (BaseChangeAndInduction.mem_placesOver₆.1 hw)
    exact ⟨x, BaseChangeAndInduction.mem_placesOver₆.2 a, b⟩
  · intro x hx
    have e := BaseChangeAndInduction.mem_placesOver₆.1 hx
    have m : und h (und Q.D.le x) = und Q.C.le u := (und_und_comm Q x).trans (by rw [e])
    have sD := (Q.pl u hs _ m).1
    have f1 := inertiaDeg_eq_one_of_splitIn Q.D Q.pr sD
    have f2 := inertiaDeg_eq_one_of_splitIn Q.C Q.pr hs
    have f3 := inertiaDeg_mul_square_comm Q x
    rw [f1, e, f2, mul_one, one_mul] at f3
    have l := (((I.locS K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr uK uK' B B' uB uB').2 hB).2 x).1 (sB _ m)
    rw [l.2, f1, f3]
    simp
end sq
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k K : Fld} [NumberField k] [NumberField K] [IsCMField k] [IsCMField K]
theorem exists_isWeakInduction_twistOrbit_exact_at_split (I : In) (hF : F0) (bk : Base k) {h : k ≤ K} (Q : CyclicPrimeStepSquare k K h) {R : Finset (AutomorphicTensorProduct.Pl k)}
    (hA : AIx Q.h' (R.biUnion (ov Q.C.le))) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (sB : ∀ w, und h w ∉ R → SphI B w) :
    ∃ X : Isob k, AutomorphicTensorProduct.Unit X ∧ IsWeakAutomorphicInduction h (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.η) Q.d B) (twistOrbitSum Q.η Q.d X) ∧
      ∀ v, v ∉ R → SplitIn Q.C.le v → SphI X v ∧ eulerPolynomial₂ (satI X v) = inducedEulerFactor h B v := by
  have bK := (hF k bk K h).1
  have bk' := (hF k bk Q.k' Q.C.le).1
  have bK' := (hF k bk Q.K' (h.trans Q.D.le)).1
  obtain ⟨B', uB', wB, -⟩ := I.bc K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bK'.1 B uB
  have lS := ((I.locS K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bK'.1 B B' uB uB').2 wB).2
  have sB' : ∀ x, und Q.h' x ∉ R.biUnion (ov Q.C.le) → SphI B' x := fun x hx =>
    ((lS x).1 (sB _ (by rw [und_und_comm]; exact fun m => hx ((mem_biUnion_placesOver_iff Q).2 m)))).1
  obtain ⟨A', uA', eA'⟩ := hA B' uB' sB'
  have wA : IsWeakAutomorphicInduction Q.h' B' A' := PolarisedDeformation.da.isWeakInduction_iff.2 (by
    filter_upwards [(R.biUnion (ov Q.C.le)).finite_toSet.compl_mem_cofinite] with u hu
    exact (eA' u hu).2)
  have cB : cjI Q.τ B' = B' := ((I.p1 K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr B B B' B' uB uB uB' uB').1 wB).1
  have c1 : IsWeakAutomorphicInduction Q.h' (cjI Q.τ B') (cjI Q.σ A') := ((I.wops Q.k' Q.K' Q.h' A' 0 B' 0).1 wA).2.2.2.2 Q.σ Q.τ Q.cp
  rw [cB] at c1
  have cA : cjI Q.σ A' = A' := isWeakInduction_unique I (LocalBaseChange₃.unitary_isobaricConj₂ uA' _) uA' c1 wA
  obtain ⟨X, uX, wX⟩ := (I.desc k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr bk.1 bk'.1).2.2.1 A' uA' cA
  refine ⟨X, uX, ?_, ?_⟩
  · have a1 : IsWeakAutomorphicInduction Q.C.le A' (twistOrbitSum Q.η Q.d X) :=
      ((I.p1 k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr X X A' A' uX uX uA' uA').1 wX).2.2.2.2
    have a2 : IsWeakAutomorphicInduction Q.D.le B' (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.η) Q.d B) :=
      ((I.p1 K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr B B B' B' uB uB uB' uB').1 wB).2.2.2.2
    exact isWeakInduction_cancel (h' := Q.D.le) (PolarisedDeformation.da.isWeakInduction_trans₂ a1 wA) a2
  · intro v hv hs
    obtain ⟨u, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C.le v
    have lX := ((I.locS k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr bk.1 bk'.1 X A' uX uA').2 wX).2 u
    obtain ⟨sA, eA⟩ := eA' u fun m => hv ((mem_biUnion_placesOver_iff Q).1 m)
    have sX := lX.2.1 (hecke_unramified_of_splitIn Q.C Q.pr hs) sA
    refine ⟨sX, ?_⟩
    have e1 := (lX.1 sX).2
    rw [inertiaDeg_eq_one_of_splitIn Q.C Q.pr hs] at e1
    simp only [pow_one, Multiset.map_id'] at e1
    rw [← e1, eA]
    exact inducedEulerFactor_eq_of_splitIn Q I uB uB' wB bK.1 bK'.1 hs fun w hw => sB w (by rw [hw]; exact hv)
theorem weakInduction_descent_of_patching (I : In) (hF : F0) (hP : PatchH) : InductionDescent₃ := by
  intro k _ _ bk K _ _ h R H B uB sB
  let 𝓕 : Set (Hecke k × ℕ × Isob k) := {p | 0 < p.2.1 ∧ p.1.pow p.2.1 = Hecke.one k ∧ UH p.1 ∧ AutomorphicTensorProduct.Unit p.2.2 ∧
    IsWeakAutomorphicInduction h (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h p.1) p.2.1 B) (twistOrbitSum p.1 p.2.1 p.2.2)}
  refine Exists.elim (hP k {v | v ∉ R} (fun v t => eulerPolynomial₂ t = inducedEulerFactor h B v) 𝓕 ?_ ?_) fun X hX =>
    ⟨X, hX.1, fun v hv => hX.2 v hv⟩
  · rintro p ⟨p0, p1, p2, p3, p4⟩
    refine ⟨p0, p1, p2, p3, ?_⟩
    rintro q ⟨-, -, q2, q3, q4⟩
    have a := isWeakInduction_twistOrbit I p4 q.1 q.2.1
    have b := isWeakInduction_twistOrbit I q4 p.1 p.2.1
    rw [orbT_comm] at b
    exact isWeakInduction_unique I (LocalBaseChange₃.unitary_twistOrbit₂ I.glob q2 _ (LocalBaseChange₃.unitary_twistOrbit₂ I.glob p2 _ p3))
      (LocalBaseChange₃.unitary_twistOrbit₂ I.glob p2 _ (LocalBaseChange₃.unitary_twistOrbit₂ I.glob q2 _ q3)) a b
  · intro U
    obtain ⟨Q, hU, hQ⟩ := H U
    obtain ⟨X, uX, wX, eX⟩ := exists_isWeakInduction_twistOrbit_exact_at_split I hF bk Q hQ uB sB
    refine ⟨(Q.η, Q.d, X), ⟨Q.pr.pos, BaseChangeAndInduction.eta_pow Q.C, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime Q.C Q.pr, uX, wX⟩, fun v hv hG => ?_⟩
    have hs := hU v hv hG
    exact ⟨hecke_loc_eq_one_of_splitIn Q.C Q.pr hs, eX v hG hs⟩
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem tensor_finset_sum_left {ι : Type} (s : Finset ι) (F : ι → Multiset ℂ) (T : Multiset ℂ) :
    tens (∑ i ∈ s, F i) T = ∑ i ∈ s, tens (F i) T := by
  induction s using Finset.induction_on with
  | empty => simp [tens]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [tens, Multiset.add_bind]
theorem tensor_singleton_one_left (T : Multiset ℂ) : tens {1} T = T := by simp [tens]
section key
variable {k K K' : Fld} [NumberField k] [NumberField K] [NumberField K'] {d : ℕ} {t : G} {τ : K' ≃+* K'}
theorem weakLift_keyB (I : In) {h : k ≤ K} {η : Hecke k} (D : CycExt K K' d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)) (dp : d.Prime)
    {A : Isob k} {X : Isob K} {A'' : Isob K'} (uX : AutomorphicTensorProduct.Unit X) (uA'' : AutomorphicTensorProduct.Unit A'') (wX : WBC D.le X A'')
    (w1 : WBC (h.trans D.le) A A'') : WBC h (twistOrbitSum η d A) (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d X) := by
  have W1 : IsWeakAutomorphicInduction D.le A'' (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d X) :=
    ((I.p1 K K' d t τ _ D dp X X A'' A'' uX uX uA'' uA'').1 wX).2.2.2.2
  have W0 : IsWeakAutomorphicInduction D.le {LocalBaseChange₃.trivialCuspForm K'} (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d {LocalBaseChange₃.trivialCuspForm K}) :=
    ((I.p1 K K' d t τ _ D dp _ _ _ _ LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm).1 (LocalBaseChange₃.weakBaseChange_one₃ D.le)).2.2.2.2
  rw [PolarisedDeformation.da.isWeakInduction_iff] at W1 W0
  filter_upwards [W1, W0, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := D.le)).1 w1, ae_card I.glob (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d X),
    ae_orbT I (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d {LocalBaseChange₃.trivialCuspForm K}, BaseChangeAndInduction.eventually_placeUnder (h := h) (ae_orbT I η d A),
    BaseChangeAndInduction.eventually_placeUnder (h := h) (ae_card I.glob (twistOrbitSum η d A)), BaseChangeAndInduction.eventually_placeUnder (h := h) (LocalCoefficients.BaseChangeRankOne.unr_ae η)] with w e1 e0 e2 c a0 a1 c1 ur
  set T := (satI A (und h w)).map (· ^ fd h w) with hT
  have e3 : ∀ x ∈ ov D.le w, satI A'' x = T.map (· ^ fd D.le x) := fun x hx => by
    rw [e2 x hx, BaseChangeAndInduction.placeUnder_trans₂ h D.le x, BaseChangeAndInduction.mem_placesOver₆.1 hx, BaseChangeAndInduction.fd_trans h D.le x, BaseChangeAndInduction.mem_placesOver₆.1 hx, hT, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp [pow_mul]
  have E := LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov D.le w) (fd D.le) (satI (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d {LocalBaseChange₃.trivialCuspForm K}) w) (fun _ => {1}) T
    (by rw [e0]; exact Finset.prod_congr rfl fun x _ => by rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm])
  simp only [tensor_singleton_one_left] at E
  have E4 : tens (satI (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d {LocalBaseChange₃.trivialCuspForm K}) w) T = (satI (twistOrbitSum η d A) (und h w)).map (· ^ fd h w) := by
    rw [a0, a1, tensor_finset_sum_left, BaseChangeAndInduction.multiset_map_finset_sum₇]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BaseChangeAndInduction.tw_const rfl η ur, LocalBaseChange₃.isobaricSatake_trivialCuspForm, hT]
    simp only [tens, Multiset.map_singleton, Multiset.singleton_bind, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun a _ => by ring
  refine eq_of_eulerPoly_eq c.2 ?_ ?_
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact pow_ne_zero _ (c1.2 a ha)
  · rw [e1, ← E4, E]
    exact Finset.prod_congr rfl fun x hx => by rw [e3 x hx]
end key
variable {k K : Fld} [NumberField k] [NumberField K] [IsCMField k] [IsCMField K]
theorem exists_weakBaseChange_twistOrbit_exact_at_split (I : In) (hF : F0) (bk : Base k) {h : k ≤ K} (Q : CyclicPrimeStepSquare k K h) {R : Finset (AutomorphicTensorProduct.Pl k)}
    (hA : BCx Q.h' (R.biUnion (ov Q.C.le))) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (sA : ∀ v ∉ R, SphI A v) :
    ∃ X : Isob K, AutomorphicTensorProduct.Unit X ∧ WBC h (twistOrbitSum Q.η Q.d A) (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.η) Q.d X) ∧
      ∀ w, und h w ∉ R → SplitIn Q.C.le (und h w) → SplitIn Q.D.le w ∧ SphI X w ∧
        satI X w = (satI A (und h w)).map (· ^ fd h w) := by
  have bK := (hF k bk K h).1
  have bk' := (hF k bk Q.k' Q.C.le).1
  have bK' := (hF k bk Q.K' (h.trans Q.D.le)).1
  obtain ⟨a', ua', wa, -⟩ := I.bc k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr bk.1 bk'.1 A uA
  have lS := ((I.locS k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr bk.1 bk'.1 A a' uA ua').2 wa).2
  have sa : ∀ u ∉ R.biUnion (ov Q.C.le), SphI a' u := fun u hu =>
    ((lS u).1 (sA _ fun m => hu ((mem_biUnion_placesOver_iff Q).2 m))).1
  obtain ⟨A'', uA'', eA''⟩ := hA a' ua' sa
  have wA : WBC Q.h' a' A'' := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := Q.h') (R.biUnion (ov Q.C.le)).finite_toSet.compl_mem_cofinite] with x hx
    exact (eA'' x hx).2
  have ca : cjI Q.σ a' = a' := ((I.p1 k Q.k' Q.d Q.s Q.σ _ Q.C Q.pr A A a' a' uA uA ua' ua').1 wa).1
  have c1 : WBC Q.h' (cjI Q.σ a') (cjI Q.τ A'') := ((I.wops Q.k' Q.K' Q.h' a' 0 A'' 0).2 wA).2.2.2.2.1 Q.σ Q.τ Q.cp
  rw [ca] at c1
  have cA : cjI Q.τ A'' = A'' := weakBaseChange_unique₂ I (LocalBaseChange₃.unitary_isobaricConj₂ uA'' _) uA'' c1 wA
  obtain ⟨X, uX, wX⟩ := (I.desc K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bK'.1).2.2.1 A'' uA'' cA
  have w1 : WBC (Q.C.le.trans Q.h') A A'' := ((I.wops k Q.k' Q.C.le A 0 a' 0).2 wa).2.2.2.2.2 Q.K' Q.h' A'' wA
  refine ⟨X, uX, weakLift_keyB I Q.D Q.pr uX uA'' wX w1, ?_⟩
  intro w hw hs
  obtain ⟨u, hu⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.C.le (und h w)
  have hs' : SplitIn Q.C.le (und Q.C.le u) := hu ▸ hs
  obtain ⟨sD, x, ⟨a, b⟩, -⟩ := Q.pl u hs' w hu.symm
  subst a b
  have hR : und Q.C.le (und Q.h' x) ∉ R := fun m => hw (by rw [und_und_comm]; exact m)
  obtain ⟨s1, e1⟩ := eA'' x fun m => hR ((mem_biUnion_placesOver_iff Q).1 m)
  have lX := ((I.locS K Q.K' Q.d Q.t Q.τ _ Q.D Q.pr bK.1 bK'.1 X A'' uX uA'').2 wX).2 x
  have sX := lX.2.1 (hecke_unramified_of_splitIn Q.D Q.pr sD) s1
  refine ⟨sD, sX, ?_⟩
  have e2 := (lX.1 sX).2
  have e3 := ((lS (und Q.h' x)).1 (sA _ hR)).2
  have f1 := inertiaDeg_eq_one_of_splitIn Q.D Q.pr sD
  have f2 := inertiaDeg_eq_one_of_splitIn Q.C Q.pr hs'
  have f3 := inertiaDeg_mul_square_comm Q x
  rw [f1, f2, mul_one, one_mul] at f3
  rw [f1] at e2
  rw [f2] at e3
  simp only [pow_one, Multiset.map_id'] at e2 e3
  rw [← e2, e1, e3, f3, und_und_comm]
theorem weakBaseChange_descent_of_patching (I : In) (hF : F0) (hP : PatchH) : BaseChangeDescent₂ := by
  intro k _ _ bk K _ _ h R H A uA sA
  let 𝓕 : Set (Hecke K × ℕ × Isob K) := {p | 0 < p.2.1 ∧ p.1.pow p.2.1 = Hecke.one K ∧ UH p.1 ∧ AutomorphicTensorProduct.Unit p.2.2 ∧
    ∃ η : Hecke k, p.1 = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η ∧ WBC h (twistOrbitSum η p.2.1 A) (twistOrbitSum p.1 p.2.1 p.2.2)}
  refine Exists.elim (hP K {w | und h w ∉ R} (fun w t => t = (satI A (und h w)).map (· ^ fd h w)) 𝓕 ?_ ?_) fun X hX =>
    ⟨X, hX.1, fun w hw => hX.2 w hw⟩
  · rintro p ⟨p0, p1, p2, p3, η, hp, p4⟩
    refine ⟨p0, p1, p2, p3, ?_⟩
    rintro q ⟨-, -, q2, q3, ξ, hq, q4⟩
    have a := weakBaseChange_twistOrbit I p4 ξ q.2.1
    have b := weakBaseChange_twistOrbit I q4 η p.2.1
    rw [← hq, orbT_comm ξ η] at a
    rw [← hp] at b
    exact weakBaseChange_unique₂ I (LocalBaseChange₃.unitary_twistOrbit₂ I.glob q2 _ (LocalBaseChange₃.unitary_twistOrbit₂ I.glob p2 _ p3))
      (LocalBaseChange₃.unitary_twistOrbit₂ I.glob p2 _ (LocalBaseChange₃.unitary_twistOrbit₂ I.glob q2 _ q3)) a b
  · intro U
    obtain ⟨Q, hU, hQ⟩ := H (U.image (und h))
    obtain ⟨X, uX, wX, eX⟩ := exists_weakBaseChange_twistOrbit_exact_at_split I hF bk Q hQ uA sA
    refine ⟨(LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h Q.η, Q.d, X), ⟨Q.pr.pos, BaseChangeAndInduction.eta_pow Q.D, BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime Q.D Q.pr, uX, Q.η, rfl, wX⟩, fun w hw hG => ?_⟩
    have hs := hU (und h w) (Finset.mem_image_of_mem _ hw) hG
    obtain ⟨sD, s2, e⟩ := eX w hG hs
    exact ⟨hecke_loc_eq_one_of_splitIn Q.D Q.pr sD, s2, e⟩
end CMBaseChange
end
end
