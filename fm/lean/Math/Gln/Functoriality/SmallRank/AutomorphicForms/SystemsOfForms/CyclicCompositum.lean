import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicStepTranslation
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace CyclicCompositum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section gen
variable {k K k' K₁ : Fld} [NumberField k] [NumberField K] [NumberField k'] [NumberField K₁]
  {d : ℕ} {s t : G} {σ : k' ≃+* k'} {τ : K₁ ≃+* K₁} {η : Hecke k}
theorem exists_place_over_compatible_places (g : GalOver k k') (h : k ≤ K) (hk : k ≤ k') (a₁ : K ≤ K₁) (a₂ : k' ≤ K₁) (e : K₁ = K ⊔ k')
    (hD : ∀ c ∈ Gal k, ∃ a ∈ Gal k', a⁻¹ * c ∈ Gal K) (w' : AutomorphicTensorProduct.Pl k') (w : AutomorphicTensorProduct.Pl K) (ee : und h w = und hk w') :
    ∃ x : AutomorphicTensorProduct.Pl K₁, und a₂ x = w' ∧ und a₁ x = w := by
  subst e
  obtain ⟨-, -, -, f4, f5, -, -⟩ := CMBaseChange.f1 k k' g
  obtain ⟨P, hP, rfl⟩ := CMBaseChange.exists_maximal_ideal_place_eq w
  obtain ⟨Q, hQ, rfl⟩ := CMBaseChange.exists_maximal_ideal_place_eq w'
  rw [(f4 k K h P hP).1, (f4 k k' hk Q hQ).1] at ee
  obtain ⟨c, hc, rfl⟩ := f5 P hP Q hQ ee
  obtain ⟨a, ha, haL⟩ := hD c hc
  have hR : ((a⁻¹ * c) • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  refine ⟨(PolarisedDeformation.pt (K ⊔ k' : Fld) _ hR).v, ?_, ?_⟩
  · rw [(f4 k' _ a₂ _ hR).1]
    have hR' : (a⁻¹ • c • P).IsMaximal := by rwa [← mul_smul]
    have := CMBaseChange.place_smul_eq_of_mem_gal (E := k') hQ (inv_mem ha) hR'
    rw [← this]
    congr 2
    exact mul_smul _ _ _
  · rw [(f4 K _ a₁ _ hR).1]
    exact CMBaseChange.place_smul_eq_of_mem_gal hP haL hR
theorem pl {h : k ≤ K} (C : CycExt k k' d s σ η) (D : CycExt K K₁ d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)) (hd : d.Prime) (h' : k' ≤ K₁)
    (e : K₁ = K ⊔ k') (hD : ∀ c ∈ Gal k, ∃ a ∈ Gal k', a⁻¹ * c ∈ Gal K) (w' : AutomorphicTensorProduct.Pl k')
    (sp : SplitIn C.le (und C.le w')) (w : AutomorphicTensorProduct.Pl K) (ee : und h w = und C.le w') :
    SplitIn D.le w ∧ ∃! x, und h' x = w' ∧ und D.le x = w := by
  have g := AutomorphicTensorProduct.galOver_of_cyc C
  have spD : SplitIn D.le w := by
    refine (AutomorphicTensorProduct.splitIn_iff D hd w).2 ?_
    have e1 := (AutomorphicTensorProduct.splitIn_iff C hd _).1 sp
    have e2 := localCharacter_nmH_eq_characterCompNorm (χ := η) ee
    have e3 : lch η (und C.le w') = 1 := e1
    rw [e3] at e2
    exact e2.trans (characterCompNorm_one ..)
  obtain ⟨x, hx, hx'⟩ := exists_place_over_compatible_places g h C.le D.le h' e hD w' w ee
  refine ⟨spD, x, ⟨hx, hx'⟩, fun y hy => ?_⟩
  have comm : ∀ z : AutomorphicTensorProduct.Pl K₁, und h (und D.le z) = und C.le (und h' z) := fun z =>
    (BaseChangeAndInduction.placeUnder_trans₂ h D.le z).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ C.le h' z)
  have inj : Set.InjOn (und h') (↑(BaseChangeAndInduction.ov D.le w) : Set (AutomorphicTensorProduct.Pl K₁)) := by
    refine Finset.injOn_of_surjOn_of_card_le (t := BaseChangeAndInduction.ov C.le (und C.le w')) _ (fun z hz => ?_) (fun u hu => ?_) ?_
    · rw [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆] at hz ⊢
      rw [← comm, hz, ee]
    · obtain ⟨z, hz, hz'⟩ := exists_place_over_compatible_places g h C.le D.le h' e hD u w (ee.trans (BaseChangeAndInduction.mem_placesOver₆.1 hu).symm)
      exact ⟨z, BaseChangeAndInduction.mem_placesOver₆.2 hz', hz⟩
    · rw [CMBaseChange.card_placesOver_of_splitIn D hd spD, CMBaseChange.card_placesOver_of_splitIn C hd sp]
  exact inj (BaseChangeAndInduction.mem_placesOver₆.2 hy.2) (BaseChangeAndInduction.mem_placesOver₆.2 hx') (hy.1.trans hx.symm)
theorem ev_fib (h : k ≤ K) {Q : AutomorphicTensorProduct.Pl K → Prop} (H : ∀ᶠ x in cofinite, Q x) :
    ∀ᶠ u : AutomorphicTensorProduct.Pl k in cofinite, ∀ x, und h x = u → Q x := by
  have f : {x | ¬ Q x}.Finite := H
  filter_upwards [(f.image (und h)).eventually_cofinite_notMem] with u hu x hx
  by_contra q
  exact hu ⟨x, q, hx⟩
theorem satake_ne_zero_of_forall_spherical (I : AutomorphicTensorProduct.In) {A : Isob k} {x} (s : ∀ π ∈ A, (π.f.loc x).Sph) : ∀ a ∈ satI A x, a ≠ 0 := fun a ha => by
  obtain ⟨π, m, ha⟩ := Multiset.mem_bind.1 ha
  exact BaseChangeAndInduction.SupportCharacterSeparation.sat_ne I.glob π.f π.2 (s π m) a ha
theorem isWeakInduction_eq (I : AutomorphicTensorProduct.In) (h : k ≤ K) {b : Isob K} {A A' : Isob k} (w : IsWeakAutomorphicInduction h b A) (w' : IsWeakAutomorphicInduction h b A') : A = A' := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k A A' ?_
  filter_upwards [w, w', UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob A'] with v a a' s s'
  exact BaseChangeAndInduction.eq_of_eulerPoly_eq (satake_ne_zero_of_forall_spherical I s) (satake_ne_zero_of_forall_spherical I s') (a.trans a'.symm)
theorem split_eq (I : AutomorphicTensorProduct.In) {h : k ≤ K} (C : CycExt k k' d s σ η) (D : CycExt K K₁ d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)) (hd : d.Prime) (h' : k' ≤ K₁)
    (e : K₁ = K ⊔ k') (hD : ∀ c ∈ Gal k, ∃ a ∈ Gal k', a⁻¹ * c ∈ Gal K) {b : Isob K} {S : Isob K₁} {z : Isob k} {Y Y' : Isob k'}
    (wb : WBC D.le b S) (wz : IsWeakAutomorphicInduction h b z) (wy : WBC C.le z Y) (wy' : IsWeakAutomorphicInduction h' S Y') :
    ∀ᶠ u : AutomorphicTensorProduct.Pl k' in cofinite, SplitIn C.le (und C.le u) → satI Y u = satI Y' u := by
  have a1 : ∀ᶠ u : AutomorphicTensorProduct.Pl k' in cofinite, eulerPolynomial₂ (satI z (und C.le u)) =
      ∏ᶠ w ∈ {w | und h w = und C.le u}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI b w)) := BaseChangeAndInduction.eventually_placeUnder wz
  filter_upwards [a1, wy, wy', ev_fib h' wb, UnitarityOfLifts.all_sph I.glob Y, UnitarityOfLifts.all_sph I.glob Y'] with u a1 a2 a3 a4 s1 s2 sp
  have f1 : fd C.le u = 1 := CMBaseChange.inertiaDeg_eq_one_of_splitIn C hd sp
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (satake_ne_zero_of_forall_spherical I s1) (satake_ne_zero_of_forall_spherical I s2) ?_
  rw [a2, f1]
  simp only [pow_one, Multiset.map_id']
  rw [a1, a3]
  refine Eq.trans (Ai.finprod_places_over_eq_prod (h := h) (und C.le u) _) (Eq.trans ?_ (Ai.finprod_places_over_eq_prod (h := h') u _).symm)
  symm
  refine Finset.prod_bij (fun x _ => und D.le x) ?_ ?_ ?_ ?_
  · intro x hx
    exact BaseChangeAndInduction.mem_placesOver₆.2 (((BaseChangeAndInduction.placeUnder_trans₂ h D.le x).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ C.le h' x)).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hx]))
  · intro x₁ h₁ x₂ h₂ ee
    have m : und h (und D.le x₁) = und C.le u :=
      ((BaseChangeAndInduction.placeUnder_trans₂ h D.le x₁).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ C.le h' x₁)).trans (by rw [BaseChangeAndInduction.mem_placesOver₆.1 h₁])
    obtain ⟨-, x₀, -, un⟩ := pl C D hd h' e hD u sp _ m
    exact (un x₁ ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₁, rfl⟩).trans (un x₂ ⟨BaseChangeAndInduction.mem_placesOver₆.1 h₂, ee.symm⟩).symm
  · intro w hw
    obtain ⟨-, x, ⟨a, b⟩, -⟩ := pl C D hd h' e hD u sp w (BaseChangeAndInduction.mem_placesOver₆.1 hw)
    exact ⟨x, BaseChangeAndInduction.mem_placesOver₆.2 a, b⟩
  · intro x hx
    have ee := BaseChangeAndInduction.mem_placesOver₆.1 hx
    have m : und h (und D.le x) = und C.le u :=
      ((BaseChangeAndInduction.placeUnder_trans₂ h D.le x).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ C.le h' x)).trans (by rw [ee])
    have sD := (pl C D hd h' e hD u sp _ m).1
    have f2 := CMBaseChange.inertiaDeg_eq_one_of_splitIn D hd sD
    have f3 : fd h (und D.le x) * fd D.le x = fd C.le (und h' x) * fd h' x :=
      (BaseChangeAndInduction.fd_trans h D.le x).symm.trans (BaseChangeAndInduction.fd_trans C.le h' x)
    rw [f2, ee, f1, mul_one, one_mul] at f3
    rw [a4 x ee, f2, f3]
    simp
end gen
end CyclicCompositum
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace CyclicCompositum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.TwistActionPoleCount
theorem exists_solubleStep_of_primeCyclicTower {F₀ k K : Fld} {n : ℕ} (h : PrimeCyclicTowerLe n k K) (a : ∃ L, F₀ ≤ k ∧ k ≤ L ∧ SolStep F₀ L) :
    ∃ L, F₀ ≤ K ∧ K ≤ L ∧ SolStep F₀ L := by
  induction h with
  | refl n k => exact a
  | step n k k' k'' d s σ η C _ hd ih =>
    obtain ⟨L, a, b, S⟩ := ih a
    obtain ⟨ξ, hξ, -⟩ := C.hom
    obtain ⟨E, hS, hE⟩ := WeilDeligneTheory.B.core_field (SolubleTowers.Tw.sol_of S) (ξ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti b))) k''
      fun g hg => (hξ _).2 hg
    refine ⟨E, a.trans C.le, fun x hx => mem_of_fixed fun g hg => ?_, hS.step⟩
    obtain ⟨gL, f⟩ := (hE g).1 hg
    exact CharactersWithLocalConditions.mem_Gal.1 ((hξ _).1 (f 1 (one_mem _) ⟨g, gL⟩ (by simp))) x hx
section cyc
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eta_u' (C : CycExt k k' d s σ η) (hd : d.Prime) : η.cusp.Unitary := hecke_cusp_unitary_of_norm_eq_one (eta_norm hd.pos (eta_pow AutomorphicTensorProduct.places C hd))
theorem per' (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) : (HeckePowerTwist η 1)^[d] a = a := by
  rw [At.it, Tt_fix_iff]
  exact PotentialAutomorphyCyclicTowers.tw_one _ fun x => Units.ext (by rw [hecke_val_pow, eta_pow AutomorphicTensorProduct.places C hd]; rfl)
theorem dn_it' (I : AutomorphicTensorProduct.In) (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) (Y : Isob k') (u : a.f.Unitary) (uY : AutomorphicTensorProduct.Unit Y)
    (w : WBC C.le {a} Y) (j : ℕ) : ((HeckePowerTwist η 1)^[j] a).f.Unitary ∧ WBC C.le {(HeckePowerTwist η 1)^[j] a} Y := by
  rw [At.it]
  have un : ∀ j, (HeckePowerTwist η j a).f.Unitary := fun j => unitary_twist_pow η (eta_u' C hd) u j
  refine ⟨un j, ?_⟩
  induction j with
  | zero => rw [Tt_zero]; exact w
  | succ j ih =>
    have := ((I.p1 k k' d s σ η C hd {HeckePowerTwist η j a} {HeckePowerTwist η j a} Y Y (At.un1 (un j)) (At.un1 (un j)) uY uY).1 ih).2.1
    rw [Tt_add, At.tt_one]
    simpa [twI] using this
theorem isobaricInner_add_left (A B C : Isob k) : ipI (A + B) C = ipI A C + ipI B C := by simp [ipI]
theorem isobaricInner_add_right (A B C : Isob k) : ipI C (A + B) = ipI C A + ipI C B := by simp [ipI, Multiset.sum_map_add]
theorem card_eq_one_of_isobaricInner_self_eq_one {z : Isob k} (h : ipI z z = 1) : z.card = 1 := by
  have l : z.card • 1 ≤ (z.map fun a => z.count a).sum := by
    have := Multiset.card_nsmul_le_sum (s := z.map fun a => z.count a) (a := 1) (fun x hx => by
      obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.count_pos.2 m)
    simpa using this
  have l' : z.card ≤ 1 := by
    have t : z.card • 1 ≤ ipI z z := l
    rw [h] at t
    simpa using t
  have n : z.card ≠ 0 := fun e => by
    rw [Multiset.card_eq_zero.1 e] at h
    simp [ipI] at h
  omega
theorem twistOrbitSum_eq_nsmul_of_fixed {A : Isob k} (hf : twI η A = A) (p : ℕ) : twistOrbitSum η p A = p • A := by
  have m : A.map (HeckePowerTwist η 1) = A := (Multiset.map_congr rfl fun a _ => At.tt_one η a).trans hf
  have e : ∀ j, A.map (HeckePowerTwist η 1)^[j] = A := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', ← Multiset.map_map, ih, m]
  rw [At.twistOrbit_eq_sum_iterate, Finset.sum_congr rfl fun j _ => e j]
  simp
theorem isobaricInner_nsmul (A C : Isob k) (p : ℕ) : ipI C (p • A) = p * ipI C A := by
  induction p with
  | zero => simp [ipI]
  | succ p ih => rw [succ_nsmul, isobaricInner_add_right, ih]; ring
end cyc
variable (c : Kf)
theorem k1M : c.K₁ ≤ c.M := by rw [c.e]; exact sup_le c.hM c.le
theorem admF (hT : TwF) : Adm c.F := (hT.2.2.2.2.2.1 c.F).2.1 (Or.inr c.tc)
theorem admissible_compositum_base (hT : TwF) : Adm c.K := by
  obtain ⟨F₀, L, nF, tr, a, b, S⟩ := admF c hT
  obtain ⟨n, hn⟩ := hT.2.1 c.F c.M inferInstance c.sol
  obtain ⟨L', a', b', S'⟩ := exists_solubleStep_of_primeCyclicTower hn ⟨L, a, b, S⟩
  exact ⟨F₀, L', nF, tr, a.trans c.h, c.hM.trans b', S'⟩
theorem surj : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.K, a⁻¹ * g ∈ Gal c.F₁ := by
  intro g hg
  obtain ⟨ξ, hξ, hs⟩ := c.C.hom
  have tK : c.t ∈ Gal c.K := c.D.mem
  have tF : c.t ∈ Gal c.F := CharactersWithLocalConditions.Gal_anti c.h tK
  have et : ξ ⟨c.t, tF⟩ = Multiplicative.ofAdd 1 := by
    have e1 : ξ (⟨c.t, tF⟩⁻¹ * ⟨c.s, c.C.mem⟩) = 1 := (hξ _).2 c.ts
    rw [map_mul, map_inv, hs, inv_mul_eq_one] at e1
    exact e1
  have : NeZero c.p := ⟨c.pp.ne_zero⟩
  refine ⟨c.t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val, pow_mem tK _, ?_⟩
  have tp : c.t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val ∈ Gal c.F := pow_mem tF _
  refine (hξ ⟨_, mul_mem (inv_mem tp) hg⟩).1 ?_
  have e2 : (⟨_, mul_mem (inv_mem tp) hg⟩ : Gal c.F) = (⟨c.t, tF⟩ ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val)⁻¹ * ⟨g, hg⟩ := rfl
  rw [e2, map_mul, map_inv, map_pow, et, inv_mul_eq_one, ← ofAdd_nsmul]
  apply Multiplicative.toAdd.injective
  simp
theorem hD : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.F₁, a⁻¹ * g ∈ Gal c.K := by
  intro g hg
  obtain ⟨b, hb, hf⟩ := surj c g hg
  have bF := CharactersWithLocalConditions.Gal_anti c.h hb
  refine ⟨b * (b⁻¹ * g) * b⁻¹, (AutomorphicTensorProduct.galOver_of_cyc c.C).2 b bF _ hf, ?_⟩
  have : (b * (b⁻¹ * g) * b⁻¹)⁻¹ * g = b := by group
  rwa [this]
theorem qq (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) : AIx c.F₁ c.K₁ ∧ TPx c.K₁ := by
  have tc : IsTowerOverCMField c.F₁ := by
    obtain ⟨k, nk, m, cm, tw⟩ := c.tc
    exact ⟨k, nk, m + 1, cm, .step m k c.F c.F₁ c.p c.s c.σ c.η c.C tw c.pp⟩
  have sol : SolStep c.F₁ c.M := by
    have := (hT.2.2.2.1 c.F c.M c.F₁ inferInstance c.C.le c.sol).1
    rwa [sup_eq_left.2 c.le] at this
  have lt := lt_of_lt_of_le (InductionConfiguration.rank_lt c.toCfg) hc
  exact ⟨(q c.F₁ c.M c.F₁ c.K₁ tc sol lt le_rfl c.h₁ (k1M c)).1, (q c.F₁ c.M c.K₁ c.K₁ tc sol lt c.h₁ le_rfl (k1M c)).2.2⟩
theorem descent_of_weakInduction_of_weakBaseChange (I : AutomorphicTensorProduct.In) (SC : SplitC) (ac : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange c.C.le) {b : Isob c.K} {S₂ : Isob c.K₁} {y z : Isob c.F}
    (wb : WBC c.D.le b S₂) (wz : IsWeakAutomorphicInduction c.h b z) (uz : AutomorphicTensorProduct.Unit z) (d : c.IsInductionDescent S₂ y) : c.IsInductionDescent S₂ z := by
  obtain ⟨uy, Y', uY', w1, w2⟩ := d
  obtain ⟨Y, uY, wY⟩ := At.exists_unitary_weakBaseChange I c.C.le ac z uz
  have e : Y = Y' := SC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp Y Y' (split_eq I c.C c.D c.pp c.h₁ c.e (hD c) wb wz wY w2)
  exact ⟨uz, Y, uY, wY, e ▸ w2⟩
theorem weakInduction_zero {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) : IsWeakAutomorphicInduction h (0 : Isob K) (0 : Isob k) :=
  Eventually.of_forall fun v => by simp [satI, eulerPolynomial₂]
theorem isobaricInner_weakInduction_eq (I : AutomorphicTensorProduct.In) (W : ExactLiftsAreWeakLifts) (ai : AIx c.F₁ c.K₁) {S₂ : Isob c.K₁} {Y : Isob c.F₁} (u : AutomorphicTensorProduct.Unit S₂)
    (orth : ∀ a ∈ S₂, ∀ b ∈ S₂, ∀ A B : Isob c.F₁, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction c.h₁ {a} A → IsWeakAutomorphicInduction c.h₁ {b} B →
      ipI A B = if a = b then 1 else 0) (w : IsWeakAutomorphicInduction c.h₁ S₂ Y) : ipI Y Y = ipI S₂ S₂ := by
  have ex : ∀ a, a ∈ S₂ → ∃ A : Isob c.F₁, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction c.h₁ {a} A := fun a m => by
    have ua : AutomorphicTensorProduct.Unit ({a} : Isob c.K₁) := At.un1 (u a m)
    obtain ⟨A, xa⟩ := ai {a} ua
    exact ⟨A, xa.1, (W c.F₁ c.K₁ c.h₁ A {a}).1 ua xa⟩
  choose! f uf wf using ex
  have wR : ∀ R : Isob c.K₁, (∀ a ∈ R, a ∈ S₂) → IsWeakAutomorphicInduction c.h₁ R (R.map f).sum ∧ AutomorphicTensorProduct.Unit (R.map f).sum := fun R => by
    induction R using Multiset.induction_on with
    | empty => exact fun _ => ⟨by simpa using weakInduction_zero c.h₁, fun π h => by simp at h⟩
    | cons a R ih =>
      intro m
      obtain ⟨i1, i2⟩ := ih fun b hb => m b (Multiset.mem_cons_of_mem hb)
      have ma := m a (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add]
      exact ⟨((I.wops _ _ c.h₁ _ _ _ _).1 (wf a ma)).1 i1, fun π h => (Multiset.mem_add.1 h).elim (uf a ma π) (i2 π)⟩
  have eY : Y = (S₂.map f).sum := isWeakInduction_eq I c.h₁ w (wR S₂ fun _ h => h).1
  have e1 : ∀ a ∈ S₂, ∀ R : Isob c.K₁, (∀ b ∈ R, b ∈ S₂) → ipI (f a) (R.map f).sum = R.count a := fun a ma R => by
    induction R using Multiset.induction_on with
    | empty => intro _; simp [ipI]
    | cons b R ih =>
      intro m
      have mb := m b (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, isobaricInner_add_right, ih fun x hx => m x (Multiset.mem_cons_of_mem hx),
        orth a ma b mb _ _ (uf a ma) (uf b mb) (wf a ma) (wf b mb), Multiset.count_cons]
      by_cases e : a = b <;> simp [e]; omega
  have e2 : ∀ R : Isob c.K₁, (∀ b ∈ R, b ∈ S₂) → ipI (R.map f).sum (S₂.map f).sum = ipI R S₂ := fun R => by
    induction R using Multiset.induction_on with
    | empty => intro _; simp [ipI]
    | cons a R ih =>
      intro m
      have ma := m a (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, isobaricInner_add_left, ih fun x hx => m x (Multiset.mem_cons_of_mem hx),
        e1 a ma S₂ fun _ h => h]
      simp [ipI]
  rw [eY]
  exact e2 S₂ fun _ h => h
theorem single (I : AutomorphicTensorProduct.In) (SC : SplitC) (W : ExactLiftsAreWeakLifts) (hAC : CyclicInductionAndBaseChange) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n)
    (des : c.DeepInductionsCuspidalDistinct) {x : CF c.K} (ux : x.f.Unitary) {S₁ : Isob c.K₁} (uS : AutomorphicTensorProduct.Unit S₁) (ws : WBC c.D.le {x} S₁)
    {P : Ideal Zb} {N : Fld} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (hP : P.IsMaximal) (hN : Lvl c.F c.M N) (fψ : HasFiniteLevel₅ ψ)
    (lv : LevAt c.F N (wS S₁) P) (dp : Deep c.F N ψ P) (art : IsArt ψ μ) (uμ : UH μ) {z : Isob c.F}
    (xa : IsExactInduction c.F (twI μ {x}) z) : z.card = 1 := by
  have acK := hAC c.K c.K₁ c.p c.t c.τ _ c.D c.pp (admissible_compositum_base c hT)
  have acF := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (admF c hT)
  have inv : c.Inv S₁ := ⟨uS, ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp {x} {x} S₁ S₁ (At.un1 ux) (At.un1 ux) uS uS).1 ws).1⟩
  obtain ⟨⟨y', dy⟩, orth, third⟩ := des S₁ P N ψ _ inv hP hN fψ lv dp ⟨μ, art, rfl⟩
  have ub : AutomorphicTensorProduct.Unit (twI μ {x}) := CuspFormLocalComponents₂.unitary_isobaricTwist uμ (At.un1 ux)
  have uN : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uμ
  have uS₂ := CuspFormLocalComponents₂.unitary_isobaricTwist uN uS
  have wz : IsWeakAutomorphicInduction c.h (twI μ {x}) z := (W c.F c.K c.h z _).1 ub xa
  have wb : WBC c.D.le (twI μ {x}) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) := BaseChangeAndInduction.weakBaseChange_twist I.glob ws μ
  have dz := descent_of_weakInduction_of_weakBaseChange c I SC acF.2.1 wb wz xa.1 dy
  by_cases fx : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) {x} = {x}
  · have fb : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) (twI μ {x}) = twI μ {x} := by rw [CMBaseChange.twI_comm, fx]
    have fz : twI c.η z = z := by
      have := ((I.wops _ _ c.h z z (twI μ {x}) (twI μ {x})).1 wz).2.2.2.1 c.η
      rw [fb] at this
      exact isWeakInduction_eq I c.h this wz
    obtain ⟨uz, Y, uY, wY, wA⟩ := dz
    have e1 : ipI Y Y = c.p * ipI z z := by
      rw [((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp z z Y Y uz uz uY uY).1 wY).2.2.1 wY, twistOrbitSum_eq_nsmul_of_fixed fz, isobaricInner_nsmul]
    have e2 : ipI (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) = c.p * 1 := by
      rw [((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp _ _ _ _ ub ub uS₂ uS₂).1 wb).2.2.1 wb, twistOrbitSum_eq_nsmul_of_fixed fb, isobaricInner_nsmul]
      simp [twI, ipI]
    have e3 := isobaricInner_weakInduction_eq c I W (qq c hT q hc).1 uS₂ orth wA
    rw [e1, e2] at e3
    exact card_eq_one_of_isobaricInner_self_eq_one (Nat.eq_of_mul_eq_mul_left c.pp.pos e3)
  · exact (third ((acK.2.2.1 x S₁ (At.un1 ux) uS ws).1 fx) z z dz dz).1
end CyclicCompositum
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace CyclicCompositum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.TwistActionPoleCount
theorem lev_mono {F N N' : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : N ≤ N') (l : LevAt F N Θ P) : LevAt F N' Θ P :=
  fun t ht u hu g => l t ht u ⟨hu.1, CharactersWithLocalConditions.Gal_anti h hu.2⟩ g
theorem lvl_all {F M : Fld} [NumberField M] (g : GalOver F M) {ι : Type} (s : Finset ι) (Q : ι → Fld → Prop)
    (mono : ∀ i N N', N ≤ N' → Q i N → Q i N')
    (ex : ∀ i ∈ s, ∀ N₀ : Fld, FiniteDimensional ℚ N₀ → M ≤ N₀ → ∃ N, Lvl F M N ∧ N₀ ≤ N ∧ Q i N) :
    ∃ N, Lvl F M N ∧ ∀ i ∈ s, Q i N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M, ⟨inferInstance, g, le_rfl⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N₁, l₁, q₁⟩ := ih fun i hi => ex i (Finset.mem_insert_of_mem hi)
    obtain ⟨N, l, le, q⟩ := ex a (Finset.mem_insert_self _ _) N₁ l₁.1 l₁.2.2
    refine ⟨N, l, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact q
    · exact mono i N₁ N le (q₁ i hi)
theorem lev_ex (S : SyA) {F K M : Fld} [NumberField F] [NumberField K] [NumberField M] (h : F ≤ K) (hM : K ≤ M) {m : ℕ} {Θ : PrimeIndexedFunctionSystem}
    (hs : IsCharacterSystem K m Θ) {P : Ideal Zb} (hP : P.IsMaximal) (N₀ : Fld) (f : FiniteDimensional ℚ N₀) (l : M ≤ N₀) :
    ∃ N, Lvl F M N ∧ N₀ ≤ N ∧ LevAt F N Θ P := by
  obtain ⟨N, a, b, d⟩ := ((S F K h m 0 Θ 0).1 hs).2.2.2.1 P hP N₀ f
  exact ⟨N, ⟨a.1, a.2.1, l.trans b⟩, b, d⟩
theorem res_one {H : Subgroup G} {θ : G → ℂ} {g : G} (hg : g ∈ H) : restrictConjCharacter H 1 θ g = θ g := by simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem res_not {H : Subgroup G} {θ : G → ℂ} {g : G} (hg : g ∉ H) : restrictConjCharacter H 1 θ g = 0 := by simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
section sys
variable {F K : Fld} [NumberField F] [NumberField K]
theorem cS_res (h : F ≤ K) (χ : Gal F →* ℂˣ) : CharacterSystemRestriction K (cS F χ) = cS K (χ.comp (inc h)) := by
  funext P
  by_cases hP : P.IsMaximal
  · funext g
    simp only [CharacterSystemRestriction, cS, if_pos hP]
    by_cases hg : g ∈ WW K P
    · have gK : g ∈ Gal K := (weilGroup_le_loc hg).2
      have gF : g ∈ Gal F := CharactersWithLocalConditions.Gal_anti h gK
      rw [res_one hg, res_one (weilGroup_le_of_le h hg), res_one hg]
      simp only [subgroupExtendByZero₃, dif_pos gK, dif_pos gF]
      rfl
    · rw [res_not hg, res_not hg]
  · simp only [CharacterSystemRestriction, cS, if_neg hP]
    funext g
    simp [restrictConjCharacter, subgroupExtendByZero₃]
theorem isCharacterSystem_mul_charSystem (S : SyA) (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    IsCharacterSystem K (m * 1) (Θ * cS K ψ) :=
  (((S F K h m 1 Θ (cS K ψ)).1 hs).2.2.1 ((S F K h 0 0 0 0).2.2.1 ψ f)).2.1
theorem ind_tw (S : SyA) (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {χ : Gal F →* ℂˣ} (f : HasFiniteLevel₅ χ) :
    IndS F K Θ * cS F χ = IndS F K (Θ * cS K (χ.comp (inc h))) := by
  have hF : IsCharacterSystem F 1 (cS F χ) := (S F F le_rfl 0 0 0 0).2.2.1 χ f
  rw [← cS_res h χ]
  exact (((S F K h m 1 Θ (cS F χ)).1 hs).2.1 hF).symm
theorem w0 (WS : WsA) : wS (0 : Isob K) = 0 := by
  have := (WS K 0 0).2.1
  simpa using this
theorem ind_sum (WS : WsA) (S : SyA) (h : F ≤ K) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) (R : Multiset (CF F × CF K))
    (H : ∀ p ∈ R, wS {p.1} = IndS F K (wS {p.2} * cS K ψ)) :
    wS (R.map Prod.fst) = IndS F K (wS (R.map Prod.snd) * cS K ψ) := by
  induction R using Multiset.induction_on with
  | empty =>
    funext P g
    simp [IndS, w0 WS]
  | cons p R ih =>
    have i := ih fun q hq => H q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add,
      (WS F _ _).2.1, (WS K _ _).2.1, H p (Multiset.mem_cons_self _ _), i, add_mul]
    have a1 := isCharacterSystem_mul_charSystem S h (WS K {p.2} 0).1 f
    have a2 := isCharacterSystem_mul_charSystem S h (WS K (R.map Prod.snd) 0).1 f
    exact ((((S F K h _ _ _ _).1 a1).2.2.1 a2).2.2).symm
end sys
section it
variable (c : Kf)
theorem hasFiniteLevel_cyclicChar : HasFiniteLevel₅ c.toCfg.sys.η := by
  refine ⟨c.F₁, inferInstance, fun g hg => ?_⟩
  exact (c.C.eta.choose_spec.1 g).2 hg
theorem isArtin_cyclicChar : IsArt c.toCfg.sys.η c.η := c.C.eta.choose_spec.2
theorem hasFiniteLevel_cyclicChar_restrict : HasFiniteLevel₅ c.ηK := by
  obtain ⟨N, f, hN⟩ := hasFiniteLevel_cyclicChar c
  exact ⟨N, f, fun g hg => hN (inc c.h g) hg⟩
theorem isArtin_cyclicChar_compNorm : IsArt c.ηK (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) :=
  AutomorphicTensorProduct.isArt_res c.h (AutomorphicTensorProduct.chi_cont c.C.eta.choose_spec.1) (isArtin_cyclicChar c)
theorem step_T (WS : WsA) (S : SyA) {ψ : Gal c.K →* ℂˣ} {a : CF c.F} {b : CF c.K} (f : HasFiniteLevel₅ ψ)
    (H : wS {a} = IndS c.F c.K (wS {b} * cS c.K ψ)) :
    wS {HeckePowerTwist c.η 1 a} = IndS c.F c.K (wS {HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1 b} * cS c.K ψ) := by
  have e1 : ({HeckePowerTwist c.η 1 a} : Isob c.F) = twI c.η {a} := by simp [twI, At.tt_one]
  have e2 : ({HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1 b} : Isob c.K) = twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) {b} := by simp [twI, At.tt_one]
  rw [e1, e2, (WS c.F {a} 0).2.2.2.1 _ _ (hasFiniteLevel_cyclicChar c) (isArtin_cyclicChar c), (WS c.K {b} 0).2.2.2.1 _ _ (hasFiniteLevel_cyclicChar_restrict c) (isArtin_cyclicChar_compNorm c), H,
    ind_tw S c.h (isCharacterSystem_mul_charSystem S c.h (WS c.K {b} 0).1 f) (hasFiniteLevel_cyclicChar c), mul_right_comm]
theorem iter_T (WS : WsA) (S : SyA) {ψ : Gal c.K →* ℂˣ} {a : CF c.F} {b : CF c.K} (f : HasFiniteLevel₅ ψ)
    (H : wS {a} = IndS c.F c.K (wS {b} * cS c.K ψ)) (e : ℕ) :
    wS {(HeckePowerTwist c.η 1)^[e] a} = IndS c.F c.K (wS {(HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[e] b} * cS c.K ψ) := by
  induction e with
  | zero => exact H
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_T c WS S f ih
end it
theorem univ_map_eq_sum_singleton {α ι : Type} [Fintype ι] (f : ι → α) : (Finset.univ.val.map f : Multiset α) = ∑ i, ({f i} : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum]
  have := Multiset.sum_map_singleton (Finset.univ.val.map f)
  rw [Multiset.map_map] at this
  exact this.symm
theorem isWeakInduction_sum (I : AutomorphicTensorProduct.In) {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {ι : Type} (s : Finset ι) (A : ι → Isob k)
    (A' : ι → Isob k') (H : ∀ i, IsWeakAutomorphicInduction h (A' i) (A i)) : IsWeakAutomorphicInduction h (∑ i ∈ s, A' i) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using weakInduction_zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((I.wops _ _ h _ _ _ _).1 (H a)).1 ih
end CyclicCompositum
end SolubleTowers.N
end
end
