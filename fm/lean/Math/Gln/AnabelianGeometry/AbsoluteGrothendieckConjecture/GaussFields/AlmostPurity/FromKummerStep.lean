import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Unramified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.TowerIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Main

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

section

variable {N : Type} [Field N]

def autFixedSubfield {K : Type} [Field K] [Algebra K N] (σ : N ≃ₐ[K] N) : Subfield N where
  carrier := {z | σ z = z}
  mul_mem' {a b} ha hb := by
    show σ (a * b) = a * b
    rw [map_mul, show σ a = a from ha, show σ b = b from hb]
  one_mem' := by show σ 1 = 1; exact map_one σ
  add_mem' {a b} ha hb := by
    show σ (a + b) = a + b
    rw [map_add, show σ a = a from ha, show σ b = b from hb]
  zero_mem' := by show σ 0 = 0; exact map_zero σ
  neg_mem' {a} ha := by
    show σ (-a) = -a
    rw [map_neg, show σ a = a from ha]
  inv_mem' a ha := by
    show σ a⁻¹ = a⁻¹
    rw [map_inv₀, show σ a = a from ha]

theorem eval_aut_eq_of_coeff_fixed {K : Type} [Field K] [Algebra K N] (σ : N ≃ₐ[K] N) (G : N[X])
    (hG : ∀ i, σ (G.coeff i) = G.coeff i) (z : N) : G.eval (σ z) = σ (G.eval z) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hG]

theorem aut_fix_adjoin_simple {K : Type} [Field K] [Algebra K N] (L : Subfield N) (x : N)
    (σ : N ≃ₐ[K] N) (hL : ∀ z ∈ L, σ z = z) (hx : σ x = x) :
    ∀ z ∈ ((IntermediateField.adjoin L {x} : IntermediateField L N) : Set N), σ z = z := by
  intro z hz
  have hle : IntermediateField.adjoin L {x} ≤
      (autFixedSubfield σ).toIntermediateField (fun a => hL _ a.2) := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hx
  exact hle hz

theorem traceIdentity_simple_step (v : AddValuation N (WithTop ℝ)) {K : Type} [Field K] [Algebra K N]
    (G : N[X]) (x u c : N) (hGx : G.eval x = 0) (hGc : ∀ i, G.coeff i ∈ addValuationIntegers v)
    (hx : x ∈ addValuationIntegers v) (hu : v u = 0) (hGd : G.derivative.eval x = c * u)
    (D S : (N ≃ₐ[K] N) → Prop) (hD : ∀ σ, D σ → ∀ i, σ (G.coeff i) = G.coeff i)
    (hS : ∀ σ, D σ → (S σ ↔ σ x = x)) :
    hasTraceIdentity ((addValuationIntegers v : Subring N) : Set N) D S c := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hu; exact WithTop.top_ne_zero hu
  have hui : u⁻¹ ∈ addValuationIntegers v := by
    show 0 ≤ v u⁻¹
    rw [AddValuation.map_inv, hu, neg_zero]
  have hG' : G.map (algebraMap N N) = G := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
  have haev : ∀ y, aeval y G = G.eval y := by
    intro y
    rw [aeval_def, eval₂_eq_eval_map, hG']
  refine ⟨G.natDegree, fun i => (dividedPolynomial G x).coeff (i : ℕ) * u⁻¹, fun i => x ^ (i : ℕ),
    fun i => ⟨?_, ?_⟩, ?_⟩
  · refine Subring.mul_mem _ ?_ hui
    exact dividedPolynomialCoeffMem_holds N N (addValuationIntegers v) G x (fun i => by simpa using hGc i) hx i
  · exact Subring.pow_mem _ hx _
  · intro σ hσ
    have hroot : aeval (σ x) G = 0 := by
      rw [haev, eval_aut_eq_of_coeff_fixed σ G (hD σ hσ), hGx, map_zero]
    have e1 := dividedPolynomialRootIdentity_holds N N G x (σ x) (by rw [haev, hGx]) hroot
    rw [hG'] at e1
    rw [Fin.sum_univ_eq_sum_range (fun i => (dividedPolynomial G x).coeff i * u⁻¹ * σ (x ^ i)) G.natDegree]
    have e2 : ∑ i ∈ Finset.range G.natDegree, (dividedPolynomial G x).coeff i * u⁻¹ * σ (x ^ i) =
        u⁻¹ * ∑ i ∈ Finset.range G.natDegree, (dividedPolynomial G x).coeff i * σ x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow]; ring
    rw [e2, e1]
    by_cases h : σ x = x
    · rw [if_pos h, if_pos ((hS σ hσ).mpr h), hGd]
      field_simp
    · rw [if_neg h, if_neg (fun hs => h ((hS σ hσ).mp hs)), mul_zero]

theorem addValuation_mul_inv_nonneg_of_eq (v : AddValuation N (WithTop ℝ)) {a b : N} (hb : b ≠ 0)
    (h : v b = v a) : 0 ≤ v (a * b⁻¹) := by
  have hbt : v b ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  rw [AddValuation.map_mul, AddValuation.map_inv, ← h]
  revert hbt
  induction v b using WithTop.recTopCoe with
  | top => intro h; exact absurd rfl h
  | coe r =>
    intro _
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    simp

end

theorem almostPurity_of_kummer_unramified_inertia (apply_eq_root_pow_mul : almostPurityKummerStep) (hUn : unramifiedGeneratorExists) (hVal : galoisValueGroupEq)
    (hCh : inertiaRadicalTowerExists) : almostPurityLemma := by
  intro N _ _ p _ v C K _ _ hConst hCK hvσ hP
  obtain ⟨hPv, δ, hδ, hPK⟩ := hP
  have hp0 : 0 < v (p : N) := by
    rw [hConst.2.2.2]; exact_mod_cast (one_pos : (0 : ℝ) < 1)
  have hvals : ∀ z : N, z ≠ 0 → ∃ c ∈ C, v c = v z := hVal N p v C K hConst hvσ hPv
  obtain ⟨hKI, r, F, y, ⟨hF0, hFr, hFj, hstep⟩, hvF⟩ := hCh N p v C K hConst hCK hvσ hPv
  obtain ⟨G, x, hxI, hx, hGm, hGc, hGx, hG', hgen⟩ :=
    hUn N p v C K hConst hCK hvσ ⟨hPv, δ, hδ, hPK⟩
  set I := valuationInertiaFixedField K v with hI
  have hPI : hasConstValuesAndPthPowersMod p v (C : Set N) (I : Set N) :=
    ⟨fun z _ hz => hvals z hz,
      almostPurityUnramifiedStep_holds N p v K I G x hKI hxI hx hp0 hGm hGc hGx hG' hgen ⟨δ, hδ, hPK⟩⟩
  have hCF : ∀ j ≤ r, C ≤ F j := fun j hj => le_trans hCK (le_trans hKI (hFj j hj).1)
  have hPF : ∀ j ≤ r, hasConstValuesAndPthPowersMod p v (C : Set N) (F j : Set N) := by
    intro j
    induction j with
    | zero => intro _; rw [hF0]; exact hPI
    | succ j ih =>
      intro hj
      have hj' : j < r := hj
      obtain ⟨hyp, hyn, hadj⟩ := hstep j hj'
      obtain ⟨_, hfd, hgal⟩ := hFj j hj'.le
      have := (apply_eq_root_pow_mul N p v C (F j) (y j) hConst (hCF j hj'.le) (hvF j hj'.le) hyp hyn
        (ih hj'.le)).1
      rwa [hadj] at this
  refine ⟨?_, ?_⟩
  · have := hPF r le_rfl
    rwa [hFr, Subfield.coe_top] at this
  intro ε hε
  set ε' := ε / (r + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  have hK2 : ∀ j, j < r → ∃ xj : N, ∃ c ∈ C, v c < ((ε' : ℝ) : WithTop ℝ) ∧ 0 ≤ v xj ∧
      IntermediateField.adjoin (F j) {xj} = IntermediateField.adjoin (F j) {y j} ∧
      (∀ i, 0 ≤ v (algebraMap (F j) N ((minpoly (F j) xj).coeff i))) ∧
      ∃ u : N, v u = 0 ∧
        ((minpoly (F j) xj).map (algebraMap (F j) N)).derivative.eval xj = c * u := by
    intro j hj
    obtain ⟨hyp, hyn, _⟩ := hstep j hj
    obtain ⟨_, hfd, hgal⟩ := hFj j hj.le
    exact (apply_eq_root_pow_mul N p v C (F j) (y j) hConst (hCF j hj.le) (hvF j hj.le) hyp hyn
      (hPF j hj.le)).2 ε' hε'0
  choose! xs cs hcsC hcsv hxs hxadj hmpc us hus hder using hK2
  let S : ℕ → (N ≃ₐ[K] N) → Prop := fun j σ => ∀ z ∈ F j, σ z = z
  have hFmono : ∀ j < r, F j ≤ F (j + 1) := by
    intro j hj z hz
    obtain ⟨_, _, hadj⟩ := hstep j hj
    have : z ∈ ((IntermediateField.adjoin (F j) {y j} : IntermediateField (F j) N) : Set N) :=
      (IntermediateField.adjoin (F j) {y j}).algebraMap_mem ⟨z, hz⟩
    rw [hadj] at this
    exact this
  have hId0 : hasTraceIdentity ((addValuationIntegers v : Subring N) : Set N) (fun _ : N ≃ₐ[K] N => True) (S 0) 1 := by
    refine traceIdentity_simple_step v G x (G.derivative.eval x) 1 hGx (fun i => (hGc i).2) hx hG' (by ring)
      _ _ (fun σ _ i => ?_) (fun σ _ => ?_)
    · obtain ⟨hk, _⟩ := hGc i
      exact σ.commutes ⟨G.coeff i, hk⟩
    · have hfixK : ∀ k ∈ K, σ k = k := fun k hk => σ.commutes ⟨k, hk⟩
      constructor
      · intro h; exact h x (hF0 ▸ hxI)
      · intro hσx z hz
        rw [hF0] at hz
        by_cases hz0 : z = 0
        · rw [hz0, map_zero]
        obtain ⟨c, hcC, hvc⟩ := hvals z hz0
        have hc0 : c ≠ 0 := by
          intro h; rw [h, AddValuation.map_zero] at hvc
          exact hz0 ((AddValuation.top_iff v).mp hvc.symm)
        have hcI : c ∈ I := hKI (hCK hcC)
        have hwI : z * c⁻¹ ∈ I := I.mul_mem hz (I.inv_mem hcI)
        obtain ⟨f, hf, hfe⟩ := hgen _ hwI (addValuation_mul_inv_nonneg_of_eq v hc0 hvc)
        have hσw : σ (z * c⁻¹) = z * c⁻¹ := by
          rw [hfe, ← eval_aut_eq_of_coeff_fixed σ f (fun i => hfixK _ (hf i).1), hσx]
        have hσc : σ c = c := hfixK c (hCK hcC)
        have : z = z * c⁻¹ * c := by field_simp
        rw [this, map_mul, hσw, hσc]
  have hIdj : ∀ j < r, hasTraceIdentity ((addValuationIntegers v : Subring N) : Set N) (S j) (S (j + 1)) (cs j) := by
    intro j hj
    obtain ⟨_, _, hadj⟩ := hstep j hj
    refine traceIdentity_simple_step v ((minpoly (F j) (xs j)).map (algebraMap (F j) N)) (xs j) (us j) (cs j)
      ?_ (fun i => ?_) (hxs j hj) (hus j hj) (hder j hj) _ _ (fun σ hσ i => ?_) (fun σ hσ => ?_)
    · rw [eval_map, ← aeval_def, minpoly.aeval]
    · rw [coeff_map]; exact hmpc j hj i
    · rw [coeff_map]; exact hσ _ ((minpoly (F j) (xs j)).coeff i).2
    · have hmemx : xs j ∈ ((IntermediateField.adjoin (F j) {y j} : IntermediateField (F j) N) :
          Set N) := by
        rw [← hxadj j hj]; exact IntermediateField.mem_adjoin_simple_self _ _
      rw [hadj] at hmemx
      constructor
      · intro h; exact h _ hmemx
      · intro hσx z hz
        have hz' : z ∈ ((IntermediateField.adjoin (F j) {y j} : IntermediateField (F j) N) :
            Set N) := by rw [hadj]; exact hz
        rw [← hxadj j hj] at hz'
        exact aut_fix_adjoin_simple (F j) (xs j) σ hσ hσx z hz'
  have hIdAll : ∀ j ≤ r, hasTraceIdentity ((addValuationIntegers v : Subring N) : Set N) (fun _ : N ≃ₐ[K] N => True)
      (S j) (∏ i ∈ Finset.range j, cs i) := by
    intro j
    induction j with
    | zero => intro _; simpa using hId0
    | succ j ih =>
      intro hj
      have hj' : j < r := hj
      rw [Finset.prod_range_succ]
      exact almostDualIdentityTower_holds K N (addValuationIntegers v) _ (S j) (S (j + 1)) _ _
        (fun σ _ hT z hz => hT z (hFmono j hj' hz)) (ih hj'.le) (hIdj j hj')
  have hlt : (r : ℝ) * ε' < ε := by
    rw [hε']
    have h1 : (0 : ℝ) < r + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  have hb : ∀ j ≤ r, v (∏ i ∈ Finset.range j, cs i) ≤ (((j : ℝ) * ε' : ℝ) : WithTop ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp [AddValuation.map_one]
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, AddValuation.map_mul]
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := (hcsv j hj).le
      calc _ ≤ (((j : ℝ) * ε' : ℝ) : WithTop ℝ) + ((ε' : ℝ) : WithTop ℝ) := add_le_add h1 h2
        _ = _ := by rw [← WithTop.coe_add]; congr 1; push_cast; ring
  obtain ⟨n, a, b, hab, hid⟩ := hIdAll r le_rfl
  refine ⟨∏ i ∈ Finset.range r, cs i, prod_mem (fun i hi => hcsC i (Finset.mem_range.mp hi)),
    lt_of_le_of_lt (hb r le_rfl) (WithTop.coe_lt_coe.mpr hlt), n, a, b, fun i => hab i,
    fun σ _ => ?_⟩
  rw [hid σ trivial]
  have hiff : S r σ ↔ σ = 1 := by
    constructor
    · intro h; ext z; exact h z (by rw [hFr]; trivial)
    · intro h z _; rw [h]; rfl
  by_cases h1 : σ = 1
  · rw [if_pos (hiff.mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]

theorem almostPurity_of_kummer_step (apply_eq_root_pow_mul : almostPurityKummerStep) : almostPurityLemma :=
  almostPurity_of_kummer_unramified_inertia apply_eq_root_pow_mul unramifiedGeneratorExists_thm galoisValueGroupEq_thm inertiaRadicalTowerExists_thm

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
