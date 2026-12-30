import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.CurveTowers.T.B
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D]
theorem cuspImage_a (pp : CuspidalExtension.IsProPGroup₃ p P) (H : OpenSubgroup P) (q : H.toSubgroup →* D) (c : Continuous q) (s : Function.Surjective q) {n g} {y : Fin (n + 2) → D} (h : A.IsFreeProPOn₂ p y) (le : g ≤ n + 2) (z : Fin g → H.toSubgroup)
    (χ : Fin g → H.toSubgroup →* Multiplicative (ZMod p)) (hχ : ∀ i, Continuous (χ i) ∧ q.ker ≤ (χ i).ker ∧ ∀ j, χ i (z j) = 1 ↔ j ≠ i) : ∃ (N : Subgroup P) (H' : OpenSubgroup P), IsClosed (N : Set P) ∧ (∀ d, q d = 1 → d.1 ∈ N) ∧ (∀ i, (z i).1 ∈ N) ∧
      N ≤ H' ∧ H' ≤ H ∧ CurveTowers.T.K.EveryKillingClassIsNorm p N H ∧ (∀ e : H.toSubgroup →* Multiplicative ℤ_[p], Continuous e → q.ker ≤ e.ker → (∀ i, e (z i) = 1) → ∀ d, d.1 ∈ N → e d = 1) ∧
      ∀ I : Subgroup P, (∀ u, ∃ d ∈ I, u * d⁻¹ ∈ H') → ∀ U : OpenSubgroup P, N ≤ U → ∀ u, ∃ d ∈ I, u * d⁻¹ ∈ U := by
  have := profinite_of_isOpen_subgroup_torsion _ H.isOpen
  choose χ' c' e' using fun i => exists_continuous_lift_of_ker_le q c s (χ i) (hχ i).1 (hχ i).2.1
  obtain ⟨y, h, hy⟩ : ∃ y, A.IsFreeProPOn₂ p y ∧ ∀ i ∈ Finset.univ, y (Fin.castLE le i) = q (z i) := by
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => exact ⟨y, h, by simp⟩
    | insert i T n o =>
      obtain ⟨y, h, o⟩ := o
      obtain ⟨w, a, b, d⟩ := exists_isFreeProPOn_exchange h (χ' i) (c' i) (Fin.castLE le '' T) (by rintro _ ⟨j, m, rfl⟩; rw [o j m, e', (hχ i).2.2]; exact fun k => n (k ▸ m)) (q (z i)) (by simp [e', (hχ i).2.2]) (Fin.castLE le i)
        fun ⟨j, m, k⟩ => n (Fin.castLE_injective le k ▸ m)
      exact ⟨w, a, (Finset.forall_mem_insert _ _ _).2 ⟨b, fun j m => (d _ ⟨j, m, rfl⟩).trans (o j m)⟩⟩
  let m : Fin (n + 2) → ℕ := fun j => if j ∈ Set.range (Fin.castLE le) then 1 else 0
  obtain ⟨M, hM⟩ : ∃ M, M = (Subgroup.normalClosure (Set.range fun i => y i ^ m i)).topologicalClosure := ⟨_, rfl⟩
  have nM : M.Normal := hM ▸ Subgroup.is_normal_topologicalClosure _
  have cM : IsClosed (M : Set D) := hM ▸ Subgroup.isClosed_topologicalClosure _
  have zM : ∀ i, q (z i) ∈ M := fun i => hM ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨Fin.castLE le i, by simp [m, hy]⟩)
  have kl : ∀ {B : Type} [Group B] [TopologicalSpace B] [T1Space B] (e : D →* B), Continuous e → (∀ i, e (q (z i)) = 1) → M ≤ e.ker := fun e a b => hM ▸ Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun j => by
    by_cases o : j ∈ Set.range (Fin.castLE le)
    · obtain ⟨j, rfl⟩ := o
      simp [hy, b]
    · simp only [m, if_neg o, pow_zero]; exact one_mem _)) (isClosed_singleton.preimage a)
  have mm : ∀ (B : Subgroup H.toSubgroup) d, d.1 ∈ B.map H.toSubgroup.subtype ↔ d ∈ B := fun B d => Subgroup.mem_map_iff_mem Subtype.val_injective
  let X := {l : D →* Multiplicative (ZMod p) // Continuous l ∧ M ≤ l.ker}
  have : Finite X := .of_injective (fun l => l.1 ∘ y) fun l l' o => Subtype.ext ((h.2 _ (.of_card (n := 1) (by simp)) _).unique ⟨(IsLocallyConstant.iff_continuous _).2 l.2.1, o⟩ ⟨(IsLocallyConstant.iff_continuous _).2 l'.2.1, rfl⟩)
  refine ⟨(M.comap q).map H.toSubgroup.subtype, ⟨((⨅ l : X, l.1.ker).comap q).map H.toSubgroup.subtype, H.isOpen.isOpenMap_subtype_val _ (IsOpen.preimage c (show IsOpen ((⨅ l : X, l.1.ker : Subgroup D) : Set D) by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun l => (isOpen_discrete {1}).preimage l.2.1))⟩, H.isClosed.isClosedMap_subtype_val _ (cM.preimage c), fun d o => (mm _ d).2 (Subgroup.ker_le_comap _ _ o), fun i => (mm _ _).2 (zM i),
    Subgroup.map_mono (Subgroup.comap_mono (le_iInf fun l => l.2.2)), Subgroup.map_subtype_le _, hM ▸ norm_surjective_mod_basis_part_of_free_quotient q c s H.isOpen h m, fun e a b k d o => ?_, fun I o U l u => ?_⟩
  · obtain ⟨e', a, b⟩ := exists_continuous_lift_of_ker_le q c s e a b
    exact (b d).symm.trans (kl e' a (fun i => (b _).trans (k i)) ((mm _ d).1 o))
  let C := (U.toSubgroup.subgroupOf H.toSubgroup).normalCore
  have oU : IsOpen (U.toSubgroup.subgroupOf H.toSubgroup : Set H.toSubgroup) := U.isOpen.preimage continuous_subtype_val
  have : (U.toSubgroup.subgroupOf H.toSubgroup).FiniteIndex := have := Subgroup.quotient_finite_of_isOpen _ oU; Subgroup.finiteIndex_of_finite_quotient
  have mC : M.comap q ≤ C := Subgroup.normal_le_normalCore.2 fun d o => l ((mm _ d).2 o)
  have tp : C ⊔ I.subgroupOf H.toSubgroup = ⊤ := by_contra fun n => by
    obtain ⟨l, a, b, k⟩ := exists_character_zmod_trivial_on_proper_closed surfaceGroupBasicProperties_holds (p := p) (fun V => (pp ⟨V.toSubgroup.map H.toSubgroup.subtype, H.isOpen.isOpenMap_subtype_val _ V.isOpen⟩).elim fun _ o =>
      ((Nat.dvd_prime_pow hp.out).1 ⟨_, o.symm.trans (Subgroup.index_map_subtype V.toSubgroup)⟩).imp fun _ => And.right) _ (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left
      (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ oU))))) n
    obtain ⟨l', a, e⟩ := exists_continuous_lift_of_ker_le q c s l a.continuous fun x o => b x (Subgroup.mem_sup_left (mC (Subgroup.ker_le_comap _ _ o)))
    refine k (MonoidHom.ext fun x => ?_)
    obtain ⟨d, i, w, o, f⟩ := o x
    rw [← mul_inv_cancel_left w x, map_mul, b (w⁻¹ * x) (Subgroup.mem_sup_right (show w.1⁻¹ * x.1 ∈ I by rw [show w.1 = _ from f]; simpa using i)), ← e]
    simpa using Subgroup.mem_iInf.1 o ⟨l', a, kl l' a fun i => (e _).trans (b _ (Subgroup.mem_sup_left (mC (zM i))))⟩
  obtain ⟨d, i, w, -, f⟩ := o u
  obtain ⟨a, a1, b, b1, rfl⟩ := (Subgroup.normal_mul C _).le (tp.ge (Subgroup.mem_top w))
  exact ⟨b * d, mul_mem b1 i, by rw [mul_inv_rev, ← mul_assoc, ← show a.1 * b.1 = _ from f, mul_inv_cancel_right]; exact (U.toSubgroup.subgroupOf H.toSubgroup).normalCore_le a1⟩
theorem exists_two_elements_forall_mul_pow_ne_one (pp : CuspidalExtension.IsProPGroup₃ p P) (τ : P →* Multiplicative ℤ_[p]) (c : Continuous τ) (s : Function.Surjective τ) (t : P →* Multiplicative (ZMod p)) (ht : ∀ y, (t y).toAdd = PadicInt.toZMod (τ y).toAdd) (l : Fin 2 → P →* Multiplicative (ZMod p))
    (cl : ∀ k, Continuous (l k)) (li : ∀ a b : ZMod p, (∀ x, a * (l 0 x).toAdd + b * (l 1 x).toAdd = 0) → a = 0 ∧ b = 0) (I : Subgroup P) (k : IsClosed (I : Set P)) (o : ∀ u, ∃ d ∈ I, t d = t u ∧ ∀ k, l k d = l k u) :
    ∃ x ∈ I, ∃ b ∈ I, t x ≠ 1 ∧ τ b = 1 ∧ (∃ k, l k b ≠ 1) ∧ ∀ i : ℕ, ∃ k, l k (x * b ^ i) ≠ 1 := by
  obtain ⟨u, hu⟩ := s (ofAdd 1)
  have tu : (t u).toAdd = 1 := by simp [ht, hu]
  obtain ⟨v, v1, v2⟩ : ∃ v, t v = 1 ∧ ∃ k, l k v ≠ 1 := by
    by_contra! n
    have e : ∀ k x, (l k x).toAdd = (t x).toAdd * (l k u).toAdd := fun k x => by simpa [add_neg_eq_zero] using congrArg toAdd (n (x * (u ^ (t x).toAdd.val)⁻¹) (toAdd.injective (by simp [tu])) k)
    exact one_ne_zero (li 1 0 fun x => by rw [e 0, neg_eq_zero.1 (li (l 1 u).toAdd (-(l 0 u).toAdd) fun x => by rw [e 0 x, e 1 x]; ring).2]; ring).1
  let f := fun x => (l 1 v).toAdd * (l 0 x).toAdd + -(l 0 v).toAdd * (l 1 x).toAdd
  obtain ⟨w, w1, w2⟩ : ∃ w, t w ≠ 1 ∧ f w ≠ 0 := by
    by_contra! n
    have u1 : t u ≠ 1 := fun o => by simp [o] at tu
    have := li _ _ fun x => show f x = 0 from (em (t x = 1)).elim (fun o => by have a := n (x * u) (by simpa [o] using u1); have b := n u u1; simp only [f, map_mul, toAdd_mul] at a b ⊢; linear_combination a - b) (n x)
    exact v2.elim (Fin.forall_fin_two.2 ⟨fun o => o (neg_eq_zero.1 this.2), fun o => o this.1⟩)
  obtain ⟨x, x1, x2, x3⟩ := o w
  obtain ⟨b, b1, b2, b3⟩ := o v
  obtain ⟨X, rfl⟩ := ((padicPowersInProPGroups_holds p).2.2 P pp x).exists
  have kr : ∀ y, t y = 1 ↔ (p : ℤ_[p]) ∣ (τ y).toAdd := fun y => by rw [← toAdd_eq_zero, ht, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  obtain ⟨a, ha⟩ := (kr b).1 (b2.trans v1)
  obtain ⟨e, he⟩ := (PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).eq_of_not_lt fun n => w1 (x2 ▸ (kr _).2 ((PadicInt.norm_lt_one_iff_dvd _).1 n)))).exists_right_inv
  have lb : ∀ k, l k (b * X (ofAdd (-(e * a))) ^ p) = l k v := fun k => by rw [map_mul, map_pow, b3, show l k _ ^ p = 1 by simpa using pow_card_eq_one' (G := Multiplicative (ZMod p)), mul_one]
  refine ⟨_, x1, b * X (ofAdd (-(e * a))) ^ p, mul_mem b1 (pow_mem (padicHom_mem_of_isClosed_of_one_mem X I k x1 _) _), x2 ▸ w1, toAdd.injective ?_, by simpa only [lb] using v2, fun i => by_contra fun n => w2 ?_⟩
  · have := DFunLike.congr_fun (continuous_hom_padicInt_ext_one (τ.comp X.toMonoidHom) (padicScalingHom (τ (X (ofAdd 1))).toAdd).toMonoidHom (c.comp X.continuous) (padicScalingHom _).continuous (congrArg ofAdd (mul_one (τ (X (ofAdd 1))).toAdd).symm)) (ofAdd (-(e * a)))
    rw [map_mul, map_pow, toAdd_mul, toAdd_pow, ha, show (τ (X _)).toAdd = _ * -(e * a) from congrArg toAdd this, nsmul_eq_mul, toAdd_one]
    linear_combination (-p * a) * he
  have := fun k => congrArg toAdd (not_not.1 (not_exists.1 n k))
  simp only [map_mul _ (X (ofAdd 1)), map_pow _ _ i, lb, x3, toAdd_mul, toAdd_pow, nsmul_eq_mul, toAdd_one] at this
  simp only [f]
  linear_combination (l 1 v).toAdd * this 0 - (l 0 v).toAdd * this 1
section
variable {K : Subgroup P} {x b : P} (co : ∀ H : Subgroup P, IsOpen (H : Set P) → K ≤ H → ∀ α, ∃ F : P → P ⧸ H → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F b = α ∧ F x = 1 ∧ ∀ k ∈ K, F k = 1)
include co
theorem exists_isFreeProPOn_conj_pow_pair {H : Subgroup P} (oH : IsOpen (H : Set P)) (kH : K ≤ H) (q : H →* D) (c : Continuous q) (s : Function.Surjective q) (kq : ∀ d, q d = 1 → d.1 ∈ K) {n} {y : Fin (n + 2) → D} (h : A.IsFreeProPOn₂ p y) (o : ∀ i : ℕ, x * b ^ i ∉ H) :
    ∃ (z : Fin (n + 2) → D) (d e : H) (i j : ℕ), A.IsFreeProPOn₂ p z ∧ q d = z 0 ∧ q e = z 1 ∧ d = x * b ^ i * x⁻¹ ∧ e = b ^ j := by
  have := H.quotient_finite_of_isOpen oH
  have := profinite_of_isOpen_subgroup_torsion H oH
  let _ : DecidableEq (P ⧸ H) := fun a b => Classical.propDecidable (a = b)
  have hx : ∀ g : P, g • ((1 : P) : P ⧸ H) = (1 : P) ↔ g ∈ H := fun g => QuotientGroup.eq.trans (by simp)
  have ch : ∀ w : P ⧸ H, ∃ (F : P → P ⧸ H → Multiplicative ℤ_[p]) (χ : D →* Multiplicative (ZMod p)), M2c F ∧ F b = Pi.mulSingle w (ofAdd 1) ∧ Continuous χ ∧ ∀ d, (χ (q d)).toAdd = PadicInt.toZMod (F d (1 : P)).toAdd := fun w => by
    obtain ⟨F, f, a, e, -, k⟩ := co H oH kH (Pi.mulSingle w (ofAdd 1))
    obtain ⟨E, a, g⟩ := exists_continuous_lift_of_ker_le q c s (.mk' (fun d => F d (1 : P)) fun u v => by rw [Subgroup.coe_mul, f, (hx _).2 (inv_mem u.2)]) ((continuous_apply _).comp (a.comp continuous_subtype_val)) fun d o => congrFun (k _ (kq d o)) _
    obtain ⟨χ, a, r⟩ := exists_locallyConstant_character_toZMod E a
    exact ⟨F, χ, f, e, a.continuous, fun d => by rw [r, g]; rfl⟩
  obtain ⟨i, i1, i2⟩ := cocycle_pow_apply_of_mulSingle b (x⁻¹ • ((1 : P) : P ⧸ H)) (ofAdd (1 : ℤ_[p]))
  obtain ⟨j, j1, j2⟩ := cocycle_pow_apply_of_mulSingle b ((1 : P) : P ⧸ H) (ofAdd (1 : ℤ_[p]))
  obtain ⟨F, χ, f, f1, f2, f3⟩ := ch (x⁻¹ • ((1 : P) : P ⧸ H))
  obtain ⟨G, ψ, g, g1, g2, g3⟩ := ch (1 : P)
  let d : H := ⟨x * b ^ i * x⁻¹, (hx _).1 (by rw [mul_smul, mul_smul, i1, smul_inv_smul])⟩
  have cj : ∀ F : P → P ⧸ H → Multiplicative ℤ_[p], M2c F → F d (1 : P) = F (b ^ i) (x⁻¹ • ((1 : P) : P ⧸ H)) := fun F f => by rw [← cocycle_conj_eq_smul f (inv_smul_eq_iff.2 i1.symm), inv_inv]
  obtain ⟨z, z1, z2, -⟩ := exists_isFreeProPOn_exchange h χ f2 ∅ nofun (q d) (fun o => by simpa only [o, cj F f, (i2 F _ f f1).1 rfl, toAdd_one, toAdd_ofAdd, map_one, zero_ne_one] using f3 d) 0 nofun
  obtain ⟨w, w1, w2, w3⟩ := exists_isFreeProPOn_exchange z1 ψ g2 {0} (by
    rintro _ rfl
    exact toAdd.injective (by rw [z2, g3, cj G g, (i2 G _ g g1).2 fun n e => o n ((hx _).1 (by rw [mul_smul, e, smul_inv_smul]))]; simp)) (q ⟨_, (hx _).1 j1⟩)
    (fun o => by simpa only [o, (j2 G _ g g1).1 rfl, toAdd_one, toAdd_ofAdd, map_one, zero_ne_one] using g3 ⟨_, (hx _).1 j1⟩) 1 (by simp)
  exact ⟨w, d, _, i, j, w1, ((w3 0 rfl).trans z2).symm, w2.symm, rfl, rfl⟩
theorem exists_cocycle_separating_cosets {H : Subgroup P} (oH : IsOpen (H : Set P)) (kH : K ≤ H) {B : Type} [Group B] (t : P →* B) (ht : H ≤ t.ker) (tx : t x ≠ 1) (J : Subgroup P) (jt : J ≤ t.ker) (m : b ∈ J) (m' : x * b * x⁻¹ ∈ J) {γ} (g : γ ∈ J) (n : γ ∉ H) :
    ∃ F : P → P ⧸ H → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ (∀ k ∈ K, F k = 1) ∧ ∃ a ∈ J, a ∈ H.normalCore ∧ F a (γ⁻¹ • ((1 : P) : P ⧸ H)) ≠ F a (1 : P) := by
  by_contra! no
  have : H.FiniteIndex := have := H.quotient_finite_of_isOpen oH; Subgroup.finiteIndex_of_finite_quotient
  let β : P ⧸ H → B := Quotient.lift t fun u v o => by simpa [inv_mul_eq_one] using ht (QuotientGroup.leftRel_apply.1 o)
  have be : ∀ g z, β (g • z) = t g * β z := fun g => QuotientGroup.mk_surjective.forall.2 (t.map_mul g)
  have bj : ∀ g ∈ J, ∀ z, β (g⁻¹ • z) = β z := fun g o z => by rw [be, show t g⁻¹ = 1 from jt (inv_mem o), one_mul]
  let e := Pi.evalMonoidHom fun _ : P ⧸ H => Multiplicative ℤ_[p]
  have := functional_eq_one_of_trivial_on_cocycles (X := P ⧸ H) (H.normalCore.subgroupOf J) (fun c o => Equiv.congr_fun (H.normalCore_eq_ker.le o)) ⟨b, m⟩ ⟨_, m'⟩
    {G | ∃ F : B → P → P ⧸ H → Multiplicative ℤ_[p], (∀ i, M2c (F i) ∧ Continuous (F i) ∧ ∀ k ∈ K, F i k = 1) ∧ G = fun j z => F (β z) j.1 z} (by
      rintro _ ⟨F, f, rfl⟩ g k z
      exact ((f _).1 g k z).trans (congrArg (fun i => _ * F i k (g.1⁻¹ • z)) (bj _ g.2 z).symm)) (fun α α' => by
      choose F f c v w k using fun i => co H oH kH fun z => if β z = i then α z else α' (x • z)
      refine ⟨_, ⟨F, fun i => ⟨f i, c i, k i⟩, rfl⟩, funext fun z => by simp [v], funext fun z => ?_⟩
      have : ∀ y, F (β z) x⁻¹ y = 1 := fun y => by simpa [w] using m2_ci (f (β z)) x y
      simp [f (β z) (x * b), f (β z) x, w, v, this, be, tx]) (e (γ⁻¹ • ((1 : P) : P ⧸ H)) / e (1 : P)) (by
      rintro _ ⟨F, f, rfl⟩ d o
      exact div_eq_one.2 ((congrArg (fun i => F i d.1 _) (bj γ g _)).trans (no _ (f _).1 (f _).2.1 (f _).2.2 d d.2 o))) (Pi.mulSingle (1 : P) (ofAdd 1))
  have n1 : γ⁻¹ • ((1 : P) : P ⧸ H) ≠ (1 : P) := fun o => n (by simpa using QuotientGroup.eq.1 o)
  rw [MonoidHom.div_apply, Pi.evalMonoidHom_apply, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_of_ne n1] at this
  simp at this
end
end ProPGrothendieck.CurveTowers.W
