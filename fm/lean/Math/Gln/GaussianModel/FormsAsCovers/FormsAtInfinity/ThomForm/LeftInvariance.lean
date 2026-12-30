import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.SmoothedSource
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeftDerivations

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Capelli (weyl leftFormDerivation leftFunDerivation toForm Weights traceless Weyl)

variable {n : ℕ} {F : Forms n} {x : Point n} (e : Bool) (i j : Fin n)

def cartan : FormOperator n := (weyl e).p j * (weyl e).ι (.inl i) - (weyl e).β i * (weyl e).ισ j

theorem cartan_eq : cartan e i j = contractOp e (Sum.elim (fun a => if a = i then pC j else 0) fun k => -(βC i * gC j k)) :=
  FormOperator.ext fun W x _ => by
    rw [cartan, Capelli.weyl_β]
    simp [Weyl.ισ, Weyl.p, weyl, Capelli.coord, contractOp_apply, smul_sum, mul_smul, apply_ite (fun h : Coef n => h x),
      apply_ite (tw e), sub_eq_add_neg]

theorem left_sub : (weyl e).L i j - (weyl e).E i j = ac (del e) (cartan e i j) := by
  have a (a : Period n) : ac (del e) (cliff (contract (idx e a))) = wd e (constV (dir a)) := by
    simp only [ac, del, sum_mul, mul_sum, ← sum_add_distrib, mul_assoc, wd_cliff]
    simp only [← mul_assoc, ← add_mul, ← map_mul, ← map_add, ← ac.eq_1, ac_wedge_contract]
    simp [-Fintype.sum_sum_type]
  have p : dm e ((pC j).bar e) = cliff (wedge (idx e (.inl j))) := FormOperator.ext fun W x hx => by
    simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, wirtinger_pC_dir _ hx]; simp [dir, Pi.single_apply]
  have b : dm e ((βC i).bar e) = (weyl e).e i := FormOperator.ext fun W x hx => by
    simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, wirtinger_betaC_dir _ hx]; simp [dir, Pi.single_apply, Weyl.e, weyl]
  have g (k) : dm e ((gC j k).bar e) = 0 := FormOperator.ext fun W x hx => by
    have h (a) := wirtinger_of_affine_on_line (v := dir a) (u := 0) ((gC j k).smooth.diff hx) (by cases a <;> simp [dir]) false
    simp [dm_eq_sum, Coef.der_apply, wirtinger_bar, h]
  have u (k : Fin n) : Capelli.unit (.p k) = dir (.inl k) ∧ Capelli.unit (.α k) = dir (.inr k) := by
    constructor <;> ext <;> simp [Capelli.unit, dir, Pi.single_apply, eq_comm]
  have s : ac (del e) ((weyl e).ισ j) = (weyl e).dσ j := by
    have := ac_sum (fun _ : Unit => (del e : FormOperator n)) fun k => mul ((gC j k).bar e) * cliff (contract (idx e (.inr k)))
    simpa [ac_times, g, a, Weyl.ισ, Weyl.dσ, weyl, Capelli.coord, u] using this
  rw [cartan, Weyl.E, Capelli.weyl_β, ac_sub_right, ac_times, b, s, Weyl.L]
  rw [show ac (del e) ((weyl e).p j * (weyl e).ι (.inl i)) = (weyl e).fer (.inl j) (.inl i) + (weyl e).bos (.p j) (.p i) by
    simp [Weyl.p, Weyl.fer, Weyl.bos, weyl, Capelli.coord, ac_times, a, p, u]]
  abel

theorem cartan_ideal {b c} (h : F ∈ ideal n b c) : cartan e i j F ∈ ideal n b c := by
  rw [cartan_eq]
  refine keeps_ideal (fun B V q => ?_) h
  have m := q.mem
  obtain e' | e' | e' := q
  iterate 2 rw [← Module.End.mul_apply, ← (mul_contractOp _ _ _).eq]; exact m _
  rw [dyWedgeOperator, ac_apply ((ac_comm _ _).trans (ac_wedgeOp_contractOp _ _ _ _)), mul_congr (k := 0)]
  · simpa [dyWedgeOperator] using m _
  intro x hx
  have : ∑ k, (∑ a, (Matrix.of x.1)⁻¹ k a * x.2.1 a) * x.1 j k = x.2.1 j := by
    simp only [sum_mul]; rw [sum_comm]
    simp [mul_comm _ (x.1 j _), ← mul_assoc, ← sum_mul, sum_mul_inv hx]
  rw [Coef.bar_apply, Coef.zero_apply, map_eq_zero]
  simp [apply_ite (fun h : Coef n => h x), mul_assoc, mul_left_comm _ (βC i x), ← mul_sum, this]

theorem left_toForm (f : Weights n) : (weyl e).E i j (toForm f) = toForm (Capelli.leftDer e i j f) ∧
    (weyl e).L i j (toForm f) = toForm (Capelli.leftDer e i j f) := by
  have t : (weyl e).T i j (toForm f) = toForm (Capelli.leftDer e i j f) := Forms.ext fun x hx => by
    rw [Capelli.weyl_T, wd_apply hx, Capelli.wirtinger_toForm _ _ hx, Capelli.toForm_apply _ hx, Capelli.leftDer_apply hx.2]
    congr 2; ext a l; by_cases h : i = a <;> simp [frameAt, Capelli.unit, Capelli.leftField, h, eq_comm (a := a)]
  have d {c} (h : (Capelli.unit c).1 = 0) : (weyl e).d c (toForm f) = 0 := Forms.ext fun x hx => by
    simp [weyl, wd_apply hx, Capelli.wirtinger_toForm _ _ hx, h]
  have c (a) : (weyl e).ι a (toForm f) = 0 := Forms.ext fun x hx => by simp [weyl, hx]
  have p (k : Fin n) := d (c := .p k) (by ext; simp [Capelli.unit])
  have a (k : Fin n) := d (c := .α k) (by ext; simp [Capelli.unit])
  simp [Weyl.E, Weyl.L, Weyl.dσ, Weyl.ισ, Weyl.bos, Weyl.fer, t, c, p, a]

theorem traceless_toForm {L : Fin n → Fin n → FormOperator n} (h : ∀ i j f, L i j (toForm f) = toForm (Capelli.leftDer e i j f)) (f) :
    traceless L i j (toForm f) = toForm (leftFunDerivation e i j f) := by
  simp only [leftFunDerivation, Capelli.traceless_apply]; split_ifs <;> simp [h]

theorem leftD_toForm (f) : leftFormDerivation e i j (toForm f) = toForm (leftFunDerivation e i j f) := traceless_toForm e i j (fun i j f => (left_toForm e i j f).2) f

theorem isFlat_toForm (f : Weights n) : IsFlat (toForm f) where
  dil t := Forms.ext fun x hx => by ext s; by_cases h : s = ∅ <;> simp [dil_apply, stretch_apply, hx, exteriorUnit, h]
  del e := Forms.ext fun x hx => by simp [del_eq, differential_apply₂ _ _ _ hx, Capelli.wirtinger_toForm _ _ hx, dir]

theorem E_thomAt (k f) : traceless (weyl e).E i j (thomAt k (toForm f)) = thomAt k (toForm (leftFunDerivation e i j f)) := by
  have m (h : Coef n) (z : ∀ t x, h (zoom t x) = h x) : Commute (thomAt k) (mul h) :=
    .mul_left (LinearMap.ext (dil_level (mul_homog (k := 0) (by simp [z])) (by simp)))
      (thom_mem (S := .centralizer ℂ {mul h}) (fun b => by rintro _ rfl; simpa using (IsForm.coef h).swap b) _ rfl).symm
  have : Commute (thomAt k) (traceless (weyl e).E i j) := by
    have g := (weyl (n := n) e).g_aeval .X j
    simp only [Polynomial.aeval_X] at g
    rw [← (weyl e).γ_g (traceless (weyl e).E · j) i]
    simp only [g]
    exact .sum_right _ _ _ fun a _ => .mul_right (m _ (by simp)) (.sum_right _ _ _ fun l _ => .mul_right (m _ (by simp [Capelli.coord]))
      (by simpa only [Polynomial.aeval_X] using Capelli.special_aeval e (thomAt_good (n := n) k).1.1 .X l a))
  rw [← traceless_toForm e i j fun i j f => (left_toForm e i j f).1]
  exact (LinearMap.congr_fun this _).symm

theorem leftD_mem_level : leftFormDerivation e i j ∈ level n := by
  have b {c d} (p : ∀ t x, Capelli.coord (n := n) c (zoom t x) = Capelli.coord c x) (q : (Capelli.unit d).2.2 = 0) : (weyl e).bos c d ∈ level n :=
    homog_mul (l := 0) (mul_homog (k := 0) (by simp [p])) (wd_homog (k := 0) e fun t _ x => by ext <;> simp [q])
  exact Capelli.traceless_mem (fun i j => add_mem (add_mem (sum_mem fun _ _ => b (by simp [Capelli.coord]) (by ext; simp [Capelli.unit]))
    (b (by simp [Capelli.coord]) (by ext; simp [Capelli.unit]))) (homog_mul (l := 0) (wedge_homog _) (contract_homog _) (by simp))) i j

variable [NeZero n]

theorem cartan_strong (f : Weights n) :
    (fun M => P 1 (del e (flatten (cartan e i j (flatten (thomAt M (toForm f))))))) ∈ strong n (fun _ => 1) scale := by
  have w := Capelli.within_ops (n := n) e
  obtain ⟨b, C, s⟩ := maps_apply (Keeps.maps (keeps_level (B := cartan e i j) scale_mem
    (sub_mem (mul_mem (w.p j) (w.ι i)) (mul_mem (w.β i) (w.ισ j))) (cartan_eq e i j ▸ contractOp_homog (k := 0) e fun a t _ x => by
      cases a <;> simp [mul_assoc]; split_ifs <;> rfl)) thomAt_maps) (toForm f)
  have m (_ : ℕ) : (1 : ℝ) ∈ Set.Ioc 0 1 := by simp
  have := flatten_weak b (C := C) (fun i x hx y l => value_zero (s i x hx (by simpa [y]))) m scale_mem 1 (.inr fun M x s z => by
    have c : cartan e i j ∈ double.scales n 2⁻¹ := fun l W w x hx => by
      have r : rescale double.c double.d x = x := by simp [rescale, double]
      have k (a : Idx n) : double.factor a = 2 := by rcases a with (a | a) | a | a <;> simp [Scaling.factor, Scaling.on, double]
      have h (a) : scaleF double.factor (contract a (W x)) = (2⁻¹ * l) • contract a (W x) := by
        rw [mul_smul, ← map_smul (contract a) l, ← w x hx, r, contract_scaleF, k, inv_smul_smul₀ two_ne_zero]
      simp only [cartan_eq, r, contractOp_apply, map_sum, map_smul, h, smul_sum, smul_comm (2⁻¹ * l)]
    have v : IsDegree 0 (toForm f) := fun x s h => by
      by_cases hx : x ∈ dom n <;> simp_all [exteriorUnit, Forms.apply_of_notMem]
    have hx : x ∈ dom n := by_contra fun h => z (by simp [Forms.apply_of_notMem _ h])
    have := congrFun (discardDyTerms_good.2.1 _ _ _ (c _ _ (flatten_good.2.1 _ _ _ ((thomAt_good M).2.1 _ _ _ (isDegree_iff.1 v)))) x hx) s
    rw [show rescale double.c double.d x = x by simp [rescale, double], scaleF_apply, prod_congr rfl (g := fun _ => 2)
      (by rintro ((a | a) | a | a) _ <;> simp [Scaling.factor, Scaling.on, double])] at this
    replace this := mul_right_cancel₀ z this
    refine (Nat.pow_right_injective le_rfl (Nat.cast_injective (R := ℂ) ?_)).le
    rw [prod_const] at this
    push_cast; rw [pow_succ, this]; simp only [char, double, zpow_natCast]; simp; ring)
  simpa using P_mapsWeakToStrong (R := fun _ => 1) m m one_ne_zero (by simp) ((level_keeps m (ops_le (del_mem e)) (del_level e)).2 _ this)

theorem left_limit (f : Weights n) (hx : x ∈ dom n) (y : yAt x = 0) : Tendsto (fun M =>
    value x (P 1 (leftFormDerivation e i j (thomAt (M + 1) (toForm f)) - thomAt (M + 1) (toForm (leftFunDerivation e i j f))))) atTop (𝓝 0) := by
  have h (i j) : Tendsto (fun M => value x (P 1 (((weyl e).L i j - (weyl e).E i j) (thomAt (M + 1) (toForm f))))) atTop (𝓝 0) :=
    (tendsto_value (cartan_strong e i j f) hx).congr fun M => onGraph_value y (onGraph_op (made_ideal (P_made 1)) (by
      simp only [left_sub, ac, LinearMap.add_apply, Module.End.mul_apply, (isFlat_toForm f).del_thomAt, map_zero, add_zero]
      exact onGraph_op (del_ideal e) ((onGraph_flatten hx.2 _).trans (onGraph_op (cartan_ideal e i j) (onGraph_flatten hx.2 _)))))
  have := (h i j).sub ((tendsto_finsetSum univ fun k _ => h k k).const_smul (if i = j then (n : ℂ)⁻¹ else 0))
  simp only [sum_const_zero, smul_zero, sub_zero] at this
  refine this.congr fun M => ?_
  simp only [← E_thomAt, leftFormDerivation, Capelli.traceless_apply]
  split_ifs <;> simp [smul_sub]; abel

end FormsAsCovers.Infinity.Thom
