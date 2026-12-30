import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnramifiedFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffNearIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ZetaIntegralOneSide

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem psi_zero (hp : St_psi) : psi (0 : Ad k) = 1 := by
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

theorem psi_sum (hp : St_psi) (a : Ad k) {ι : Type} (s : Finset ι) (f : ι → Ad k) (h : ∀ i ∈ s, psi (a * f i) = 1) : psi (a * ∑ i ∈ s, f i) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [psi_zero hp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, mul_add, (hp k).1, h i (Finset.mem_insert_self _ _), ih fun j hj => h j (Finset.mem_insert_of_mem hj), one_mul]

theorem addChar_mul_eq_one_of_small (hb : St_bas) (hp : St_psi) (c : k) (S' : Finset (Pl k)) (M₀ : (Ad k)ˣ)
    (hψ : ∀ u ∈ S', ∀ x : u.adicCompletion k, ‖x‖ ≤ ‖pv u M₀.val‖ → psi (algebraMap k _ c * ev u x) = 1)
    (x : Ad k) (h1 : pinf x = 0) (h2 : ∀ v ∉ S', pv v x = 0) (h3 : ∀ u ∈ S', ‖pv u x‖ ≤ ‖pv u M₀.val‖) : psi (algebraMap k _ c * x) = 1 := by
  have e : x = ∑ u ∈ S', ev u (pv u x) := by
    refine (hb k).ext _ _ ?_ fun w => ?_
    · rw [h1, map_sum]; exact (Finset.sum_eq_zero fun u _ => ((hb k).ev u _).1).symm
    · rw [map_sum]
      by_cases hw : w ∈ S'
      · rw [Finset.sum_eq_single w (fun u _ hu => ((hb k).ev u _).2.2 w hu.symm) (fun h => absurd hw h), ((hb k).ev w _).2.1]
      · rw [h2 w hw]; exact (Finset.sum_eq_zero fun u hu => ((hb k).ev u _).2.2 w (fun e => hw (e ▸ hu))).symm
  rw [e]
  exact psi_sum hp _ _ _ fun u hu => hψ u hu _ (h3 u hu)

theorem near_inf {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem near_mk {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h1 : glInfiniteComponent y = 1) (h2 : IsTrivialOff S y)
    (h3 : ∀ v, gv v y ∈ KO v n ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖) : Near S 0 M y :=
  ⟨by rw [h1]; simp, h2, h3⟩

theorem psi_ent (hb : St_bas) (hp : St_psi) (c : k) (S' : Finset (Pl k)) (M₀ : (Ad k)ˣ)
    (hψ : ∀ u ∈ S', ∀ x : u.adicCompletion k, ‖x‖ ≤ ‖pv u M₀.val‖ → psi (algebraMap k _ c * ev u x) = 1)
    (y : G k n) (hy : Near (S' : Set (Pl k)) 0 M₀ y) (a b : Fin n) (hab : a ≠ b) : psi (algebraMap k _ c * y.val a b) = 1 := by
  refine addChar_mul_eq_one_of_small hb hp c S' M₀ hψ _ ?_ (fun v hv => ?_) fun u _ => ?_
  · show (glInfiniteComponent y).val a b = 0
    rw [near_inf hy]; simp [hab]
  · show (gv v y).val a b = 0
    rw [hy.2.1 v (fun h => hv (Finset.mem_coe.1 h))]; simp [hab]
  · have := (hy.2.2 u).2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
    exact this

theorem psi_sup (hb : St_bas) (hp : St_psi) (c : k) (S' : Finset (Pl k)) (M₀ : (Ad k)ˣ)
    (hψ : ∀ u ∈ S', ∀ x : u.adicCompletion k, ‖x‖ ≤ ‖pv u M₀.val‖ → psi (algebraMap k _ c * ev u x) = 1)
    (y : G k n) (hy : Near (S' : Set (Pl k)) 0 M₀ y) : psi (algebraMap k _ c * sup 0 y) = 1 := by
  unfold sup
  refine psi_sum hp _ _ _ fun a _ => psi_sum hp _ _ _ fun b _ => ?_
  split_ifs with h
  · exact psi_ent hb hp c S' M₀ hψ y hy a b fun e => by rw [e] at h; omega
  · rw [mul_zero, psi_zero hp]

theorem one_cs {R : Type} [CommRing R] (i j : Fin m) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) R) i j := by
  simp [Matrix.one_apply]

theorem near_down (hc : St_cmp) {S : Set (Pl k)} {M : (Ad k)ˣ} (η : G k (m + 1)) (η' : G k m)
    (he : ∀ i j : Fin m, η'.val i j = η.val i.castSucc j.castSucc ∧ η'.inv i j = η.inv i.castSucc j.castSucc) (h : Near S 0 M η) : Near S 0 M η' := by
  refine near_mk (Units.ext (Matrix.ext fun i j => ?_)) (fun v hv => Units.ext (Matrix.ext fun i j => ?_)) fun v => ⟨?_, fun i j => ?_⟩
  · show pinf (η'.val i j) = _
    rw [(he i j).1]
    show (glInfiniteComponent η).val i.castSucc j.castSucc = _
    rw [near_inf h]; exact one_cs i j
  · show pv v (η'.val i j) = _
    rw [(he i j).1]
    show (gv v η).val i.castSucc j.castSucc = _
    rw [h.2.1 v hv]; exact one_cs i j
  · rw [(hc k m).ko]
    intro i j
    have := ((hc k (m + 1)).ko v _).1 (h.2.2 v).1 i.castSucc j.castSucc
    constructor
    · show ‖pv v (η'.val i j)‖ ≤ 1
      rw [(he i j).1]; exact this.1
    · show ‖pv v (η'.inv i j)‖ ≤ 1
      rw [(he i j).2]; exact this.2
  · have := (h.2.2 v).2 i.castSucc j.castSucc
    rw [Matrix.sub_apply, one_cs] at this
    rw [Matrix.sub_apply]
    show ‖pv v (η'.val i j) - _‖ ≤ _
    rw [(he i j).1]; exact this

theorem archComponent_upperBlock (hm : St_mat) (h : G k m) : glInfiniteComponent (up m.le_succ h) = up m.le_succ (glInfiniteComponent h) :=
  ((hm (Ad k) (m + 1)).map _ pinf).2.1 m m.le_succ h

theorem near_up (hm : St_mat) {S : Set (Pl k)} {M : (Ad k)ˣ} (h : G k m) (hh : Near S 0 M h) : Near S 0 M (up m.le_succ h) := by
  refine near_mk (by rw [archComponent_upperBlock hm, near_inf hh, map_one]) (fun v hv => by rw [localComponent_upperBlock_eq hm, hh.2.1 v hv, map_one]) fun v => ?_
  rw [localComponent_upperBlock_eq hm]
  exact ⟨GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v _ (hh.2.2 v).1, up_near hm _ _ (hh.2.2 v).2 (norm_nonneg _)⟩

theorem near_on {S' : Finset (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h : Near (S' : Set (Pl k)) 0 M y) : IsTrivialOffPlaces S' y := ⟨near_inf h, h.2.1⟩

theorem near_le {S : Set (Pl k)} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y) (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S 0 M' y :=
  ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => ((h.2.2 v).2 a b).trans (hM v)⟩⟩

end GeneralLinearForms.Proofs₂.CutoffNearIdentity
