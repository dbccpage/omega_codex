import Gln.GaussianModel.AllRanks.GeneratingSeries.TotalFlux
import Gln.GaussianModel.AllRanks.GeneratingSeries.AtomAction

noncomputable section

namespace Grand.Series
open Limit Tube Label Finset 𝔸 Column
open RamanujanBound.Cusp (GA global compArch)
open Grand.Cusp (detNorm)
open Test (turn)
open Zeta (theta)
open _root_.Grand.Zero (pullTest value chartTest)

variable {n k M M' : ℕ} [HasField n] {P : Type} [Setting n P] {c : Class P}

def logDet (γ : GA k (Fld n)) : ℂ := Real.log (detNorm γ) / fdeg n

@[simp] theorem logDet_one : logDet (1 : GA k (Fld n)) = 0 := by simp [logDet]
@[simp] theorem logDet_global (δ : GL (Fin k) (Fld n)) : logDet (global δ) = 0 := by simp [logDet]

theorem logDet_mul (γ δ : GA k (Fld n)) : logDet (γ * δ) = logDet γ + logDet δ := by
  rw [logDet, map_mul, Real.log_mul (by simp) (by simp), Complex.ofReal_add, add_div]; rfl

theorem logDet_inv (γ : GA k (Fld n)) : logDet γ⁻¹ = -logDet γ := by simp [logDet, neg_div]

scoped instance {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Test ι E) : NeZero Ψ.level := .of_pos Ψ.level_pos

variable [NeZero n] [NeZero M] [NeZero M']

namespace Kind

variable (K : Kind P k) (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin (k + 1)) ℂ) (γ : GA (k + 1) (Fld n))

def arch : Class P := ∑ U' ∈ U.sheets (.sym (M * Ψ.level)), K.V U' Ψ

def logPart : Class P := cls (z : P → ℝ) * (cls (labAt U Ψ γ * K.D U) * K.Y U)

def extend : Class P := cls (labAt U Ψ γ * K.D U) * K.X U + K.arch U (turn γ Ψ) - logDet γ • K.logPart U Ψ γ

variable {Ψ γ}

theorem arch_eq (dv : M ∣ M') (l : Ψ.level ∣ M') : K.arch U Ψ = ∑ U' ∈ U.sheets (.sym M'), K.V U' Ψ := by
  have key {L L' : ℕ} [NeZero L] [NeZero L'] (a : M ∣ L) (b : L ∣ L') (l : Ψ.level ∣ L) :
      ∑ U' ∈ U.sheets (.sym L'), K.V U' Ψ = ∑ U' ∈ U.sheets (.sym L), K.V U' Ψ := by
    rw [← sum_sheets_sheets a b]; exact sum_congr rfl fun U' _ => K.sum_V U' b l
  exact (key (dvd_mul_right _ _) (dvd_mul_right _ M') (dvd_mul_left _ _)).symm.trans (key dv (dvd_mul_left _ _) l)

theorem arch_base (l : Ψ.level ∣ M) : K.arch U Ψ = K.V U Ψ := K.sum_V U (dvd_mul_right _ _) l

theorem extend_one (l : Ψ.level ∣ M) : K.extend U Ψ 1 = K.T U 0 Ψ := by simp [extend, K.arch_base U l, labAt_one, V]

theorem _root_.Grand.Series.avoid_sheet {U : Chart n (.sym M)} {U' : Chart n (.sym M')} (s : U'.IsSheet U) : avoid (timeOf P U) ≤ avoid (timeOf P U') :=
  avoid_mono fun _ _ e => le_antisymm ((s.time_le _).trans e.le) (U'.time_nonneg _)

variable {U} in
theorem mul_arch (h : c ∈ avoid (timeOf P U)) (Ψ) : c * K.arch U Ψ = 0 :=
  (mul_sum ..).trans (sum_eq_zero fun _ m => K.mul_V (avoid_sheet (Chart.mem_sheets.1 m) h) (dvd_mul_left _ _))

variable (d : fieldLevel n ∣ M) (l : Ψ.level ∣ M) (r : compArch γ = 1) (dv : M ∣ M')
include d l r dv

theorem sum_Z_turn (l' : (turn γ Ψ).level ∣ M') : ∑ U' ∈ U.sheets (.sym M'), K.Z U' (turn γ Ψ) = K.logPart U Ψ γ :=
  (sum_congr rfl fun U' s => by rw [Z, mul_congr_patch (K.supports U') fun _ m => label_turn_eq_labAt d (Chart.mem_sheets.1 s) m l r l', labAt]).trans (K.sum_log U dv _)

theorem W_spin (l' : (spin U γ (pullTest U.datum Ψ)).level ∣ M') :
    K.W M' U (spin U γ (pullTest U.datum Ψ)) = cls (labAt U Ψ γ * K.D U) * K.X U + K.arch U (turn γ Ψ) := by
  have a := dvd_mul_right M' (turn γ Ψ).level
  rw [← K.W_level U dv a l', W, labAt, theta_chartTest r, K.arch_eq U (dv.trans a) (dvd_mul_left _ _)]
  refine congrArg _ (sum_congr rfl fun U' s => ?_)
  by_cases h : ∃ p : P, chain p ∈ U'.patch
  · rw [h.elim fun _ m => chartTestFunction_spin d (Chart.mem_sheets.1 s) m l r (l'.trans a)]
  have o : (1 : Class P) ∈ avoid (timeOf P U') := mem_avoid (fun p t => (h ⟨p, U'.mem_patch t⟩).elim) 1
  simpa using (K.mul_V o (level_chartTestFunction _ _)).trans (K.mul_V o (dvd_mul_left (turn γ Ψ).level _)).symm

end Kind

variable (h : 3 ≤ (Window.sym M).size) in
structure Obeys (f : Kind P k → Chart n (.sym M) → Class P) : Prop where
  total : HasSum (fun x : ℤ × Index n (.sym M) => f (weightedDivisorKind k P x.1) (.of h x.2)) 0
  restrict {U : Chart n (.sym M)} {j} (A : U.Adapted j) (C) {D : P → ℝ} (t : Tame D) :
    HasSum (fun x : ℤ × Index n (.sym M) => (if x.1 < j then cls (truncateDivisorAt U C D) else 0) * f (weightedDivisorKind k P x.1) (.of h x.2)) (f (restricted k C t j) U)

theorem hasSum_sheets (h : 3 ≤ (Window.sym M).size) (h' : 3 ≤ (Window.sym M').size) (dv : M ∣ M') {f : ℤ → Chart n (.sym M') → Class P} {s}
    (z : ∀ j U, ¬U.datum.Clean → f j U = 0) (t : HasSum (fun x : ℤ × Index n (.sym M') => f x.1 (.of h' x.2)) s) :
    HasSum (fun x : ℤ × Index n (.sym M) => ∑ U' ∈ (Chart.of h x.2).sheets (.sym M'), f x.1 U') s := by
  let e (x : Σ x : ℤ × Index n (.sym M), (Chart.of h x.2).sheets (.sym M')) : ℤ × Index n (.sym M') :=
    (x.1.1, x.1.2.1, ⟨x.2.1.datum, Datum.mem_reps (Chart.mem_sheets.1 x.2.2).clean.1⟩)
  have eq (x) : Chart.of h' (e x).2 = x.2.1 := Chart.ext (Chart.mem_sheets.1 x.2.2).box.symm rfl
  have inj : e.Injective := fun x y q => by
    have u : x.2.1 = y.2.1 := by rw [← eq, q, eq]
    exact Sigma.subtype_ext (Prod.ext congr($q.1) (Prod.ext congr($q.2.1) (Subtype.ext
      ((Chart.mem_sheets.1 x.2.2).datum.trans (.trans (by simp only [u]) (Chart.mem_sheets.1 y.2.2).datum.symm))))) u
  refine ((inj.hasSum_iff fun x m => z _ _ fun c => m ?_).2 t).sigma fun x => by simpa only [Function.comp, eq] using! Finset.hasSum _ (f x.1)
  exact ⟨⟨(x.1, x.2.1, ⟨⟨⊥, x.2.2.1.cell.map (divides_sym dv).reduce⟩, Datum.mem_reps rfl⟩), .of h' x.2, Chart.mem_sheets.2 ⟨divides_sym dv, rfl, c, rfl⟩⟩, rfl⟩

theorem three_of_dvd (h : 3 ≤ (Window.sym M).size) (dv : M ∣ M') : 3 ≤ (Window.sym M').size :=
  h.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (NeZero.pos _) dv) 2)

theorem obeys_T (h : 3 ≤ (Window.sym M).size) {ℓ} {Ψ : Test (Fin n × Fin (k + 1)) ℂ} (adm : Admissible ℓ Ψ) (l : Ψ.level ∣ M) :
    Obeys (P := P) h fun K U => K.T U 0 Ψ :=
  ⟨hasSum_weightedDivisorKind_zero P h adm l fun _ => small_zero, fun A C _ t => hasSum_restricted h adm l (fun _ => small_zero) A C t⟩

namespace Obeys

variable {h : 3 ≤ (Window.sym M).size} {f g : Kind P k → Chart n (.sym M) → Class P}

theorem congr (o : Obeys h f) (e : ∀ K U, g K U = f K U) : Obeys h g := funext₂ e ▸ o

theorem zero : Obeys (P := P) (k := k) h fun _ _ => 0 := ⟨hasSum_zero, fun _ _ _ _ => by simp [hasSum_zero]⟩

theorem add (a : Obeys h f) (b : Obeys h g) : Obeys h fun K U => f K U + g K U :=
  ⟨by simpa using a.1.add b.1, fun A C _ t => by simpa only [mul_add] using (a.2 A C t).add (b.2 A C t)⟩

theorem neg (a : Obeys h f) : Obeys h fun K U => -f K U := ⟨by simpa using a.1.neg, fun A C _ t => by simpa only [mul_neg] using (a.2 A C t).neg⟩

theorem sub (a : Obeys h f) (b : Obeys h g) : Obeys h fun K U => f K U - g K U := (a.add b.neg).congr fun _ _ => sub_eq_add_neg ..

theorem descend (dv : M ∣ M') {f : Kind P k → Chart n (.sym M') → Class P} (o : Obeys (three_of_dvd h dv) f)
    (z : ∀ K U, ∀ c ∈ avoid (timeOf P U), c * f K U = 0) : Obeys h fun K U => ∑ U' ∈ U.sheets (.sym M'), f K U' := by
  refine ⟨hasSum_sheets h _ dv (f := fun j => f (weightedDivisorKind k P j)) (fun _ _ cl => by simpa using z _ _ 1 (avoid_unclean cl 1)) o.1, fun {U j} A C D t => ?_⟩
  refine (hasSum_sum fun V m => hasSum_sheets h (three_of_dvd h dv) dv (f := fun a U' => (if a < j then cls (truncateDivisorAt V C D) else 0) * f (weightedDivisorKind k P a) U')
    (fun _ _ cl => z _ _ _ (avoid_unclean cl _)) (o.2 ((Chart.mem_sheets.1 m).adapted A) C t)).congr_fun fun x => ?_
  split_ifs
  · rw [sum_comm, mul_sum]
    exact sum_congr rfl fun V _ => by rw [← sum_mul, ← sub_eq_zero, ← sub_mul]; exact z _ _ _ ((parts_truncateDivisorAt dv U C t).mem_avoid _)
  · simp

end Obeys

end Grand.Series
