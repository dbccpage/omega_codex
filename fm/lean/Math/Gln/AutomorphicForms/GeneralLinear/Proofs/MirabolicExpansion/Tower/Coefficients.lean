import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]

structure AdelicCharacterRules (k : Type) [Field k] [NumberField k] : Prop where
  add : ∀ x y : Ad k, psi (x + y) = psi x * psi y
  nrm : ∀ x : Ad k, ‖psi x‖ = 1
  cont : Continuous (psi (k := k))
  rat : ∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1

theorem ps_of (h : St_psi) : AdelicCharacterRules k := ⟨(h k).1, (h k).2.1, (h k).2.2.1, (h k).2.2.2.1⟩

theorem psi_zero (h : AdelicCharacterRules k) : psi (0 : Ad k) = 1 := by simpa using h.rat 0

theorem conj_mul_psi (h : AdelicCharacterRules k) (x : Ad k) : conj (psi x) * psi x = 1 := by
  rw [Complex.conj_mul', h.nrm]; simp

theorem psi_neg (h : AdelicCharacterRules k) (x : Ad k) : psi (-x) = conj (psi x) := by
  have h1 : psi x * psi (-x) = 1 := by rw [← h.add, add_neg_cancel, psi_zero h]
  calc psi (-x) = (conj (psi x) * psi x) * psi (-x) := by rw [conj_mul_psi h, one_mul]
    _ = conj (psi x) * (psi x * psi (-x)) := by ring
    _ = conj (psi x) := by rw [h1, mul_one]

theorem rational_dotProduct_eq_algebraMap {ι : Type} [Fintype ι] (η ξ : ι → k) : ra η ⬝ᵥ ra ξ = algebraMap k (Ad k) (η ⬝ᵥ ξ) := by
  simp [ra, dotProduct, map_sum, map_mul]

theorem cont_dot {ι : Type} [Fintype ι] (η : ι → Ad k) : Continuous fun x : ι → Ad k => η ⬝ᵥ x := by
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

def E {ι : Type} [Fintype ι] (c : k) (η : ι → k) (x : ι → Ad k) : ℂ := conj (psi (algebraMap k (Ad k) c * (ra η ⬝ᵥ x)))

theorem E_cont (h : AdelicCharacterRules k) {ι : Type} [Fintype ι] (c : k) (η : ι → k) : Continuous (E c η) :=
  continuous_conj.comp (h.cont.comp (continuous_const.mul (cont_dot _)))

theorem E_per (h : AdelicCharacterRules k) {ι : Type} [Fintype ι] (c : k) (η : ι → k) : Per (E c η) := by
  intro ξ x
  unfold E
  rw [dotProduct_add, rational_dotProduct_eq_algebraMap, mul_add, ← map_mul, h.add, h.rat, one_mul]

theorem towerCondition_mono {R : Type} [CommRing R] {n : ℕ} {p p' : ℕ} (hp : p ≤ p') {g : GL (Fin n) R} (h : IsUnipotentFromRow p g) : IsUnipotentFromRow p' g :=
  fun a b ha hb => h a b (hp.trans ha) hb

theorem mirabolic_zs {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) {l p : ℕ} {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ l y) : IsUnipotentFromRow p y :=
  towerCondition_mono (Nat.zero_le _) (((hm.z0 y).1).1 hy.1)

theorem qs_upperLeft_inclusion {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) {p : ℕ} (hm' : MatApi R p) (h : p ≤ n) (a : GL (Fin p) R) :
    IsUnipotentFromRow p (up h a) := ((hm.up p h a).2.1 p le_rfl).2 (hm'.z0 a).2.2.2.2.1

theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {n l : ℕ} : Continuous (col l : (Fin l → Ad k) → G k n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)

theorem rat_col {n : ℕ} (hm : MatApi k n) (l : ℕ) (x : Fin l → k) : (rat (col l x) : G k n) = col l (ra x) :=
  (hm.map (Ad k) (algebraMap k (Ad k))).1 l x

theorem rat_up {n : ℕ} (hm : MatApi k n) {l : ℕ} (h : l ≤ n) (a : GL (Fin l) k) : (rat (up h a) : G k n) = up h (rat a) :=
  (hm.map (Ad k) (algebraMap k (Ad k))).2.1 l h a

theorem lastRow_rational_eq {p : ℕ} (hm : MatApi k p) (r : GL (Fin p) k) : lastRow₄ (rat r : G k p) = ra (lastRow₄ r) :=
  ((hm.map (Ad k) (algebraMap k (Ad k))).2.2.2 r).1

theorem last_eq_rational_lastRow_dotProduct {m p : ℕ} (hA : MatApi (Ad k) m) (hp : MatApi k p) (h : p ≤ m) (x : Fin p → Ad k) :
    lastEntry x = ra (lastRow₄ (1 : GL (Fin p) k)) ⬝ᵥ x := by
  have := (hA.cj p h (rat (1 : GL (Fin p) k)) x).2
  rw [lastRow_rational_eq hp] at this
  rw [← this, map_one]; simp

variable [AdeleTopologyProperties k]

theorem avg_mul_const {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) (c : ℂ) : avg (fun x => F x * c) = avg F * c := by
  simp only [avg]; exact integral_mul_const _ _

theorem avg_const_mul {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) (c : ℂ) : avg (fun x => c * F x) = c * avg F := by
  simp only [avg]; exact integral_const_mul _ _

theorem lin' {p : ℕ} (hav : AdelicAverageProperties k (Fin p)) (F : (Fin p → Ad k) → ℂ) (γ : GL (Fin p) k) (hF : Continuous F) (hP : Per F) :
    avg (fun x => F (γ.val.map (algebraMap k (Ad k)) *ᵥ x)) = avg F := by
  have key : ∀ (d : DecidableEq (Fin p)) (γ : @GeneralLinearGroup (Fin p) k d _ _),
      avg (fun x => F (γ.val.map (algebraMap k (Ad k)) *ᵥ x)) = avg F := by
    intro d
    have : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    subst this
    exact fun γ => hav.lin F γ hF hP
  exact key _ γ

section half
variable {m : ℕ} {c : k} {a : ℕ → G k m → ℂ}

theorem f_cont (H : Half c a) {p : ℕ} (h : p < m) (g : G k m) : Continuous fun x : Fin p → Ad k => a p (col p x * g) :=
  (H.cont p h).comp (cont_col.mul continuous_const)

theorem f_per (hA : MatApi (Ad k) m) (hk : MatApi k m) (H : Half c a) {p : ℕ} (h : p < m) (g : G k m) :
    Per fun x : Fin p → Ad k => a p (col p x * g) := by
  intro ξ x
  show a p (col p (ra ξ + x) * g) = a p (col p x * g)
  rw [(hA.col p (ra ξ) x).2.1, ← rat_col hk, mul_assoc]
  exact H.invq p h _ _ (mirabolic_zs hk (hk.col p ξ ξ).1)

theorem coef (hψ : AdelicCharacterRules k) {p : ℕ} (hav : AdelicAverageProperties k (Fin p)) (hA : MatApi (Ad k) m) (hk : MatApi k m) (hp : MatApi k p) (H : Half c a)
    (h0 : 0 < p) (h : p < m) (r : GL (Fin p) k) (g : G k m) :
    avg (fun x : Fin p → Ad k => a p (col p x * g) * E c (lastRow₄ r) x) = a (p - 1) (rat (up h.le r) * g) := by
  rw [H.step p h h0]
  have e0 : RankinSelbergDefinitions.step c p (a p) (rat (up h.le r) * g) =
      avg fun x : Fin p → Ad k => a p (col p x * (rat (up h.le r) * g)) * E c (lastRow₄ (1 : GL (Fin p) k)) x := by
    unfold RankinSelbergDefinitions.step E
    congr 1; funext x
    rw [last_eq_rational_lastRow_dotProduct hA hp h.le]
  rw [e0, ← lin' hav (fun x : Fin p → Ad k => a p (col p x * (rat (up h.le r) * g)) * E c (lastRow₄ (1 : GL (Fin p) k)) x) r
    ((f_cont H h _).mul (E_cont hψ _ _)) fun ξ x => by
      exact congrArg₂ (· * ·) (f_per hA hk H h _ ξ x) (E_per hψ _ _ ξ x)]
  congr 1; funext x
  have cj := hA.cj p h.le (rat r) x
  have e1 : (rat r : G k p).val = r.val.map (algebraMap k (Ad k)) := rfl
  rw [e1] at cj
  congr 1
  · rw [← mul_assoc, rat_up hk, ← cj.1, ← rat_up hk, mul_assoc]
    exact (H.invq p h _ _ (qs_upperLeft_inclusion hk hp h.le r)).symm
  · unfold E
    rw [← last_eq_rational_lastRow_dotProduct hA hp h.le, cj.2, lastRow_rational_eq hp]
end half

end GeneralLinearForms.Proofs₂.MirabolicTowerConvergence
