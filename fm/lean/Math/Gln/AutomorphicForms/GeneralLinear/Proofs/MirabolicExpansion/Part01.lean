import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicExpansionPart1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def P (Φ : G k n → ℂ) (p : ℕ) : Prop := ∀ i, 0 < i → i ≤ p → ∀ g, avg (fun x : Blk n i → Ad k => Φ (uni x * g)) = 0

theorem per_uni (Φ : G k n → ℂ) (p i : ℕ) (h : i ≤ p) (hq : IsInvariantRationalUnipotentFromRow p Φ) (g : G k n) :
    Per (fun x : Blk n i → Ad k => Φ (uni x * g)) := by
  intro ξ x
  show Φ (uni (ra ξ + x) * g) = Φ (uni x * g)
  have : (uni (ra ξ) : G k n) = rat (uni ξ) := (map_uni (algebraMap k (Ad k)) ξ).symm
  rw [uni_add, mul_assoc, this]
  exact hq _ _ (uni_qs h ξ)

theorem cont_lst (m : ℕ) : Continuous fun w : Fin m → Ad k => lastEntry w := by
  unfold lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem stepP (ha : St_avg) (hpsi : Continuous (psi (k := k))) (c : k) (Φ : G k n → ℂ) (hc : Continuous Φ) (p : ℕ)
    (hq : IsInvariantRationalUnipotentFromRow (p + 1) Φ) (hP : P Φ (p + 1)) : P (step c (p + 1) Φ) p := by
  intro i hi hip g
  unfold step
  have hcont : Continuous (Function.uncurry fun (x : Blk n i → Ad k) (w : Fin (p + 1) → Ad k) =>
      Φ (RankinSelbergDefinitions.col (p + 1) w * (uni x * g)) * conj (psi (algebraMap k _ c * lastEntry w))) := by
    show Continuous fun z : (Blk n i → Ad k) × (Fin (p + 1) → Ad k) =>
      Φ (RankinSelbergDefinitions.col (p + 1) z.2 * (uni z.1 * g)) * conj (psi (algebraMap k _ c * lastEntry z.2))
    exact (hc.comp ((cont_col.comp continuous_snd).mul ((cont_uni.comp continuous_fst).mul continuous_const))).mul
      (continuous_conj.comp (hpsi.comp (continuous_const.mul ((cont_lst _).comp continuous_snd))))
  rw [(ha k _).swap _ (fun (x : Blk n i → Ad k) (w : Fin (p + 1) → Ad k) =>
      Φ (RankinSelbergDefinitions.col (p + 1) w * (uni x * g)) * conj (psi (algebraMap k _ c * lastEntry w))) hcont]
  have key : ∀ w : Fin (p + 1) → Ad k, avg (fun x : Blk n i → Ad k =>
      Φ (RankinSelbergDefinitions.col (p + 1) w * (uni x * g)) * conj (psi (algebraMap k _ c * lastEntry w))) = 0 := by
    intro w
    rw [avg_mul_const]
    obtain ⟨v, hv⟩ : ∃ v : Blk n (p + 1) → Ad k, (RankinSelbergDefinitions.col (p + 1) w : G k n) = uni v := ⟨_, rfl⟩
    have e : ∀ x : Blk n i → Ad k, RankinSelbergDefinitions.col (p + 1) w * (uni x * g) = uni (x + sh v x) * (RankinSelbergDefinitions.col (p + 1) w * g) := by
      intro x; rw [← mul_assoc, hv, comm (by omega), mul_assoc]
    simp only [e]
    rw [shear ha (fun q : Blk n i => p + 1 ≤ q.1.2.val) (sh v) (cont_sh v) (fun x q h => sh_supp v x q h)
      (fun x x' h => sh_dep v x x' h) (fun x => Φ (uni x * (RankinSelbergDefinitions.col (p + 1) w * g)))
      (hc.comp (cont_uni.mul continuous_const)) (per_uni Φ (p + 1) i (by omega) hq _), hP i hi (by omega), zero_mul]
  simp only [key]
  exact avg_zero _

theorem chain (ha : St_avg) (hpsi : Continuous (psi (k := k))) (h1 : St_co1) (h2 : St_co2) (c : k) (φ : AdelicBoundedContinuous k n) (hcu : IsCuspidalFunction₂ φ) :
    ∀ j p, p + j + 1 = n → P (co c p φ) p := by
  intro j
  induction j with
  | zero =>
    intro p hp
    rw [(h1 k n c).top p φ (by omega)]
    exact fun i hi hip g => hcu.2 i hi (by omega) g
  | succ j ih =>
    intro p hp
    have e := (h1 k n c).step (p + 1) φ (Nat.succ_pos p) (by omega)
    rw [Nat.add_sub_cancel] at e
    rw [e]
    obtain ⟨L, _, hL⟩ := (h1 k n c).clm (p + 1)
    exact stepP ha hpsi c _ (by rw [← hL φ]; exact (L φ).continuous) p (h2 k n c φ hcu.1 (p + 1)).1 (ih (p + 1) (by omega))

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → St_co1 → St_co2 → CoefficientColumnMeanZero := by
  intro hpsi ha _ h1 h2 k _ _ _ n c φ hcu p g hp hpn
  have hP := chain ha (hpsi k).2.2.1 h1 h2 c φ hcu (n - 1 - p) p (by omega) p hp le_rfl g
  have p0 : psi (0 : Ad k) = 1 := by simpa using (hpsi k).2.2.2.1 0
  have e : ∀ x : Blk n p → Ad k, co c p φ (uni x * g) = co c p φ (RankinSelbergDefinitions.col p (x ∘ fcol hpn) * g) := by
    intro x
    obtain ⟨y, hy, hs, e⟩ := uni_col hpn x
    rw [e, mul_assoc, (h2 k n c φ hcu.1 p).2.1 y _ hy, hs, mul_zero, p0, one_mul]
  simp only [e] at hP
  obtain ⟨L, _, hL⟩ := (h1 k n c).clm p
  rw [marg ha (fcol hpn) (mirabolicExpansion_lemma1 hpn) (fun w => co c p φ (RankinSelbergDefinitions.col p w * g))
    (by rw [← hL φ]; exact (L φ).continuous.comp (cont_col.mul continuous_const))] at hP
  exact hP

end GeneralLinearForms.Proofs₂.MirabolicExpansionPart1
