import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerBlockMeansVanish
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.L_c69 GeneralLinearForms.Proofs₂.MirabolicExpansionPart1

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def BlockMeansVanish (Y : Set (G k n)) (Φ : G k n → ℂ) (p : ℕ) : Prop := ∀ i, 0 < i → i ≤ p → ∀ g ∈ Y, avg (fun x : Blk n i → Ad k => Φ (uni x * g)) = 0

theorem stepY (ha : St_avg) (hpsi : Continuous (psi (k := k))) (c : k) (Y : Set (G k n)) (Φ : G k n → ℂ) (hc : Continuous Φ) (p : ℕ)
    (hY : ∀ (w : Fin (p + 1) → Ad k), ∀ g ∈ Y, RankinSelbergDefinitions.col (p + 1) w * g ∈ Y)
    (hq : IsInvariantRationalUnipotentFromRow (p + 1) Φ) (hP : BlockMeansVanish Y Φ (p + 1)) : BlockMeansVanish Y (step c (p + 1) Φ) p := by
  intro i hi hip g hg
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
      (hc.comp (cont_uni.mul continuous_const)) (per_uni Φ (p + 1) i (by omega) hq _), hP i hi (by omega) _ (hY w g hg), zero_mul]
  simp only [key]
  exact avg_zero _

theorem mirabolic_unipotentBlock_mul {R : Type} [CommRing R] {m i : ℕ} (hi : i ≤ m) (x : Blk (m + 1) i → R) {g : GL (Fin (m + 1)) R} (hg : IsUnipotentFromRow m g) : IsUnipotentFromRow m (uni x * g) := by
  intro a b ha hab
  have e : (uni x * g).val a b = g.val a b := by
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single a]
    · rw [uni_apply, blk_apply, dif_neg (fun e => by omega), if_pos rfl, add_zero, one_mul]
    · intro c _ hc
      rw [uni_apply, blk_apply, dif_neg (fun e => by omega), if_neg (Ne.symm hc), add_zero, zero_mul]
    · simp
  rw [e]
  exact hg a b ha hab

theorem main' : AdelicAnalysis.St_psi → EisensteinSums.MirabolicCoefficientProperties → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → ConstantTermVanishingExtends := by
  intro hpsi hC ha h1 k _ _ _ u m c Φ hΦ hQ h0
  set Y : Set (G k (m + 1)) := {g | IsUnipotentFromRow m (gv u g)} with hYd
  have hY : ∀ p, p + 1 ≤ m → ∀ (w : Fin (p + 1) → Ad k), ∀ g ∈ Y, RankinSelbergDefinitions.col (p + 1) w * g ∈ Y := by
    intro p hp w g hg
    show IsUnipotentFromRow m (gv u (RankinSelbergDefinitions.col (p + 1) w * g))
    rw [map_mul, RankinSelbergDefinitions.col]
    have : gv u (uni (i := p + 1) fun q : Blk (m + 1) (p + 1) => if q.1.2.val = p + 1 then w ⟨q.1.1, q.2.1⟩ else 0) = uni _ := map_uni (pv u) _
    rw [this]
    exact mirabolic_unipotentBlock_mul hp _ hg
  have chain : ∀ j p, p + j = m → BlockMeansVanish Y (co c p Φ) p := by
    intro j
    induction j with
    | zero =>
      intro p hp
      rw [(h1 k (m + 1) c).top p Φ (by omega)]
      exact fun i hi hip g hg => h0 i hi (by omega) g hg
    | succ j ih =>
      intro p hp
      have e := (h1 k (m + 1) c).step (p + 1) Φ (Nat.succ_pos p) (by omega)
      rw [Nat.add_sub_cancel] at e
      rw [e]
      have hc := hC k (m + 1) c Φ (m + 1) hΦ hQ (p + 1) (by omega)
      exact stepY ha (hpsi k).2.2.1 c Y _ hc.1 p (hY p (by omega)) hc.2.1 (ih (p + 1) (by omega))
  intro p hp hpm g hg
  have hpn : p < m + 1 := by omega
  have hP := chain (m - p) p (by omega) p hp le_rfl g hg
  have hc := hC k (m + 1) c Φ (m + 1) hΦ hQ p (by omega)
  have p0 : psi (0 : Ad k) = 1 := by simpa using (hpsi k).2.2.2.1 0
  have e : ∀ x : Blk (m + 1) p → Ad k, co c p Φ (uni x * g) = co c p Φ (RankinSelbergDefinitions.col p (x ∘ fcol hpn) * g) := by
    intro x
    obtain ⟨y, hy, hs, e⟩ := uni_col hpn x
    rw [e, mul_assoc, hc.2.2.1 y _ hy, hs, mul_zero, p0, one_mul]
  simp only [e] at hP
  rw [marg ha (fcol hpn) (mirabolicExpansion_lemma1 hpn) (fun w => co c p Φ (RankinSelbergDefinitions.col p w * g))
    (hc.1.comp (cont_col.mul continuous_const))] at hP
  exact hP

end GeneralLinearForms.Proofs₂.WhittakerBlockMeansVanish
