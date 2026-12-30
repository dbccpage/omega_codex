import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.LeftHalfPlaneIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.WhittakerEigenvectorSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace DiscreteSeriesParameters
open ZetaIntegralPoles
variable {π : Irr v n} {A : Space L n} {β : Multiset ℂ} {c : ℂ} {a : ℕ} {x : ℝ}

theorem exists_margin (h : ∀ k c, 0 < k → k < n → π.Exponent L k c → 0 < order v c) : ∃ x > (0 : ℝ), ∀ k c, 0 < k → k < n → π.Exponent L k c → n * x < order v c := by
  have : ∀ᶠ x : ℝ in 𝓝 0, ∀ k ∈ Set.Ioo 0 n, ∀ c ∈ {c | π.Exponent L k c}, n * x < order v c :=
    (eventually_all_finite (Set.finite_Ioo _ _)).2 fun k hk => (eventually_all_finite ((s_exponents L).finite n π k).1).2 fun c hc =>
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).eventually_lt_const (h k c hk.1 hk.2 hc)
  obtain ⟨x, a, b⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨x, b, fun k c d e => a k ⟨d, e⟩ c⟩

variable (e : A.Equation A le_rfl β c a)
include e
theorem count_le (hx : 0 < x) (h : ∀ d ∈ A.pairData A, d.Φ 0 = 0 → Beyond L x (d.left le_rfl)) : β.count 1 ≤ 1 := by
  have Λ := s_laurent K v
  by_contra! c
  obtain ⟨β, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 (one_pos.trans c))
  obtain ⟨d, hd, F, r, ne⟩ := exists_ne e 0
  have := (h _ (shell_mem hd) shell_zero).extend hx.le (Λ.euler β).1 (Λ.mul _ (sum_mem fun i (_ : i ∈ Finset.range n) => pow_mem i) _ r.1) (fun s hs => by
    rw [Pi.mul_apply, r.2.2 s hs, zeta_shell hd hs, eul_cons, ← geom_sum_mul_neg, Finset.sum_apply]; ring) (s := 0) (by simpa)
  rw [eul_eq_zero.2 ⟨1, Multiset.count_pos.1 (by simpa using c), by simp [residueCardPow_zero]⟩] at this
  simp [residueCardPow_zero, ne, A.pos.ne'] at this
theorem norm_eq_one (h : ∀ x ≥ 0, ∀ d ∈ A.pairData A, d.Φ 0 = 0 → Beyond L x (d.left le_rfl)) : ∀ z ∈ β, ‖z‖ = 1 := fun z hz => by
  have Λ := s_laurent K v
  obtain ⟨s, hs, -⟩ := exists_mul_residueCardPow_eq_one (v := v) (e.2.1.small z hz).1
  obtain ⟨d, hd, F, r, ne⟩ := exists_ne e s
  have := (h (|s.re| + 1) (by positivity) _ (shell_mem hd) shell_zero).extend (by positivity) (Λ.euler β).1 (Λ.mul _ (sub_mem one_mem (pow_mem n)) _ r.1) (fun s hs => by
    rw [Pi.mul_apply, r.2.2 s hs, zeta_shell hd hs, mul_left_comm]; rfl) (s := s) (by linarith [neg_abs_le s.re])
  rw [eul_eq_zero.2 ⟨z, hz, hs⟩, zero_mul, Pi.mul_apply, mul_eq_zero_iff_right ne, Pi.sub_apply, sub_eq_zero] at this
  simpa [norm_eq_one_of_pow_eq_one this.symm A.pos.ne'] using congrArg norm hs
theorem not_exponent (hA : π.Fits A) (hx : 0 < x) (h : ∀ d ∈ A.pairData A, d.Φ 0 = 0 → Beyond L x (d.left le_rfl)) (hβ : ∀ z ∈ β, ‖z‖ = 1) (k z) (k0 : 0 < k) (kn : k < n) :
    ¬ π.Exponent L k z := fun ⟨_, l, y, hy⟩ => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero A.pos.ne'
  obtain ⟨Λ, b⟩ := hA
  obtain ⟨g, hg⟩ := π.exists_apply_ne (Lim.whittaker b).1 hy.2.1
  obtain ⟨g, -, g0, hg⟩ := s_seen L _ _ Λ k z l y g (Lim.whittaker b).2 hy hg
  have hw := b.mapsTo (Set.mem_univ (π.ρ g y))
  have hd := shell_mem (Space.mk_mem hw hw (test_ball one_pos).1 (test_ball one_pos).2)
  obtain ⟨F, -, r, -⟩ := e.2.2.equation _ hd
  have c := Space.converges_left le_rfl hd
  have f := (h _ hd shell_zero).laurent hx hβ r.1 r.2.2
  rw [left_shell] at c f
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (k : ℤ) * j) (fun i j e => by simpa [k0.ne'] using e) (fun j z => ?_) f
  have := Zeta.eq_zero_of_coeff (fun g => by positivity) c.1 c.2 z (g := diagPow L.ϖ (step _ k j)) (by
    rw [← GeneralLinearGroup.val_det_apply, det_diagPow, sum_step kn.le, Cell.norm_pow])
  rw [norm_lastRow_diagPow, diagPow_step, zpow_natCast, Adm.coef, ← rep_mul, hg] at this
  simp [step, (Nat.le_of_lt_succ kn).not_gt, one_lt_q, g0, hy.1, half_ne_zero] at this
end DiscreteSeriesParameters
open DiscreteSeriesParameters

theorem s_discrete [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_discrete par := by
  intro n π h
  obtain ⟨A, -, hA⟩ := H.fits h.1
  obtain ⟨β, w, a, r, e, c⟩ := ZetaIntegralPoles.equation H hpar le_rfl h.1 h.1 hA hA
  obtain ⟨pure, pos⟩ := ((s_decay L).discrete n π).1 h
  obtain ⟨x, hx, b⟩ := exists_margin pos
  have b d := beyond_left hA pure hx.le b (d := d)
  have := (count_le e hx b).antisymm (Nat.pos_of_ne_zero fun z => hpar.ne_zero h.1 (Cuspidal.UnitaryCharacterTheory.eq_zero_of_innerProduct_self (hpar.eff h.1) (c.symm.trans z)))
  rw [(s_decay L).supercuspidal, (s_roots H.place).monodromy _ β (hpar.eff h.1) r]
  exact ⟨Cuspidal.UnitaryCharacterTheory.irred_iff.2 ⟨hpar.eff h.1, c.symm.trans this⟩, fun s => norm_eq_one e fun x hx d => beyond_left hA pure hx fun k c a b c => (s k _ a b c).elim, not_exponent e hA hx b⟩

end GeneralLinearForms.LocalBijection
