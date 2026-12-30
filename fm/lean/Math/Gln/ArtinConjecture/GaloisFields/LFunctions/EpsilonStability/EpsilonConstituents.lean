import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.Monomials
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LF} {n : ℕ}

theorem eps_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (M : LocalFieldModel x) (D : Ms x) (V : WD x n) {k : ℕ}
    {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (h : V.tr = ∑ i, (U i).tr) (s : ℂ) :
    ε x D.ψ (V.tr * nrm s) = ∏ i, ε x D.ψ ((U i).tr * nrm s) := by
  have g := (Fin1.parameterFacts_holds dic).good x M D.ψ D.cont D.ne
  have hch : ∀ i, WeilDeligneTheory.E.Ch M.pt (M.ch (U i).tr * WeilDeligneTheory.nrm M.pt.k M.pt.P s) := fun i =>
    WeilDeligneTheory.E.Ch.tw s ⟨_, (Fin1.parameterFacts_holds dic).isCh x M (d i) (U i)⟩
  have ms := (WeilDeligneTheory.E.eps0_multiset_sum ClassFieldsTheory.deligne41 g (WeilDeligneTheory.psi'.sd M.pt _ g).1 Finset.univ.val hch).2
  change WeilDeligneTheory.deligneEpsilon M.pt _ _ (∑ i, _) = ∏ i, _ at ms
  rw [epsilon_eq_model_epsilon hL M D V s, h, model_character_sum, Finset.sum_mul, ms]
  exact Finset.prod_congr rfl fun i _ => (epsilon_eq_model_epsilon hL M D (U i) s).symm

theorem ratio_mono (V : WD x n) (Φ : x.W) :
    Mono x.q (fun s => detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy)
      ((Module.finrank ℂ V.inv : ℤ) - Module.finrank ℂ V.inertiaInvariantsKerMonodromy) :=
  mono_div (q_one_lt x) (mono_detOn x.q (q_one_lt x) (inv_stable V Φ) (rho_unit V Φ))
    (mono_detOn x.q (q_one_lt x) (mulVec_mem_monodromy_invariants V Φ) (rho_unit V Φ))

theorem eps_N0 (ε : EpsilonFactorFunction) (U : WD x n) (hN : U.N = 0) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    U.eps ε Φ ψ s = ε x ψ (U.tr * nrm s) := by
  have e : U.inertiaInvariantsKerMonodromy = U.inv := by
    rw [WD.inertiaInvariantsKerMonodromy, hN]
    simp
  obtain ⟨b, hb, hm⟩ := mono_detOn x.q (q_one_lt x) (inv_stable U Φ) (rho_unit U Φ)
  have q0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (by have := q_one_lt x; omega : x.q ≠ 0)
  have hne : detOn (-(x.q : ℂ) ^ (-s) • U.ρ Φ) U.inv ≠ 0 := by
    rw [show detOn (-(x.q : ℂ) ^ (-s) • U.ρ Φ) U.inv = _ from hm s]
    refine mul_ne_zero hb ?_
    rw [Complex.cpow_def_of_ne_zero q0]
    exact Complex.exp_ne_zero _
  unfold WD.eps
  rw [e, div_self hne, mul_one]

theorem tr_one (V : WD x n) : V.tr 1 = n := by
  simp [WD.tr]

theorem eps_parts {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) {k : ℕ}
    {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (hN : ∀ i, (U i).N = 0) (h : V.tr = ∑ i, (U i).tr) (Φ : x.W) (s : ℂ) :
    V.eps ε Φ D.ψ s = (∏ i, (U i).eps ε Φ D.ψ s) *
      (detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy) := by
  obtain ⟨M⟩ := Fin0.modelNonempty_holds x
  have e : ∀ i, (U i).eps ε Φ D.ψ s = ε x D.ψ ((U i).tr * nrm s) := fun i => eps_N0 ε (U i) (hN i) Φ D.ψ s
  simp only [e]
  rw [← eps_sum hL M D V U h s]
  rfl

end ArtinGaloisProofs.e_st
