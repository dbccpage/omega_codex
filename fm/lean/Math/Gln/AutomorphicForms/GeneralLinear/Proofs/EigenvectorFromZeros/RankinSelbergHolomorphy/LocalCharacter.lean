import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ResiduePermutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

noncomputable def pc (u : Pl k) (c : k) (x : u.adicCompletion k) : ℂ := psi (algebraMap k (Ad k) c * ev u x)

theorem ev_add (hb : St_bas) (x y : u.adicCompletion k) : ev u (x + y) = ev u x + ev u y := by
  refine (hb k).ext _ _ ?_ fun w => ?_
  · rw [map_add, ((hb k).ev u _).1, ((hb k).ev u _).1, ((hb k).ev u _).1, add_zero]
  · rw [map_add]
    by_cases hw : w = u
    · subst hw; rw [((hb k).ev w _).2.1, ((hb k).ev w _).2.1, ((hb k).ev w _).2.1]
    · rw [((hb k).ev u _).2.2 w hw, ((hb k).ev u _).2.2 w hw, ((hb k).ev u _).2.2 w hw, add_zero]

theorem localChar_add (hb : St_bas) (hp : St_psi) (c : k) (x y : u.adicCompletion k) : pc u c (x + y) = pc u c x * pc u c y := by
  unfold pc; rw [ev_add hb, mul_add, (hp k).1]

theorem localChar_zero (hb : St_bas) (hp : St_psi) (c : k) : pc u c 0 = 1 := by
  have h := localChar_add hb hp c (0 : u.adicCompletion k) 0
  rw [add_zero] at h
  have hn : pc u c (0 : u.adicCompletion k) ≠ 0 := by
    intro e
    have := (hp k).2.1 (algebraMap k (Ad k) c * ev u (0 : u.adicCompletion k))
    unfold pc at e
    rw [e, norm_zero] at this
    exact zero_ne_one this
  exact (mul_right_cancel₀ hn (by rw [one_mul]; exact h)).symm

theorem localCharacter_eq_one_of_norm_le_one (hb : St_bas) (hd : AdelicAnalysis.St_dif) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {x : u.adicCompletion k} (hx : ‖x‖ ≤ 1) : pc u c x = 1 := by
  have := (dif_iff hb hd hU 1).2 (by rw [norm_one]) x hx
  rwa [one_mul] at this

theorem conj_localChar (hb : St_bas) (hp : St_psi) (c : k) (x : u.adicCompletion k) : conj (pc u c x) = pc u c (-x) := by
  have h := localChar_add hb hp c x (-x)
  rw [add_neg_cancel, localChar_zero hb hp] at h
  have hn : ‖pc u c x‖ = 1 := (hp k).2.1 _
  rw [← Complex.inv_eq_conj hn]
  exact inv_eq_of_mul_eq_one_right h.symm

theorem localChar_sum (hb : St_bas) (hp : St_psi) (c : k) {ι : Type} (s : Finset ι) (f : ι → u.adicCompletion k) :
    pc u c (∑ i ∈ s, f i) = ∏ i ∈ s, pc u c (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using localChar_zero hb hp c
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, localChar_add hb hp, ih]

theorem exists_ringOfIntegers_norm_sub_lt (hb : St_bas) (hs : St_sa) (z : u.adicCompletion k) (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ o : 𝓞 k, ‖z - algebraMap (𝓞 k) (u.adicCompletion k) o‖ < δ := by
  set U : Set (Ad k) := {x | IsIntegralAdele₂ x} ∩ {x | ‖pv u x - z‖ < δ} with hU
  have hUo : IsOpen U := (hb k).opn.isOpen.inter (isOpen_lt (((hb k).cont.2.2 u).1.sub continuous_const).norm continuous_const)
  have hm : ev u z ∈ U := by
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w = u
      · subst hw; rw [((hb k).ev w z).2.1]; exact hz
      · rw [((hb k).ev u z).2.2 w hw, norm_zero]; exact zero_le_one
    · show ‖pv u (ev u z) - z‖ < δ
      rw [((hb k).ev u z).2.1, sub_self, norm_zero]; exact hδ
  obtain ⟨⟨ξ, e⟩, hc⟩ := (hs k).2.2.2.2.1.exists_mem_open hUo ⟨_, hm⟩
  have hp : ∀ w, pv w (algebraMap k (Ad k) ξ + infiniteInclusion e) = pv w (algebraMap k (Ad k) ξ) := fun w => by
    rw [map_add, ((hb k).infiniteEmbeddingComponents e).2 w, add_zero]
  have hI : IsIntegralAdele₂ (algebraMap k (Ad k) ξ) := fun w => by rw [← hp]; exact hc.1 w
  obtain ⟨o, rfl⟩ := ((hb k).alg ξ).2.2.1 hI
  have h1 : ‖pv u (algebraMap k (Ad k) (o : k)) - z‖ < δ := by rw [← hp]; exact hc.2
  rw [((hb k).alg _).2.1 u, norm_sub_rev] at h1
  exact ⟨o, h1⟩

theorem alg_le (hb : St_bas) (a : 𝓞 k) : ‖algebraMap (𝓞 k) (u.adicCompletion k) a‖ ≤ 1 := by
  rw [((hb k).nrm u _).1]
  exact (algebraMap (𝓞 k) (u.adicCompletionIntegers k) a).2

theorem ideal_ex (hb : St_bas) {δ : ℝ} (hδ : 0 < δ) : ∃ I : Ideal (𝓞 k), (∀ a, a ∈ I ↔ ‖algebraMap (𝓞 k) (u.adicCompletion k) a‖ ≤ δ) ∧ I ≠ ⊥ := by
  refine ⟨{ carrier := {a | ‖algebraMap (𝓞 k) (u.adicCompletion k) a‖ ≤ δ}
            add_mem' := fun {a b} ha hb' => by
              show ‖algebraMap (𝓞 k) (u.adicCompletion k) (a + b)‖ ≤ δ
              rw [map_add]; exact norm_add_le_of_le₇ hb ha hb'
            zero_mem' := by
              show ‖algebraMap (𝓞 k) (u.adicCompletion k) 0‖ ≤ δ
              rw [map_zero, norm_zero]; exact hδ.le
            smul_mem' := fun c {a} ha => by
              show ‖algebraMap (𝓞 k) (u.adicCompletion k) (c • a)‖ ≤ δ
              rw [smul_eq_mul, map_mul, norm_mul]
              exact (mul_le_mul (alg_le hb c) ha (norm_nonneg _) zero_le_one).trans (by rw [one_mul]) }, fun a => Iff.rfl, ?_⟩
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ ((mem_iff hb π).2 hπ)
  intro e
  have : π ^ N ∈ (⊥ : Ideal (𝓞 k)) := by
    rw [← e]
    show ‖algebraMap (𝓞 k) (u.adicCompletion k) (π ^ N)‖ ≤ δ
    rw [map_pow, norm_pow]; exact hN.le
  exact pow_ne_zero N hπ0 ((Submodule.mem_bot _).1 this)

end GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
