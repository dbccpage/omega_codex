import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.DivisorOfTensor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_d
open GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_b GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_c GeneralLinearForms.Proofs₂.GammaFactorMultiplicativity

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem one (hprep : ExistsPreparedData) (hev : St_ev) (hLz : LocalSeriesHolomorphicExtension) (hmgl : LocalWhittakerFactorModerateGrowth) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker)
    (htriv : St_triv) (hmod : ExistsModelFamily) (hC : ExistsPaddedFormData) (hactU : LocalOperatorUniformLevel) (hfkl : LocalWhittakerFactorHasLevel) (hpsk : AdditiveCharacterTrivialNearZero) (hgc : St_gc) (hcnt : MultiplicityDifferenceSum) (hbjs : TorusPointEntrySumSplit) (hcutv : ExistsCutoffVector)
    (ho0 : WhittakerRays.St_o0) (ho3 : WhittakerRays.St_o3) (hs7a : FamilyIdentityOnTorus)
    (v : Pl k) (S : Finset (Pl k)) (c₀ : k) (c d : Form k) (ac ad : Sys k) (β : List ℂ) (o : ℂ → ℤ) (hv : v ∈ S) (hUn : WhittakerRays.IsUnramifiedCharacterOff c₀ (S : Set (Pl k))) (hUn' : WhittakerRays.IsUnramifiedCharacterOff (-c₀) (S : Set (Pl k)))
    (hParc : Par c S ac) (hPard : Par d S ad) (hExq : HasIwahoriExponents v d β) (hGs : HasRationalZetaIntegral v c o) :
    ∃ (a y : Sys k) (D E : ℂ → ℤ), HasLocalGammaFactorData v S a D ∧ IsIsobaricWithPoleOrders v S y E ∧ (∀ u, a u = ten (ac u) (ad u) + y u) ∧ ∀ z ≠ 0, D z = (β.map fun b => o (z / b)).sum + E z := by
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hc0 : c₀ ≠ 0 := hUn.1
  have hm : 0 < c.n + d.n := Nat.add_pos_left c.pos _
  obtain ⟨z', Ξ, w', κ', hCD⟩ := hC k v (c.n + d.n) d.n (-c₀) S c ac rfl hv hUn' hParc
  obtain ⟨Wb, t₁, hMF⟩ := hmod k v (c.n + d.n + 1) c₀ S (Nat.succ_pos _) hv hUn
  obtain ⟨zz, μd, Φ, κ, hAA, hFk⟩ := hMF.fu d β ad (c.n + 1) (by omega) hExq hPard
  have hlen : β.length + (c.n + 1) = c.n + d.n + 1 := by have := hExq.1; omega
  have hβ₀ : (bj v β zz : Fin (c.n + d.n + 1) → ℂ) ∈ Tor (c.n + d.n + 1) := (hbjs k v _ _ β zz (fun _ => 0) hlen hExq.2.1).1
  have hone : act μd (Wb (bj v β zz)) 1 * κ 1 ≠ 0 := by
    have := hFk.1 1
    rw [map_one] at this
    rw [← this]; exact hAA.one
  have hw1 : act μd (Wb (bj v β zz)) 1 ≠ 0 := left_ne_zero_of_mul hone
  have hκ : κ ≠ 0 := fun h => right_ne_zero_of_mul hone (by rw [h]; rfl)
  have hone' : w' 1 * κ' 1 ≠ 0 := by
    have := hCD.fk.1 1
    rw [map_one] at this
    rw [← this]; exact hCD.aa.one
  have hκ' : κ' ≠ 0 := fun h => right_ne_zero_of_mul hone' (by rw [h]; rfl)
  obtain ⟨t', ht', -, hSt'⟩ := hactU k v (c.n + d.n + 1) t₁ μd hMF.t1
  obtain ⟨M', -, hLev⟩ := hCD.aa.lev
  obtain ⟨r', hMG'⟩ := hCD.aa.mg
  obtain ⟨-, tw, htw, hStw⟩ := hfkl k v (c.n + d.n) (-c₀) Ξ w' κ' M' hMG'.1 hCD.aa.inv hLev hCD.fk hκ'
  obtain ⟨tp, htp, htp1, hpsi⟩ := hpsk k v c₀
  obtain ⟨t₀, ht₀, l1, l2, l3⟩ := exists_ne_zero_norm_le_three t' tw tp ht' htw htp
  have ht0c : t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c₀ * ev v x) = 1 :=
    ⟨ht₀, le_trans l3 htp1, fun x hx => hpsi x (le_trans hx l3)⟩
  have hSW : ∀ β' ∈ Tor (c.n + d.n + 1), IsCongruenceRightInvariant v t₀ (act μd (Wb β')) := fun β' hβ' => small_level_mono (hSt' _ (hMF.wh β' hβ').2) l1
  have hSw' : IsCongruenceRightInvariant v t₀ w' := small_level_mono hStw l2
  choose ϖ hϖ using fun u : Pl k => unif u
  obtain ⟨μv, V, hCut⟩ := hcutv k v (c.n + d.n) c₀ (ϖ v) t₀ hc0 hm (hϖ v) ht₀ ht0c.2.1 ht0c.2.2
  have hEd : Eigen d := S.eventually_cofinite_notMem.mono fun u hu => ⟨_, hPard u hu⟩
  obtain ⟨o_d, hod⟩ := ho0 k v d hEd
  obtain ⟨e1, he1n, he1S, he1E⟩ := htriv k
  obtain ⟨o_1, ho1⟩ := ho0 k v e1 (Filter.Eventually.of_forall fun u => ⟨{1}, he1S u⟩)
  obtain ⟨P, Q, hGC⟩ := hgc k v c e1 o o_1 d.n z' hGs ho1
  obtain ⟨y, hy, hI⟩ := rest v S c d e1 ac ad (c.n + 1) d.n zz z' o o_d o_1 hParc hPard he1S hGs hod ho1
  obtain ⟨r, hMG⟩ := hAA.mg
  have hMgl : Mgl v (act μd (Wb (bj v β zz))) := hmgl k v (c.n + d.n + 1) r c₀ Φ _ κ hMG hFk hκ
  obtain ⟨c₁, hIdn⟩ := hs7a k v (c.n + d.n) c₀ S ϖ c e1 ac d.n z' Ξ w' κ' o o_1 P Q t₀ t₁ μd μv V Wb (bj v β zz) hm hv hUn hϖ hCD hGs he1n he1S ho1 hGC ht0c hCut hSw' hMF hSW hβ₀ hw1
    (bj v β zz) hβ₀ hMgl
  refine ⟨_, y, _, _, pair hprep hev hLz hmgl hthl hactl v (c.n + d.n) c₀ S (ad + pw zz) (ac + pw z') ϖ Φ Ξ (act μd (Wb (bj v β zz))) w' κ κ' t₀ μv V _
    hm hv hUn hϖ hAA hCD.aa hFk hCD.fk ht0c (hSW _ hβ₀) hSw' hCut ⟨_, _, _, _, c₁, fun _ => hGC.1, fun _ => hGC.2.1, hβ₀, hIdn, fun z _ => rfl⟩, hI, hy, fun z hz => ?_⟩
  have E3 := (hbjs k v (c.n + d.n + 1) (c.n + 1) β zz (fun b => o (z / b) + ∑ i, o_1 (z / b * (q v ^ z' i : ℝ))) hlen hExq.2.1).2
  have E4 : ∑ j, (((Q.rootMultiplicity (z / bj v β zz j)⁻¹ : ℕ) : ℤ) - P.rootMultiplicity (z / bj v β zz j)⁻¹) =
      ∑ j : Fin (c.n + d.n + 1), (o (z / bj v β zz j) + ∑ i, o_1 (z / bj v β zz j * (q v ^ z' i : ℝ))) :=
    Finset.sum_congr rfl fun j _ => hGC.2.2 _ (div_ne_zero hz (hβ₀ j))
  have hdq : ∀ a : ℝ, z / (((q v) ^ (-a) : ℝ) : ℂ) = z * (((q v) ^ a : ℝ) : ℂ) := by
    intro a
    rw [Real.rpow_neg hq0.le, Complex.ofReal_inv, div_inv_eq_mul]
  have hmq : ∀ a b : ℝ, z * (((q v) ^ a : ℝ) : ℂ) * (((q v) ^ b : ℝ) : ℂ) = z * (((q v) ^ (a + b) : ℝ) : ℂ) := by
    intro a b
    rw [Real.rpow_add hq0, Complex.ofReal_mul, mul_assoc]
  have hqc : ∀ a : ℝ, (((q v) ^ a : ℝ) : ℂ) ≠ 0 := fun a => by
    have : (0 : ℝ) < (q v) ^ a := Real.rpow_pos_of_pos hq0 a
    exact_mod_cast this.ne'
  have E5 : ∀ i : Fin d.n, (β.map fun b => o_1 (z / b * (q v ^ z' i : ℝ))).sum = o_d (z * (q v ^ z' i : ℝ)) := by
    intro i
    have ht : z * (((q v) ^ z' i : ℝ) : ℂ) ≠ 0 := mul_ne_zero hz (hqc _)
    rw [ho3 k v d o_d β hod hExq _ ht, ← hcnt β _ (q v : ℂ) hExq.2.1 (by exact_mod_cast hq0.ne')]
    apply map_congr'
    intro b hb
    have hb0 : b ≠ 0 := fun h => hExq.2.1 (h ▸ hb)
    have e : z / b * (((q v) ^ z' i : ℝ) : ℂ) = z * (((q v) ^ z' i : ℝ) : ℂ) / b := by ring
    rw [e]
    exact ho3 k v e1 o_1 [1] ho1 (he1E v) _ (div_ne_zero ht hb0)
  rw [GammaFactorMultiplicativity.sum_add, GammaFactorMultiplicativity.sum_swap] at E3
  simp only [E5, hdq, hmq, Finset.sum_add_distrib] at E3
  rw [E4, Finset.sum_add_distrib, E3]
  ring

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_d
