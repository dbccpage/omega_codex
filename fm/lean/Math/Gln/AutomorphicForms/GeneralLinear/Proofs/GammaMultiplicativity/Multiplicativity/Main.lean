import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaFactorMultiplicativity

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem unif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have h0 : (π : v.adicCompletion k) ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  exact ⟨Units.mk0 _ h0, h⟩

theorem small_level_mono {k : Type} [Field k] [NumberField k] {u : Pl k} {n : ℕ} {t t' : u.adicCompletion k} {w : GL (Fin n) (u.adicCompletion k) → ℂ}
    (h : IsCongruenceRightInvariant u t w) (hle : ‖t'‖ ≤ ‖t‖) : IsCongruenceRightInvariant u t' w :=
  fun κ hκ hk g => h κ hκ (fun a b => le_trans (hk a b) hle) g

theorem exists_ne_zero_norm_le_three {E : Type} [NormedField E] (a b c : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : ∃ t : E, t ≠ 0 ∧ ‖t‖ ≤ ‖a‖ ∧ ‖t‖ ≤ ‖b‖ ∧ ‖t‖ ≤ ‖c‖ := by
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rcases le_total ‖a‖ ‖c‖ with h' | h'
    · exact ⟨a, ha, le_rfl, h, h'⟩
    · exact ⟨c, hc, h', le_trans h' h, le_rfl⟩
  · rcases le_total ‖b‖ ‖c‖ with h' | h'
    · exact ⟨b, hb, h, le_rfl, h'⟩
    · exact ⟨c, hc, le_trans h' h, h', le_rfl⟩

theorem sum_swap {ι : Type} [Fintype ι] (β : List ℂ) (f : ι → ℂ → ℤ) : (β.map fun b => ∑ i, f i b).sum = ∑ i, (β.map (f i)).sum := by
  induction β with
  | nil => simp
  | cons b β ih => simp [ih, Finset.sum_add_distrib]

theorem sum_add (β : List ℂ) (f g : ℂ → ℤ) : (β.map fun b => f b + g b).sum = (β.map f).sum + (β.map g).sum := by
  induction β with
  | nil => simp
  | cons b β ih => simp [ih]; ring

theorem map_congr' (β : List ℂ) (f g : ℂ → ℤ) (h : ∀ b ∈ β, f b = g b) : (β.map f).sum = (β.map g).sum := by
  rw [List.map_congr_left h]

theorem main : ExistsUnramifiedOutsideSuperset → St_triv → ExistsModelFamily → ExistsPaddedFormData → LocalOperatorUniformLevel → LocalWhittakerFactorModerateGrowth → LocalWhittakerFactorHasLevel → AdditiveCharacterTrivialNearZero → St_gc → IsobaricSumPaddedTensorPadded → MultiplicityDifferenceSum → TorusPointEntrySumSplit → ExistsCutoffVector → WhittakerRays.St_o0 → WhittakerRays.St_o3 → St_pair → FamilyIdentityOnTorus → St_pdiv → WhittakerRays.St_mul := by
  intro hunS htriv hmod hC hactU hmgl hfkl hpsk hgc hyD hcnt hbjs hcutv ho0 ho3 hpair hs7a hpdiv
  intro k _ _ _ _ v c d W β o o' hW hExq hGs hGs' z hz
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hfin : {u : Pl k | ¬ ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)}.Finite := Filter.eventually_cofinite.mp hW
  let ac : Sys k := fun u => if h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) then h.choose else 0
  let ad : Sys k := fun u => if h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) then h.choose_spec.choose else 0
  have hsp : ∀ u, u ∉ insert v hfin.toFinset → Sat u c.φ (ac u) ∧ Sat u d.φ (ad u) ∧ W.HasIsobaricSatakeParameters u (ten (ac u) (ad u)) := by
    intro u hu
    have h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) := by
      by_contra h
      exact hu (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h))
    simp only [ac, ad, dif_pos h]
    exact h.choose_spec.choose_spec
  obtain ⟨S, c₀, hS, hUn, hUn'⟩ := hunS k (insert v hfin.toFinset)
  have hv : v ∈ S := hS (Finset.mem_insert_self _ _)
  have hParc : Par c S ac := fun u hu => (hsp u (fun h => hu (hS h))).1
  have hPard : Par d S ad := fun u hu => (hsp u (fun h => hu (hS h))).2.1
  have hWS : ∀ u ∉ S, W.HasIsobaricSatakeParameters u (ten (ac u) (ad u)) := fun u hu => (hsp u (fun h => hu (hS h))).2.2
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
  have hEd : Eigen d := hW.mono fun u ⟨_, b, h⟩ => ⟨b, h.2.1⟩
  obtain ⟨o_d, hod⟩ := ho0 k v d hEd
  obtain ⟨e1, he1n, he1S, he1E⟩ := htriv k
  obtain ⟨o_1, ho1⟩ := ho0 k v e1 (Filter.Eventually.of_forall fun u => ⟨{1}, he1S u⟩)
  obtain ⟨P, Q, hGC⟩ := hgc k v c e1 o o_1 d.n z' hGs ho1
  obtain ⟨Y, o'', hYS, hYG, hYsum⟩ := hyD k v S c d e1 W ac ad (c.n + 1) d.n zz z' o o_d o_1 o' hParc hPard hWS he1S hGs hod ho1 hGs'
  obtain ⟨PΓ, QΓ, ρ, hPΓ, hQΓ, hρ, hrel, hdivΓ⟩ := hpair k v (c.n + d.n) c₀ S (ad + pw zz) (ac + pw z') ϖ Φ Ξ (act μd (Wb (bj v β zz))) w' κ κ' t₀ μv V Y o''
    hm hv hUn hϖ hAA hCD.aa hFk hCD.fk ht0c (hSW _ hβ₀) hSw' hCut hYS hYG
  obtain ⟨r, hMG⟩ := hAA.mg
  have hMgl : Mgl v (act μd (Wb (bj v β zz))) := hmgl k v (c.n + d.n + 1) r c₀ Φ _ κ hMG hFk hκ
  obtain ⟨c₁, hIdn⟩ := hs7a k v (c.n + d.n) c₀ S ϖ c e1 ac d.n z' Ξ w' κ' o o_1 P Q t₀ t₁ μd μv V Wb (bj v β zz) hm hv hUn hϖ hCD hGs he1n he1S ho1 hGC ht0c hCut hSw' hMF hSW hβ₀ hw1
    (bj v β zz) hβ₀ hMgl
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q v) := Real.sqrt_pos.mpr hq0
    exact_mod_cast this.ne'
  obtain ⟨-, hdiv2⟩ := hpdiv (c.n + d.n + 1) ((√(q v) : ℝ) : ℂ)⁻¹ _ (fun _ => P) (fun _ => Q) PΓ QΓ (bj v β zz) c₁ ρ (inv_ne_zero hsq) (fun _ => hGC.1) (fun _ => hGC.2.1) hPΓ hQΓ hβ₀ hρ
    (fun x hx hxn => by
      have := hrel x hx hxn
      have e : (x * ((√(q v) : ℝ) : ℂ))⁻¹ = ((√(q v) : ℝ) : ℂ)⁻¹ / x := by
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      rw [e] at this
      exact this) hIdn
  have E1 := hdivΓ z hz
  have E2 := hdiv2 z hz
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
  have E6 := hYsum z
  rw [sum_add, sum_swap] at E3
  simp only [E5, hdq, hmq, Finset.sum_add_distrib] at E3
  rw [E4, Finset.sum_add_distrib, E3] at E2
  rw [E2] at E1
  linarith

end GeneralLinearForms.Proofs₂.GammaFactorMultiplicativity
