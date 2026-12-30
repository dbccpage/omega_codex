import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IndexDependentSum
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GammaFactorSteps.PrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaFactorMultiplicativity (q_gt unif exists_ne_zero_norm_le_three small_level_mono)

namespace GeneralLinearForms.Proofs₂.GammaFactorStepFive

theorem order_property_at_identity_of_eigen {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) (f : Form k) (o : ℂ → ℤ) (hE : Eigen f) (hG : HasRationalZetaIntegral v f o) : GivesTwistPoleOrders f (1 : CharactersOfLevelTrivialAt v ϖ t) o := by
  refine ⟨1, f, ⟨continuous_const, fun _ => by simp, fun _ => rfl⟩, fun x => by simp [cu], ?_, hG⟩
  exact hE.mono fun u ⟨a, ha⟩ => ⟨a, 1, ha, fun _ _ _ => by simp, by simpa using ha⟩

theorem lsum_add {α : Type} (l : List α) (f g : α → ℤ) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_fin {α ι : Type} [Fintype ι] (l : List α) (f : α → ι → ℤ) : (l.map fun x => ∑ i, f x i).sum = ∑ i, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem lsum {α : Type} (L : List (α × ℂ)) (dflt : α × ℂ) (H : α × ℂ → ℤ) : ∑ j : Fin (L.map Prod.snd).length, H (L.getD j.val dflt) = (L.map H).sum := by
  rw [← Fin.sum_univ_fun_getElem L H]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
  have hj : j.val < L.length := by have := j.2; simpa using this
  rw [List.getD_eq_getElem _ _ hj]
  rfl

theorem sum_fin_getD_eq_list_map_sum {α : Type} (L : List (α × ℂ)) (dflt : α × ℂ) (K : α → ℂ → ℤ) : ∑ j : Fin (L.map Prod.snd).length, K (L.getD j.val dflt).1 ((L.map Prod.snd)[j]) = (L.map fun x => K x.1 x.2).sum := by
  rw [← lsum L dflt fun x => K x.1 x.2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < L.length := by have := j.2; simpa using this
  have e1 : (L.map Prod.snd)[j] = (L.getD j.val dflt).2 := by
    rw [List.getD_eq_getElem _ _ hj]
    show (L.map Prod.snd)[j.val] = _
    rw [List.getElem_map]
  rw [e1]

theorem main : ExistsUnramifiedOutsideSuperset → ExistsFormOfPrincipalSeriesRelations → RankOneFormOfIdeleClassCharacter → ExistsRamifiedModelFamily → ExistsPaddedFormData → LocalOperatorUniformLevel → LocalWhittakerFactorModerateGrowth → LocalWhittakerFactorHasLevel → AdditiveCharacterTrivialNearZero → St_gc → RamifiedIsobaricSumPadded → PairMultiplicityDifferenceSum → TorusPointEntrySumSplit → TorusPointIndexedSumSplit → ExistsCutoffVector → WhittakerRays.St_o0 → St_X3 → LocalZetaFunction.SatakeParametersUnique → St_pair → RamifiedIsobaricIdentityTwisted → St_pdiv → TwistedOrdersMultiplicativity := by
  intro hunS hfuB hth1 hmodX hC hactU hmgl hfkl hpsk hgc hyDX hcntX hbjs hbjsX hcutv ho0 hX3 hsatU hpair hyp486 hpdiv
  intro k _ _ _ _ v ϖ₀ t c d W L o o' hLab hW hFul hOx hGs' z hz
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hEc : Eigen c := hW.mono fun u ⟨a, _, h, _⟩ => ⟨a, h⟩
  have hEd : Eigen d := hW.mono fun u ⟨_, b, h⟩ => ⟨b, h.2.1⟩
  choose θA fA hθc hθv hTw hGf using fun ξ : CharactersOfLevelTrivialAt v ϖ₀ t => hOx ξ⁻¹
  have hθv' : ∀ (ξ : CharactersOfLevelTrivialAt v ϖ₀ t) x, cu (θA ξ) v x = ((ξ.1 x : ℂˣ) : ℂ) := fun ξ x => by
    rw [hθv]; simp
  choose e1A he1n he1S he1F using fun ξ : CharactersOfLevelTrivialAt v ϖ₀ t => hth1 k v ϖ₀ t ξ (θA ξ) hLab (hθc ξ) (hθv' ξ)
  have hE1 : ∀ ξ, Eigen (e1A ξ) := fun ξ => (hTw ξ).mono fun u ⟨_, e, _, he, _⟩ => ⟨{e}, he1S ξ u e he⟩
  choose o1A ho1 using fun ξ => ho0 k v (e1A ξ) (hE1 ξ)
  obtain ⟨o_d, hod⟩ := ho0 k v d hEd
  let lab : ℕ → CharactersOfLevelTrivialAt v ϖ₀ t := fun j => (L.getD j (1, 1)).1
  have hfin : {u : Pl k | ¬ ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)}.Finite := Filter.eventually_cofinite.mp hW
  have hfinT : ∀ ξ, {u : Pl k | ¬ ∃ a e, Sat u c.φ a ∧ IsUnramifiedWithValueAt (θA ξ) u e ∧ Sat u (fA ξ).φ (a.map (· * e))}.Finite := fun ξ => Filter.eventually_cofinite.mp (hTw ξ)
  let ac : Sys k := fun u => if h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) then h.choose else 0
  let ad : Sys k := fun u => if h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) then h.choose_spec.choose else 0
  let eA : CharactersOfLevelTrivialAt v ϖ₀ t → Pl k → ℂ := fun ξ u => if h : ∃ a e, Sat u c.φ a ∧ IsUnramifiedWithValueAt (θA ξ) u e ∧ Sat u (fA ξ).φ (a.map (· * e)) then h.choose_spec.choose else 0
  obtain ⟨S₀, hS₀⟩ := hfuB k v ϖ₀ t d L hLab hFul
  let labelledPlaces : Finset (CharactersOfLevelTrivialAt v ϖ₀ t) := insert 1 (L.map Prod.fst).toFinset
  have hlab : ∀ j, lab j ∈ labelledPlaces := by
    intro j
    by_cases hj : j < L.length
    · refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨L[j], List.getElem_mem hj, ?_⟩))
      show _ = (L.getD j (1, 1)).1
      rw [List.getD_eq_getElem _ _ hj]
    · have : lab j = 1 := by
        show (L.getD j (1, 1)).1 = 1
        rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      rw [this]; exact Finset.mem_insert_self _ _
  obtain ⟨S, c₀, hS, hUn, hUn'⟩ := hunS k (insert v (hfin.toFinset ∪ S₀ ∪ labelledPlaces.biUnion fun ξ => (hfinT ξ).toFinset))
  have hv : v ∈ S := hS (Finset.mem_insert_self _ _)
  have hsp : ∀ u ∉ S, Sat u c.φ (ac u) ∧ Sat u d.φ (ad u) ∧ W.HasIsobaricSatakeParameters u (ten (ac u) (ad u)) := by
    intro u hu
    have h : ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b) := by
      by_contra h
      exact hu (hS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr h)))))
    simp only [ac, ad, dif_pos h]
    exact h.choose_spec.choose_spec
  have hspT : ∀ ξ ∈ labelledPlaces, ∀ u ∉ S, IsUnramifiedWithValueAt (θA ξ) u (eA ξ u) ∧ Sat u (fA ξ).φ ((ac u).map (· * eA ξ u)) := by
    intro ξ hξ u hu
    have h : ∃ a e, Sat u c.φ a ∧ IsUnramifiedWithValueAt (θA ξ) u e ∧ Sat u (fA ξ).φ (a.map (· * e)) := by
      by_contra h
      exact hu (hS (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ξ, hξ, (hfinT ξ).mem_toFinset.mpr h⟩))))
    have hs := h.choose_spec.choose_spec
    have ha : h.choose = ac u := hsatU k u c.n c.φ _ _ c.cusp.ne hs.1 (hsp u hu).1
    simp only [eA, dif_pos h]
    exact ⟨hs.2.1, ha ▸ hs.2.2⟩
  have hParc : Par c S ac := fun u hu => (hsp u hu).1
  have hPard : Par d S ad := fun u hu => (hsp u hu).2.1
  have hWS : ∀ u ∉ S, W.HasIsobaricSatakeParameters u (ten (ac u) (ad u)) := fun u hu => (hsp u hu).2.2
  have hc0 : c₀ ≠ 0 := hUn.1
  have hm : 0 < c.n + d.n := Nat.add_pos_left c.pos _
  obtain ⟨z', Ξ, w', κ', hCD⟩ := hC k v (c.n + d.n) d.n (-c₀) S c ac rfl hv hUn' hParc
  let θ : ℕ → (Ad k)ˣ →* ℂ := fun j => θA (lab j)
  let e : ℕ → Pl k → ℂ := fun j u => eA (lab j) u
  let ξ' : ℕ → (v.adicCompletion k)ˣ →* ℂ := fun j => cx v (lab j).1
  have hThX : ThX v S θ e ξ' := fun i => ⟨hθc _, fun u hu => (hspT _ (hlab i) u hu).1, fun x => (hθv' _ x).symm⟩
  have hCh1 : IsTrivialOnOneUnits v t (fun i x => ξ' i x) := fun i x hx => by
    show (((lab i).1 x : ℂˣ) : ℂ) = 1
    rw [(lab i).2.2 x hx]; rfl
  obtain ⟨Wb, t₁, hMF⟩ := hmodX k v (c.n + d.n + 1) c₀ S θ e ξ' t (Nat.succ_pos _) hv hUn hThX hLab.2.1 hCh1
  obtain ⟨Φ₀, F₀, hAA₀, hMdl₀⟩ := hS₀ S c₀ ad (fun u hu => hS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))) hv hUn hPard
  obtain ⟨β, hβ⟩ : ∃ β : List ℂ, β = L.map Prod.snd := ⟨_, rfl⟩
  have hβlen : β.length = d.n := by rw [hβ, List.length_map, hFul.1]
  have h0β : (0 : ℂ) ∉ β := by
    rw [hβ]
    intro h0
    obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
    exact hFul.2.1 x hx hx0
  have hMdl₁ : IsInducedModelOf v (chX v ξ' β) Φ₀ F₀ := by rw [hβ]; exact hMdl₀
  obtain ⟨zz, μd, Φ, κ, hAA, hFk⟩ := hMF.fu d.n (c.n + 1) ad β Φ₀ F₀ (by omega) hβlen h0β hAA₀ hMdl₁
  have hlen : β.length + (c.n + 1) = c.n + d.n + 1 := by omega
  have hβ₀ : (bj v β zz : Fin (c.n + d.n + 1) → ℂ) ∈ Tor (c.n + d.n + 1) := (hbjs k v _ _ β zz (fun _ => 0) hlen h0β).1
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
  choose PA QA hGC using fun ξ => hgc k v (fA ξ) (e1A ξ) (o ξ⁻¹) (o1A ξ) d.n z' (hGf ξ) (ho1 ξ)
  have hsat : ∀ j : ℕ, ∀ u ∉ S, Sat u (fA (lab j)).φ ((ac u).map (· * e j u)) ∧ Sat u (e1A (lab j)).φ {e j u} := fun j u hu =>
    ⟨(hspT _ (hlab j) u hu).2, he1S _ u _ (hspT _ (hlab j) u hu).1⟩
  obtain ⟨Y, o'', hYS, hYG, hYsum⟩ := hyDX k v S c d W ac ad e d.n (c.n + 1) d.n (fun j => fA (lab (d.n + j.val))) (fun j => e1A (lab (d.n + j.val))) zz z' o_d
    (fun j => o (lab (d.n + j.val))⁻¹) (fun j => o1A (lab (d.n + j.val))) o' hParc hPard hWS (fun j => hsat _) hod (fun j => hGf _) (fun j => ho1 _) hGs'
  obtain ⟨PΓ, QΓ, ρ, hPΓ, hQΓ, hρ, hrel, hdivΓ⟩ := hpair k v (c.n + d.n) c₀ S (ad + shiftedPowerSystem e d.n zz) (ac + pw z') ϖ Φ Ξ (act μd (Wb (bj v β zz))) w' κ κ' t₀ μv V Y o''
    hm hv hUn hϖ hAA hCD.aa hFk hCD.fk ht0c (hSW _ hβ₀) hSw' hCut hYS hYG
  obtain ⟨r, hMG⟩ := hAA.mg
  have hMgl : Mgl v (act μd (Wb (bj v β zz))) := hmgl k v (c.n + d.n + 1) r c₀ Φ _ κ hMG hFk hκ
  obtain ⟨c₁, hIdn⟩ := hyp486 k v (c.n + d.n) c₀ S ϖ c ac e ξ' (fun j => fA (lab j.val)) (fun j => e1A (lab j.val)) d.n z' Ξ w' κ' (fun j => o (lab j.val)⁻¹) (fun j => o1A (lab j.val))
    (fun j => PA (lab j.val)) (fun j => QA (lab j.val)) t₀ t₁ μd μv V Wb (bj v β zz) hm hv hUn hϖ hCD (fun j => hsat _) (fun j => hGf _) (fun j => ho1 _) (fun j => hGC _) ht0c hCut hSw' hMF hSW hβ₀ hw1
    (bj v β zz) hβ₀ hMgl
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q v) := Real.sqrt_pos.mpr hq0
    exact_mod_cast this.ne'
  obtain ⟨-, hdiv2⟩ := hpdiv (c.n + d.n + 1) ((√(q v) : ℝ) : ℂ)⁻¹ _ (fun j => PA (lab j.val)) (fun j => QA (lab j.val)) PΓ QΓ (bj v β zz) c₁ ρ (inv_ne_zero hsq) (fun _ => (hGC _).1) (fun _ => (hGC _).2.1) hPΓ hQΓ hβ₀ hρ
    (fun x hx hxn => by
      have := hrel x hx hxn
      have e : (x * ((√(q v) : ℝ) : ℂ))⁻¹ = ((√(q v) : ℝ) : ℂ)⁻¹ / x := by
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      rw [e] at this
      exact this) hIdn
  have E1 := hdivΓ z hz
  have E2 := hdiv2 z hz
  have E6 := hYsum z
  have hqc : ∀ a : ℝ, (((q v) ^ a : ℝ) : ℂ) ≠ 0 := fun a => by
    have : (0 : ℝ) < (q v) ^ a := Real.rpow_pos_of_pos hq0 a
    exact_mod_cast this.ne'
  have hqq : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hdq : ∀ a : ℝ, z / (((q v) ^ (-a) : ℝ) : ℂ) = z * (((q v) ^ a : ℝ) : ℂ) := by
    intro a
    rw [Real.rpow_neg hq0.le, Complex.ofReal_inv, div_inv_eq_mul]
  have hmq : ∀ a b : ℝ, z * (((q v) ^ a : ℝ) : ℂ) * (((q v) ^ b : ℝ) : ℂ) = z * (((q v) ^ (a + b) : ℝ) : ℂ) := by
    intro a b
    rw [Real.rpow_add hq0, Complex.ofReal_mul, mul_assoc]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ → ℤ, G = fun j b => o (lab j)⁻¹ (z / b) + ∑ i, o1A (lab j) (z / b * (q v ^ z' i : ℝ)) := ⟨_, rfl⟩
  have E4 : ∑ j : Fin (c.n + d.n + 1), ((((QA (lab j.val)).rootMultiplicity (z / bj v β zz j)⁻¹ : ℕ) : ℤ) - (PA (lab j.val)).rootMultiplicity (z / bj v β zz j)⁻¹) =
      ∑ j : Fin (c.n + d.n + 1), G j.val (bj v β zz j) := by
    rw [hG]
    exact Finset.sum_congr rfl fun j _ => (hGC _).2.2 _ (div_ne_zero hz (hβ₀ j))
  have E3 := hbjsX k v (c.n + d.n + 1) (c.n + 1) β zz G hlen
  have T2 : ∀ i : Fin d.n, (L.map fun x => o1A x.1 (z / x.2 * (q v ^ z' i : ℝ))).sum = o_d (z * (q v ^ z' i : ℝ)) := by
    intro i
    have hs : z * (((q v) ^ z' i : ℝ) : ℂ) ≠ 0 := mul_ne_zero hz (hqc _)
    have hd := hX3 k v ϖ₀ t d L 1 o_d hLab hFul (order_property_at_identity_of_eigen v ϖ₀ t d o_d hEd hod) _ hs
    have hc := hcntX (CharactersOfLevelTrivialAt v ϖ₀ t) L (z * (((q v) ^ z' i : ℝ) : ℂ)) (q v) hFul.2.1 hqq
    rw [← GeneralLinearForms.Proofs₂.GammaFactorPrincipalSeries.subtype_instBEq_eq (d := fun a b => Classical.propDecidable (a = b))] at hc
    rw [hd, ← hc]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have e : z / x.2 * (((q v) ^ z' i : ℝ) : ℂ) = z * (((q v) ^ z' i : ℝ) : ℂ) / x.2 := by ring
    rw [e]
    exact hX3 k v ϖ₀ t (e1A x.1) [(x.1, 1)] 1 (o1A x.1) hLab (he1F x.1) (order_property_at_identity_of_eigen v ϖ₀ t _ _ (hE1 _) (ho1 _)) _ (div_ne_zero hs (hFul.2.1 x hx))
  have T : ∑ j : Fin β.length, G j.val β[j] = (L.map fun x => o x.1⁻¹ (z / x.2)).sum + ∑ i, o_d (z * (q v ^ z' i : ℝ)) := by
    subst hβ
    rw [hG]
    refine (sum_fin_getD_eq_list_map_sum L (1, 1) fun ξ b => o ξ⁻¹ (z / b) + ∑ i, o1A ξ (z / b * (q v ^ z' i : ℝ))).trans ?_
    rw [lsum_add, lsum_fin]
    simp only [T2]
  have U : ∑ j : Fin (c.n + 1), G (β.length + j.val) (((q v) ^ (-zz j) : ℝ) : ℂ) =
      ∑ j : Fin (c.n + 1), o (lab (d.n + j.val))⁻¹ (z * (q v ^ zz j : ℝ)) + ∑ j : Fin (c.n + 1), ∑ i, o1A (lab (d.n + j.val)) (z * (q v ^ (zz j + z' i) : ℝ)) := by
    rw [hG, hβlen]
    simp only [hdq, hmq, Finset.sum_add_distrib]
  rw [E4, E3, T, U] at E2
  rw [E2] at E1
  linarith

end GeneralLinearForms.Proofs₂.GammaFactorStepFive
