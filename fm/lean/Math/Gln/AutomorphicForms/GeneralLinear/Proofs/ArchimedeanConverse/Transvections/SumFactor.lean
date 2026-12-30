import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Transvections.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransvectionSumFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates (near_of exists_modulus_congruence_conj wq exists_lastRow_bound_on_support key)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (col_zero)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) : a * b * c ≤ a ∧ a * b * c ≤ b ∧ a * b * c ≤ c := by
  have abc : a * b * c ≤ a * b := mul_le_of_le_one_right (mul_nonneg ha hb) hc1
  exact ⟨abc.trans (mul_le_of_le_one_right ha hb1), abc.trans (mul_le_of_le_one_left hb ha1), mul_le_of_le_one_left hc (mul_le_one₀ ha1 hb hb1)⟩

theorem ev_add (u : Pl k) (x y : u.adicCompletion k) : ev u (x + y) = ev u x + ev u y :=
  Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)

theorem toCompletion_sub (v : Pl k) (s t : k) : cv v (s - t) = cv v s - cv v t := by unfold ArchimedeanConverse.cv; rw [map_sub, map_sub]
theorem toCompletion_neg (v : Pl k) (t : k) : cv v (-t) = - cv v t := by unfold ArchimedeanConverse.cv; rw [map_neg, map_neg]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists → ChineseRemainderAtPlaces → St_twT := by
  intro hb _ hcrt k _ _ _ m T M a u₀ δ ϖ₀ x₀ hm hM hu hLv hU hd hE hx ha hon
  have B := hb.bas k
  obtain ⟨Ma, -, hMa⟩ := ha.lev
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_modulus_congruence_conj hb (T.erase u₀) Ma x₀
  have hM₁T : IsModulus₂ (↑T) M₁ := ⟨hM₁0.1, hM₁0.2.1, fun v hv => hM₁0.2.2 v fun h' => hv (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 h')))⟩
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_modulus_norm_le B T (1 / 2) (by norm_num)
  set M' := M₃ * M₁ * M with hM'd
  have hM' : IsModulus₂ (↑T) M' := ideleCondition_mul (ideleCondition_mul hM₃0 hM₁T) hM
  have n' : ∀ v, ‖pv v M'.val‖ = ‖pv v M₃.val‖ * ‖pv v M₁.val‖ * ‖pv v M.val‖ := fun v => by
    rw [hM'd, Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul]
  have le := fun v => three (norm_nonneg (pv v M₃.val)) (norm_nonneg (pv v M₁.val)) (norm_nonneg (pv v M.val)) (hM₃0.2.1 v) (hM₁0.2.1 v) (hM.2.1 v)
  obtain ⟨x, hx1, hx2⟩ := hLv.2
  set X : u₀.adicCompletion k := -(δ.val * ϖ₀.val * x) with hX
  obtain ⟨v₁, hv₁, hmin⟩ := Finset.exists_min_image T (fun v => ‖pv v M'.val‖) ⟨u₀, hu⟩
  obtain ⟨t₀, ht₀, -⟩ := hcrt k T (fun u => pv u (ev u₀ X)) ‖pv v₁ M'.val‖ (norm_localComponent_unit_pos _ _)
  have nX : ‖X‖ ≤ 1 := by rw [hX, norm_neg, norm_mul, norm_mul, hd, one_mul]; exact hx1
  have F : ∀ t, (∀ v ∈ T, ‖cv v (t - t₀)‖ ≤ ‖pv v M'.val‖) → (∀ v ∈ T.erase u₀, ‖cv v t‖ ≤ ‖pv v M'.val‖) ∧ ‖cv u₀ t - X‖ ≤ ‖pv u₀ M'.val‖ := by
    intro t ht
    refine ⟨fun v hv => ?_, ?_⟩
    · obtain ⟨hvu, hvT⟩ := Finset.mem_erase.1 hv
      have h1 := (ht₀ v hvT).trans (hmin v hvT)
      rw [(B.ev u₀ X).2.2 v hvu, sub_zero] at h1
      have := um B v _ _ (ht v hvT) h1
      rwa [toCompletion_sub, sub_add_cancel] at this
    · have h1 := (ht₀ u₀ hu).trans (hmin u₀ hu)
      rw [(B.ev u₀ X).2.1] at h1
      have := um B u₀ _ _ (ht u₀ hu) h1
      rwa [toCompletion_sub, sub_add_sub_cancel] at this
  have Gb : ∀ t, (∀ v ∈ T, ‖cv v (t - t₀)‖ ≤ ‖pv v M'.val‖) → ∀ v ∈ T, ‖cv v t‖ ≤ 1 := by
    intro t ht v hv
    by_cases hvu : v = u₀
    · subst hvu
      have := um B v _ _ (((F t ht).2).trans (hM'.2.1 v)) nX
      rwa [sub_add_cancel] at this
    · exact ((F t ht).1 v (Finset.mem_erase.2 ⟨hvu, hv⟩)).trans (hM'.2.1 v)
  refine ⟨M', hM', fun v => (n' v).le.trans (le v).2.2, fun W hW => ⟨t₀, psi (ev u₀ (δ.val * x)), hx2, ?_, fun t ht y => ?_⟩⟩
  · exact Gb t₀ fun v _ => by rw [toCompletion_sub, sub_self, norm_zero]; exact norm_nonneg _
  obtain ⟨f1, f2⟩ := F t ht
  have ha' : IsWhittakerWeight T (fun h => a (h * x₀)) := mirabolicTwistedWeight_zero hb a x₀ ▸ wq hb ha hon (b := 0) (fun i => ⟨map_zero _, fun v _ => map_zero _⟩)
  obtain ⟨Ma', -, hMa'⟩ := ha'.lev
  obtain ⟨C, hC0, hC⟩ := exists_lastRow_bound_on_support hb ha' (rat (x01 m (-t)))
  have K := key hb ha' hW (h₁ := rat (x01 m (-t))) (b := 0) (fun i => ⟨map_zero _, fun v _ => map_zero _⟩) (x01 m (-t)) 0 hC0 hC hMa'
    (by rw [inv_mul_cancel]; exact fun v _ => by rw [map_one]; exact ⟨one_mem _, fun a b => by simp⟩)
    (fun i v _ => by simp [ra, hC0.le]) y
  have e : ((rat (RankinSelbergDefinitions.col m (0 : Fin m → k) * up m.le_succ (x01 m (-t))) : G k (m + 1)))⁻¹ = rat (x01 (m + 1) t) := by
    rw [col_zero, one_mul, blockEmbed_firstTransvection (hb.mat k (m + 1)) hm, ← map_inv, elementaryUnipotent_inv, neg_neg]
  rw [e, mirabolicTwistedWeight_zero hb] at K
  rw [← K, ← uw_const_mul]
  congr 1
  funext h
  show a (h * rat (x01 m (-t)) * x₀) = _
  rw [pt hb hm ha hMa hu hd hE hx hM₁0.2.1 hM₁ (-t) (fun v hv => by rw [toCompletion_neg, norm_neg]; exact (f1 v hv).trans ((n' v).le.trans (le v).2.1))
    (by rw [toCompletion_neg, norm_neg]; exact Gb t ht u₀ hu) h]
  congr 1
  have d0 : δ.val ≠ 0 := δ.ne_zero
  have w0 : ϖ₀.val ≠ 0 := ϖ₀.ne_zero
  have ew : cv u₀ (-t) / ϖ₀.val = δ.val * x + δ.val * ((X - cv u₀ t) / (δ.val * ϖ₀.val)) := by
    rw [toCompletion_neg, hX]; field_simp; ring
  rw [ew, ev_add, (hb.psi k).1, hLv.1 ((X - cv u₀ t) / (δ.val * ϖ₀.val)) ?_, mul_one]
  rw [norm_div, norm_mul, hd, div_one, norm_sub_rev]
  exact lt_of_le_of_lt (f2.trans (((n' u₀).le.trans (le u₀).1).trans (hM₃ u₀ hu))) (by norm_num)

end GeneralLinearForms.Proofs₂.TransvectionSumFactor
