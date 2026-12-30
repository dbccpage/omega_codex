import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.CharacterPairs

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem interpolate {V I : Type} [Fintype V] [Fintype I] {d : ℕ} (hd : Fintype.card V ≤ d) (y : I → V → ℂ) (z : I) (hz : ∀ v, y z v = 1)
    (sep : ∀ v w, v ≠ w → ∃ i, y i v ≠ y i w) (g : V → ℂ) : ∃ c : (Fin d → I) → ℂ, ∀ v, ∑ s, c s * ∏ k, y (s k) v = g v := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (β := Fin d) (hd.trans_eq (Fintype.card_fin d).symm)
  have h (v : V) (k : Fin d) : ∃ a : I → ℂ, ∑ i, a i * y i v = 1 ∧ ∀ u, u ≠ v → f u = k → ∑ i, a i * y i u = 0 := by
    by_cases e : ∃ u, u ≠ v ∧ f u = k
    · obtain ⟨u, ne, rfl⟩ := e
      obtain ⟨i, hi⟩ := sep v u ne.symm
      have s (w : V) : ∑ l, (y i v - y i u)⁻¹ * ((if l = i then 1 else 0) - if l = z then y i u else 0) * y l w = (y i v - y i u)⁻¹ * (y i w - y i u) := by
        simp [mul_assoc, ← Finset.mul_sum, sub_mul, hz]
      exact ⟨_, (s v).trans (inv_mul_cancel₀ (sub_ne_zero.2 hi)), fun w _ e => (s w).trans (by rw [f.injective e, sub_self, mul_zero])⟩
    · exact ⟨fun l => if l = z then 1 else 0, by simp [hz], fun u a b => (e ⟨u, a, b⟩).elim⟩
  choose a a1 a0 using h
  refine ⟨fun s => ∑ v, g v * ∏ k, a v k (s k), fun u => ?_⟩
  simp only [Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun v => (Fintype.prod_sum fun k i => a v k i * y i u).symm]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun v _ ne =>
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (f u)) (a0 v _ u ne.symm rfl))]
  simp [a1]

variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K}

variable (K) in
theorem exists_span : ∃ (J : Type) (_ : Fintype J) (e : J → Pl K → ℂ), (∀ s, Chr (e s)) ∧
    ∀ (γ : Sys K) p (j : ℕ+), ∃ c : J → ℂ, ∀ β, ∑ s, c s * sm (tn (ch (e s)) β) p j = sm (tn γ β) p j := by
  obtain ⟨r, μ, cμ, sep⟩ := separatingFamilyImplication_holds s_fg K
  have cr := Descent.allFieldsUnramifiedCharacterRules_holds K
  have dg := Descent.degs K
  let y : Option (Fin r) → Pl K → ℂ := fun o => o.elim 1 μ
  refine ⟨Fin (Module.finrank ℚ K) → Option (Fin r), inferInstance, fun s => ∏ k, y (s k),
    fun s => Finset.prod_induction _ Chr cr.mul cr.one fun k _ => ?_, fun γ p j => ?_⟩
  · cases s k
    exacts [cr.one, cμ _]
  obtain ⟨ε, hε⟩ := rational_places_aux_one
  obtain ⟨V, cV, hV⟩ := dg.fib (ε p)
  have eV : {w : Pl K | ((p : ℕ) : 𝓞 K) ∈ w.asIdeal} = V := Set.ext fun w => (dg.mem p _ (((hε p).2 p).1.2 dvd_rfl) w).trans (hV w).symm
  let W := V.filter (primeDegreeK · ∣ j)
  have hW (v : W) : 0 < j / primeDegreeK v.1 ∧ q v.1 ^ ((j : ℕ) / primeDegreeK v.1) = q (ε p) ^ (j : ℕ) := by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 v.2
    refine ⟨Nat.div_pos (Nat.le_of_dvd j.pos b) (Nat.pos_of_dvd_of_pos b j.pos), ?_⟩
    rw [((numberFieldPlaces_aux_holds ℚ K).2.2 v.1).2, (hV _).1 a, ← (dg.deg _).1, ← pow_mul, Nat.mul_div_cancel' b]
  obtain ⟨c, hc⟩ := interpolate (V := W) ((Fintype.card_coe W).trans_le ((Finset.card_filter_le ..).trans cV))
    (fun o v => y o v ^ ((j : ℕ) / primeDegreeK v.1)) none (fun _ => one_pow _)
    (fun v w ne => let ⟨i, h⟩ := sep v w _ _ (Subtype.coe_ne_coe.2 ne) (hW v).1 (hW w).1 ((hW v).2.trans (hW w).2.symm); ⟨some i, h⟩)
    fun v => ps (j / primeDegreeK v.1) (γ v)
  refine ⟨c, fun β => ?_⟩
  simp only [sm, eV, finsum_mem_coe_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  split_ifs with h
  · simp only [tn, ten, FunctorialLifts₂.powerSum_tensor₅]
    rw [← hc ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ch, FunctorialLifts₂.ps, Finset.prod_pow, mul_left_comm, mul_assoc]
  · simp

variable [Fintype (Z ⧸ Λ.group)] {X : Nat.Primes → Slices Z}

theorem s_factors (hE : Equipped L) (hA : IsAbsolute N) : St_factors Λ X := by
  intro T n φ γ h
  obtain ⟨J, _, e, ce, sp⟩ := exists_span K
  choose χ hχ using fun s => exists_chr Λ hE hA (ce s)
  have ev {m ψ τ} (k : Pair Λ m ψ τ) := (T _ _ _ (h.mul k.star)).1.and (eventually_all.2 fun s => (T _ _ _ ((hχ s).mul k.star)).1)
  filter_upwards [ev h, eventually_all.2 fun s => ev (hχ s)] with p h1 h2 m ψ τ S k cu j
  obtain ⟨c, hc⟩ := sp γ p j
  let Y := (X p).sub Λ.isOpen
  have H (ψ β) (a : ∀ s, Y.E j (χ s * ψ) = sm (tn (ch (e s)) β) p j) : Y.E j ((φ - ∑ s, c s • χ s) * ψ) = Y.E j (φ * ψ) - sm (tn γ β) p j := by
    simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul, a, smul_eq_mul, hc]
  have z := Y.faith j (φ - ∑ s, c s • χ s) (by
    have a := (H _ _ fun s => h1.2 s j).trans (sub_eq_zero.2 (h1.1 j))
    have b (t) := (H _ _ fun s => (h2 t).2 s j).trans (sub_eq_zero.2 ((h2 t).1 j))
    rw [star_sub, star_sum, mul_sub, Finset.mul_sum, map_sub, map_sum, a, Finset.sum_eq_zero fun t _ => by rw [star_smul, mul_smul_comm, map_smul, b, smul_zero], sub_zero])
  have e1 (β : Sys K) (s) : tn (ch (e s)) β = tw β (e s) := funext fun v => by simp [tn, ten, ch, tw, mul_comm]
  refine sub_eq_zero.1 ((H ψ _ fun s => ?_).symm.trans (Y.zero j _ fun u hu => mul_eq_zero_of_left (z u hu) _))
  rw [e1, ← LocalRootsTwistInduction.twist (s_lr K (Descent.unr K)) τ _ ((Descent.was K).cuspCondition₂ S τ cu).1 (ce s)]
  exact (T _ _ _ (e1 τ s ▸ (hχ s).mul k)).2 S (((Descent.was K).tw S τ _ (ce s)).2 cu) p j

end GeneralLinearForms.RankTwo
