import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationSixthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

lemma separation_injectivity_lemma (x : ℂ) (hx : x ≠ 0) (h : ¬ IsOfFinOrder x) (i j : ℕ) (e : x ^ i = x ^ j) : i = j := by
  have key : ∀ i j : ℕ, i < j → x ^ i = x ^ j → False := fun i j hij e => by
    apply h
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have e2 : x ^ i * x ^ (j - i) = x ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, e]
    exact mul_left_cancel₀ (pow_ne_zero i hx) e2
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 e).elim
  · exact h1
  · exact (key j i h1 e.symm).elim

lemma fin_core {ι : Type} (s : Finset ι) (c : ι → Multiset ℂ) (f : ι → ℕ) (κ : ι → ℂ) (κv : ℂ) (Dv : Multiset ℂ)
    (hκv : κv ≠ 0) (hκ : ∀ w ∈ s, κ w ≠ 0) (hc : ∀ w ∈ s, (0 : ℂ) ∉ c w) (hD : (0 : ℂ) ∉ Dv)
    (hfr : ∀ w ∈ s, ¬ IsOfFinOrder (κ w / κv ^ f w)) (z : ℂ) :
    {j : ℕ | z ∈ ten ((∑ w ∈ s, ((c w).map (· * κ w ^ j)).bind (Polynomial.nthRoots (f w))).map (· / κv ^ j)) Dv}.Finite := by
  have hfin : (⋃ w ∈ s, ⋃ a ∈ (c w).toFinset, ⋃ t ∈ Dv.toFinset,
      {j : ℕ | (κ w / κv ^ f w) ^ j = (z / t) ^ f w / a}).Finite := by
    refine Set.Finite.biUnion s.finite_toSet fun w hw => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun a _ => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun t _ => ?_
    refine Set.Subsingleton.finite fun i hi j hj => ?_
    exact separation_injectivity_lemma _ (div_ne_zero (hκ w hw) (pow_ne_zero _ hκv)) (hfr w hw) i j (hi.trans hj.symm)
  refine hfin.subset fun j hj => ?_
  simp only [Set.mem_ofPred_eq, ten, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_sum] at hj
  obtain ⟨y, ⟨ρ, ⟨w, hw, x, ⟨a, ha, rfl⟩, hρ⟩, rfl⟩, t, ht, rfl⟩ := hj
  have hf : 0 < f w := by
    rcases Nat.eq_zero_or_pos (f w) with h | h
    · rw [h, Polynomial.nthRoots_zero] at hρ; simp at hρ
    · exact h
  rw [Polynomial.mem_nthRoots hf] at hρ
  have ha0 : a ≠ 0 := fun h => hc w hw (h ▸ ha)
  have ht0 : t ≠ 0 := fun h => hD (h ▸ ht)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset]
  refine ⟨w, hw, a, ha, t, ht, ?_⟩
  rw [mul_div_assoc, div_self ht0, mul_one, div_pow, div_pow, hρ, ← pow_mul, ← pow_mul, mul_comm j (f w)]
  field_simp

lemma bind_one (a : Multiset ℂ) : a.bind (Polynomial.nthRoots 1) = a := by
  have : (Polynomial.nthRoots 1 : ℂ → Multiset ℂ) = fun x => {x} := by
    funext x; simp [Polynomial.nthRoots]
  rw [this, Multiset.bind_singleton, Multiset.map_id']

lemma back (a : Multiset ℂ) (x : ℂ) (hx : x ≠ 0) : ((a.map (· * x)).map (· / x)) = a := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id a]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [hx]

lemma natCast_mem_asIdeal_of_under_eq {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (v w : Pl K)
    (h : w.under (𝓞 F) = v.under (𝓞 F)) (hw : (N : 𝓞 K) ∈ w.asIdeal) : (N : 𝓞 K) ∈ v.asIdeal := by
  have e : ∀ u : Pl K, (N : 𝓞 K) ∈ u.asIdeal ↔ (N : 𝓞 F) ∈ (u.under (𝓞 F)).asIdeal := fun u => by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  rw [e] at hw ⊢
  rwa [← h]

theorem main : PlacesOverLevelProperties → St_fs → St_e4b := by
  intro _ hfs F K _ _ _ _ _ N S c D n n' κ V hN hc hD hFre v hv hPn hV
  have hW := (hfs F K (v.under (𝓞 F))).1
  have hκ : ∀ u, κ u ≠ 0 := fun u h => by have := hFre.1 u; rw [h] at this; simp at this
  have hvW : v ∈ hW.toFinset := by simp
  have hoff : ∀ w ∈ hW.toFinset.erase v, w ∉ S := fun w hw hwS => by
    have h1 : w.under (𝓞 F) = v.under (𝓞 F) := by simpa using (Finset.mem_erase.1 hw).2
    exact hv ((hN.2.2 v).2 (natCast_mem_asIdeal_of_under_eq N v w h1 ((hN.2.2 w).1 hwS)))
  refine ⟨fun j => ten ((∑ w ∈ hW.toFinset.erase v, ((c w).map (· * κ w ^ j)).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))).map (· / κ v ^ j)) (D v), fun z => ?_, fun j => ?_⟩
  · refine fin_core _ c _ κ (κ v) (D v) (hκ v) (fun w _ => hκ w) (fun w hw => (hc w (hoff w hw)).2) (hD v hv).2 (fun w hw => ?_) z
    have h1 : w.under (𝓞 F) = v.under (𝓞 F) := by simpa using (Finset.mem_erase.1 hw).2
    have := hFre.2 w (hV w h1) v (hV v rfl) (Finset.mem_erase.1 hw).1
    simp only [show v.asIdeal.inertiaDeg (𝓞 F) = 1 from hPn, pow_one] at this
    exact this
  · have e : ind (k := F) K (tw c (κ ^ j)) (v.under (𝓞 F)) = ∑ w ∈ hW.toFinset, ((c w).map (· * κ w ^ j)).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := by
      unfold ind
      rw [finsum_mem_eq_finite_toFinset_sum _ hW]
      rfl
    rw [e, ← Finset.add_sum_erase _ _ hvW, show v.asIdeal.inertiaDeg (𝓞 F) = 1 from hPn, bind_one, Multiset.map_add,
      back _ _ (pow_ne_zero j (hκ v))]
    unfold ten
    rw [Multiset.add_bind]

end GeneralLinearForms.Proofs₂.SeparationSixthPart
