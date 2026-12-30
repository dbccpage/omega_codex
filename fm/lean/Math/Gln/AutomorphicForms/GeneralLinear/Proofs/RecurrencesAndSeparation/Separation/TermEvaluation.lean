import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem card_tensor₃ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Function.comp_def, Multiset.map_const', Multiset.sum_replicate]

theorem tensor_map_div_left (a b : Multiset ℂ) (t : ℂ) : (ten a b).map (· / t) = ten (a.map (· / t)) b := by
  simp only [ten, Multiset.map_bind, Multiset.map_map, Multiset.bind_map, Function.comp_def]
  refine Multiset.bind_congr fun z _ => Multiset.map_congr rfl fun y _ => ?_
  ring

theorem card_roots_le (b : Multiset ℂ) (f : ℕ) : (b.bind (Polynomial.nthRoots f)).card ≤ b.card * f := by
  rw [Multiset.card_bind]
  have := Multiset.sum_le_card_nsmul (b.map (Multiset.card ∘ Polynomial.nthRoots f)) f (by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Polynomial.card_nthRoots f z)
  simpa using this

theorem card_ind_le {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (b : Sys K) (P : Pl F) (n : ℕ)
    (hfin : {w : Pl K | w.under (𝓞 F) = P}.Finite)
    (hsum : ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = P}, w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K)
    (hb : ∀ w : Pl K, w.under (𝓞 F) = P → (b w).card = n) : (ind (k := F) K b P).card ≤ Module.finrank F K * n := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ hfin, Multiset.card_sum]
  calc _ ≤ ∑ w ∈ hfin.toFinset, n * w.asIdeal.inertiaDeg (𝓞 F) := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [← hb w (by simpa using hw)]
        exact card_roots_le _ _
    _ = n * ∑ w ∈ hfin.toFinset, w.asIdeal.inertiaDeg (𝓞 F) := by rw [Finset.mul_sum]
    _ ≤ n * Module.finrank F K := Nat.mul_le_mul_left _ hsum
    _ = _ := mul_comm _ _

theorem evalTerms_map_symm {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} (m : Multiset (ShiftedCuspidalTerm S)) (T : Equiv.Perm (ShiftedCuspidalTerm S)) (e : Pl k → ℂ)
    (hT : ∀ x, (T x).1.1 = x.1.1 ∧ EqOff S (T x).1.2 (tw x.1.2 e)) (v : Pl k) (hv : v ∉ S) (he : e v ≠ 0) :
    evO (m.map T.symm) v = (evO m v).map (· / e v) := by
  simp only [evO, ev, Multiset.map_map, Multiset.bind_map, Multiset.map_bind, Function.comp_def]
  refine Multiset.bind_congr fun x _ => ?_
  have h := hT (T.symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h.1, h.2 v hv, SatakeSystemBackground.tw, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_def]
  field_simp

theorem evalTerms_attach {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} (m : Multiset (ℝ × Sys k)) (h : ∀ x ∈ m, IsSum satakeSystemTheory S {x}) :
    evO (m.attach.map fun x => (⟨x.1, h x.1 x.2⟩ : ShiftedCuspidalTerm S)) = ev m := by
  rw [evO, Multiset.map_map]
  congr 1
  exact Multiset.attach_map_val m

end GeneralLinearForms.Proofs₂.SeparationFirstPart
