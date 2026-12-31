import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.DegreeOneTraceIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakePureLift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.EisensteinSums

theorem lc_pure {X Y V : Type} [AddCommMonoid V] [Module ℂ V] (a : X →₀ ℂ) (M : X → Multiset Y) (g : Y → V) :
    Finsupp.linearCombination ℂ g (a.sum fun x c => ((M x).map fun t => Finsupp.single t c).sum)
      = a.sum fun x c => c • ((M x).map g).sum := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [map_multiset_sum, Multiset.map_map, Multiset.smul_sum, Multiset.map_map]
  simp [Function.comp_def]

theorem ps_ev {k : Type} [Field k] [NumberField k] (m : Multiset (ℝ × Sys k)) (p : PlaceExponentPair k) :
    ps 1 (ev m) p = (m.map fun t => fn t p).sum := by
  simp only [fn, ps, ev]
  rw [Multiset.map_bind, Multiset.sum_bind]
  simp [Multiset.singleton_bind]

theorem lift {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k)) (h : IsSum satakeSystemTheory S m) :
    ∃ M : Multiset (ShiftedCuspidalTerm S), M.map Subtype.val = m := by
  have hs : ∀ t ∈ m, IsSum satakeSystemTheory S {t} := by
    intro t ht
    unfold IsSum at h ⊢
    intro y hy
    rw [Multiset.mem_singleton.1 hy]; exact h t ht
  refine ⟨m.attach.map (fun t => ⟨t.1, hs t.1 t.2⟩), ?_⟩
  rw [Multiset.map_map]
  exact Multiset.attach_map_val m

theorem main : ProductsFromTransfers.AutomorphicSumClosureProperties → ProductsFromTransfers.St_aT → ProductsFromTransfers.InductionsOfSumsAreSums → ShiftedCuspTraceIndependence → St_pi → DegreeOneTraceLinearIndependence := by
  intro h0 hT hI hQ hpi F L _ _ _ _ _ S₀ S a e hP hO hSt hrel hc
  obtain ⟨-, -, T, hTx⟩ := hT L S e hc
  have hm : ∀ x : ShiftedCuspidalTerm S, ∃ M : Multiset (ShiftedCuspidalTerm S₀), ∀ v ∉ S₀, ev (M.map Subtype.val) v = ind L (ev {(T x).1}) v := by
    intro x
    obtain ⟨m, hm, hv⟩ := hI F L S₀ S _ hSt hO ((h0 L S).2.2.2.2 _ (T x).2)
    obtain ⟨M, rfl⟩ := lift S₀ m hm
    exact ⟨M, hv⟩
  choose M hM using hm
  have key : ∀ P ∉ S₀, ∀ i : ℕ, ∀ hi : 0 < i,
      Finsupp.linearCombination ℂ (fun t : ShiftedCuspidalTerm S₀ => fn t.1 (P, ⟨i, hi⟩))
        (a.sum fun x c => ((M x).map fun t => Finsupp.single t c).sum) =
      ∑ᶠ u ∈ {u : Pl L | u.under (𝓞 F) = P}, (if u.asIdeal.inertiaDeg (𝓞 F) ∣ i then e u ^ (i / u.asIdeal.inertiaDeg (𝓞 F)) *
        ((u.asIdeal.inertiaDeg (𝓞 F) : ℂ) * a.sum fun x c => c * ((ev {x.1} u).map (· ^ (i / u.asIdeal.inertiaDeg (𝓞 F)))).sum) else 0) := by
    intro P hPS i hi
    have hfin : {w : Pl L | w.under (𝓞 F) = P}.Finite :=
      (PlacesAbove₅.finite_over ({P} : Finset (Pl F))).subset fun w hw => by simpa using hw
    rw [lc_pure]
    have h1 : ∀ x : ShiftedCuspidalTerm S, ((M x).map fun t : ShiftedCuspidalTerm S₀ => fn t.1 (P, ⟨i, hi⟩)).sum =
        ∑ u ∈ hfin.toFinset, if u.asIdeal.inertiaDeg (𝓞 F) ∣ i then (u.asIdeal.inertiaDeg (𝓞 F) : ℂ) *
          ((ev {(T x).1} u).map (· ^ (i / u.asIdeal.inertiaDeg (𝓞 F)))).sum else 0 := by
      intro x
      rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, ← hpi F L _ P i hi, ← hM x P hPS]
      have := ps_ev ((M x).map Subtype.val) (P, ⟨i, hi⟩)
      rw [Multiset.map_map] at this
      simpa [ps, Function.comp_def] using this.symm
    simp only [h1, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huP : u.under (𝓞 F) = P := hfin.mem_toFinset.1 hu
    have huS : u ∉ S := fun h => hPS (huP ▸ (hO u).1 h)
    split_ifs with hd
    · have hj : 0 < i / u.asIdeal.inertiaDeg (𝓞 F) := Nat.div_pos (Nat.le_of_dvd hi hd)
        (Nat.pos_of_ne_zero fun h0 => hi.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hd)))
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 := (hTx x).2.2 (u, ⟨_, hj⟩) huS
      simp only [fn, ps, one_mul, PNat.mk_coe] at h2
      rw [h2]; ring
    · simp
  have hb : (a.sum fun x c => ((M x).map fun t => Finsupp.single t c).sum : ShiftedCuspidalTerm S₀ →₀ ℂ) = 0 := by
    refine (linearIndependent_iff.1 (hQ F S₀ hP)) _ ?_
    funext v
    have h3 := key v.1 v.2 1 one_pos
    rw [Finsupp.linearCombination_apply] at h3 ⊢
    rw [Finsupp.sum, Finset.sum_apply]
    rw [Finsupp.sum] at h3
    refine (h3.trans ?_)
    refine finsum_mem_eq_zero_of_forall_eq_zero fun u hu => ?_
    have huS : u ∉ S := fun h => v.2 ((show u.under (𝓞 F) = v.1 from hu) ▸ (hO u).1 h)
    split_ifs with hd
    · have hf : u.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.dvd_one.1 hd
      have h4 := hrel u huS hf
      simp only [fn, ps, one_mul, PNat.one_coe] at h4
      rw [hf]
      simp only [Nat.div_one]
      rw [h4]; simp
    · rfl
  intro P hPS i hi
  rw [← key P hPS i hi, hb, map_zero]

end GeneralLinearForms.Proofs₂.SatakePureLift
