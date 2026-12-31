import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_mk
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

theorem roots_pow (f e : ℕ) (hf : 0 < f) (s : Multiset ℂ) : (s.bind (nthRoots f)).map (· ^ (f * e)) = f • s.map (· ^ e) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.cons_bind, Multiset.map_add, ih, Multiset.map_cons, ← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton]
    congr 1
    refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
    · rw [Multiset.card_map, nthRoots, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
      rw [pow_mul, (mem_nthRoots hf).1 hx]

theorem multiset_map_finset_sum_eq₂ {ι : Type} (s : Finset ι) (X : ι → Multiset ℂ) (f : ℂ → ℂ) : (∑ i ∈ s, X i).map f = ∑ i ∈ s, (X i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) X s

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → NumberFieldPlaces.St_up → GodementJacquet.St_fib → PlacesAndEmbeddings.PlacesAlongEmbeddingTower → PlacesAndEmbeddings.St_fib → ExactTransfers.St_mk := by
  intro ov up fib twr ifb F K M _ _ _ _ _ _ _ _ _ ⟨o⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl M), FieldsBelow.OvN (6 * (discr M).natAbs) T := ov.1 M _ (by simpa using discr_ne_zero M) (by push_cast; exact mul_dvd_mul_left _ ((dvd_abs _ _).2 dvd_rfl))
  filter_upwards [T.eventually_cofinite_notMem] with P hP b
  obtain ⟨W, hW, -, -, hi⟩ := fib F K (P.under (𝓞 F))
  change (GodementJacquet.ind F b (P.under (𝓞 F))).map _ = ∑ g : K →ₐ[F] M, (b (RecurrencesAndSeparation.gU g P)).map (· ^ RecurrencesAndSeparation.gF g P)
  rw [hi, multiset_map_finset_sum_eq₂, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := W) (g := fun g => RecurrencesAndSeparation.gU g P) fun g _ => (hW _).2 ((twr F K M g).1 P).1]
  refine Finset.sum_congr rfl fun w hw => ?_
  have c := ifb F K M o _ T hT P hP w ((hW w).1 hw)
  have p := ((up F K).2.2 w).1
  have : Nonempty {g : K →ₐ[F] M // RecurrencesAndSeparation.gU g P = w} := (Nat.card_pos_iff.1 (c ▸ p)).1
  obtain ⟨g₀, rfl⟩ := this
  have e := ((twr F K M g₀).1 P).2.1
  rw [e, roots_pow _ _ p, Finset.sum_congr rfl (g := fun _ => (b (RecurrencesAndSeparation.gU g₀ P)).map (· ^ RecurrencesAndSeparation.gF g₀ P)), Finset.sum_const, ← c, Nat.card_eq_fintype_card, Fintype.card_subtype]
  intro g hg
  have h := (Finset.mem_filter.1 hg).2
  have e' := ((twr F K M g).1 P).2.1
  rw [h, e] at e'
  rw [h, Nat.eq_of_mul_eq_mul_left p e']

end GeneralLinearForms.Proofs₂.ExactTransfers_mk
