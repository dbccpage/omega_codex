import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top Pair Uniq
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

theorem rem_card {K : Type} [Field K] [NumberField K] (D : DegreeOnePlaceRules K) (c : Sys K) (e e' : Pl K → ℂ) (v : Pl K) : (sX c e v).card = (sX c e' v).card := by
  choose T hN hT using D.fib
  have r : ∀ (f : ℕ) (z : ℂ), 0 < f → (Polynomial.nthRoots f z).card = f := fun f z hf => by
    rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  have k : ∀ (x : Pl K → ℂ) (w : Pl ℚ), (inductionToRat (tw c x) w).card = ∑ u ∈ T w, (c u).card * u.asIdeal.inertiaDeg (𝓞 ℚ) := fun x w => by
    rw [inductionToRat_eq_sum_nthRoots hT, Multiset.card_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Multiset.card_bind, Function.comp_def, Multiset.map_congr rfl fun z _ => r _ z ((numberFieldPlaces_aux_holds ℚ K).2.2 u).1]
    simp [tw]
  simp only [sX, tw.eq_def (res K _), res, Multiset.card_map, k]

theorem s_rem : St_rem := by
  intro mn dg cr wa rc mem K _ _ S c fl b hc ic
  have W := wa K
  have X := cr K
  have ws : ∀ e, Chr e → IsWeaklyAutomorphic (sX c e) := fun e he => (W.tw ∅ _ _ (X.inv e he)).1 (isWeaklyAutomorphic_baseChange (dg K) W fl b (ic.2 e he))
  obtain ⟨n, hn⟩ := W.tm _ (ws _ X.one)
  refine ⟨n, fun e he => ?_⟩
  have n1 := X.norm e he
  obtain ⟨E, wE, hE⟩ := mem K S c _ hc (ws e he) fun h => by
    have z := rc K (tw c e) (tempered_twist n1 ic.1) (ic.2 e he) (by
      unfold HasMeanInnerProduct at h ⊢
      convert h using 2 with v
      rw [sX, tr_tw, tr_tw, map_mul, Pi.inv_apply, Complex.inv_eq_conj (n1 v), conj_conj]
      ring)
    obtain ⟨f, hf⟩ := hc.1
    obtain ⟨v, -, h1, h2⟩ := ((dg K).inf.and_eventually ((ev_notMem S).and z)).exists
    have h3 : (c v).card = f.n := (hf v h1).1
    have h4 : c v = 0 := Multiset.map_eq_zero.1 h2
    rw [h4, Multiset.card_zero] at h3
    exact f.pos.ne h3
  obtain ⟨m, hm⟩ := W.tm _ wE
  refine ⟨E, wE, hE, ?_⟩
  filter_upwards [hn, hm, hE] with v h1 h2 h3
  have h4 : (E v).card ≤ n := by
    rw [← h1.1, rem_card (dg K) c _ e, h3, Pi.add_apply, Multiset.card_add]
    exact Nat.le_add_left _ _
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl h2.2]
  simpa using h4

end GeneralLinearForms.LanglandsGroupStatements
