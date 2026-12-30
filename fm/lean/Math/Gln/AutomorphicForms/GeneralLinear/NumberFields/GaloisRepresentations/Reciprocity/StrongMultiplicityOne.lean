import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter RamanujanSelberg
open scoped Classical
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness
namespace Members

theorem equiv_of_map_eq {X : Type} {r r' : ℕ} (a : Fin r → X) (a' : Fin r' → X)
    (h : (Finset.univ.val.map a) = Finset.univ.val.map a') : ∃ e : Fin r ≃ Fin r', ∀ i, a' (e i) = a i := by
  have c : ∀ x, Fintype.card {i // a i = x} = Fintype.card {i // a' i = x} := fun x => by
    have := congrArg (Multiset.count x) h
    simp only [Multiset.count_map] at this
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simpa only [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (c x), fun i => Equiv.ofFiberEquiv_map _ i⟩

variable {K : Type} [Field K] [NumberField K]

theorem family (Y : RealIsobaricSum K) (β : Sys K) (S : Finset (Pl K)) (h : ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (β v)) : ∃ a : Fin Y.r → Sys K,
    (∀ i, ∀ v ∉ S, Sat v (Y.f i).φ (a i v)) ∧ IsSum satakeSystemTheory S (Finset.univ.val.map fun i => (-Y.x i, a i)) ∧
    ∀ v ∉ S, ev (Finset.univ.val.map fun i => (-Y.x i, a i)) v = β v := by
  choose b hb using h
  have s : ∀ i, ∀ v ∉ S, Sat v (Y.f i).φ (if h : v ∈ S then 0 else b v h i) := fun i v hv => by
    rw [dite_eq_right hv]; exact (hb v hv).1 i
  refine ⟨fun i v => if h : v ∈ S then 0 else b v h i, s, fun x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨⟨Y.f i, s i⟩, fun v hv => dite_eq_left hv⟩
  · rw [(hb v hv).2, ev, Multiset.bind_map]
    simp only [dite_eq_right hv]
    rfl

end Members

theorem s_members (_t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : St_members K := fun Y Y' β h => by
  have hS := fun v => Set.Finite.mem_toFinset (eventually_cofinite.1 h) (a := v)
  set S := (eventually_cofinite.1 h).toFinset
  have g : ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (β v) ∧ Y'.HasIsobaricSatakeParameters v (β v) := fun v hv => not_not.1 fun n => hv ((hS v).2 n)
  obtain ⟨a, s, u, e⟩ := Members.family Y β S fun v hv => (g v hv).1
  obtain ⟨a', s', u', e'⟩ := Members.family Y' β S fun v hv => (g v hv).2
  have o : ∀ᶠ v in cofinite, v ∉ S := S.eventually_cofinite_notMem
  obtain ⟨ε, hε⟩ := Members.equiv_of_map_eq _ _ (Main.Top.s_IsobaricUniqueness_St_uniq satakeSystemTheory Main.Top.s_RankinSelbergIntegrals_St_ok0 K S _ _ u u'
    (o.mono fun v hv => (e v hv).trans (e' v hv).symm))
  refine ⟨ε, fun i => ⟨neg_injective (congrArg Prod.fst (hε i)), o.mono fun v hv => ⟨a i v, s i v hv, ?_⟩⟩⟩
  have : a' (ε i) = a i := congrArg Prod.snd (hε i)
  exact this ▸ s' (ε i) v hv

end GeneralLinearForms.Reciprocity
